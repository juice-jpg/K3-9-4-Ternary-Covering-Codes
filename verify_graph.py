"""Scoped Lean 4.19.0 replay; caches are optional and never archived as proofs."""
from pathlib import Path
import sys,os,re,time,hashlib,json,subprocess as sp,resource,argparse,tempfile,math
if not __debug__:
 raise SystemExit('Python assertions are required; run without -O or -OO')
root=Path(__file__).resolve().parent
src=root/'proof'
parser=argparse.ArgumentParser()
parser.add_argument("lean",type=Path)
parser.add_argument('targets',nargs='*')
parser.add_argument('--cache',type=Path)
parser.add_argument('--timeout',type=int,default=1100)
parser.add_argument('--receipt',type=Path)
parser.add_argument('--workers',type=int,default=1)
parser.add_argument('--budget',type=float,default=0,help='soft time limit per checkpoint, in seconds')
parser.add_argument('--resume',action='store_true',help='continue automatically at each checkpoint; requires --cache and a positive --budget')
args=parser.parse_args()
if not 1<=args.workers<=4:parser.error('--workers must be between 1 and 4')
if not math.isfinite(args.budget) or args.budget<0:parser.error('--budget must be finite and nonnegative')
if args.budget and args.cache is None:parser.error('--budget requires --cache')
if args.resume and not args.budget:parser.error('--resume requires a positive --budget')
if args.receipt is not None and os.path.lexists(args.receipt):
 parser.error(f'receipt already exists: {args.receipt}; choose a new --receipt path')
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
sha=lambda b:hashlib.sha256(b).hexdigest()
lean=args.lean.resolve(strict=True)
env=os.environ.copy()
env.pop('LEAN_PATH',None);env.pop('LEAN_SRC_PATH',None)
def info(flag):
 p=sp.run([str(lean),flag],env=env,capture_output=True,text=True,timeout=20)
 if p.returncode:raise RuntimeError(p.stderr[-500:])
 return p.stdout.strip()
ver,git=info('--version'),info('--githash')
assert 'version 4.19.0,' in ver and git=='6caaee842e9495688c1567e78c0e68dbb96942aa',(ver,git)
print(ver,git,flush=True)
files={p.stem:p for p in sorted(src.glob('*.lean'))}
deps={};hashes={}
for n,p in files.items():
 body=p.read_text(encoding='utf8')
 assert not p.is_symlink()and re.fullmatch('[A-Za-z0-9]+',n)
 assert not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx|unsafe|implemented_by|extern|opaque|partial|unseal|ofReduceBool)\b',body),n
 imports=re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',body,re.M)
 externals={'Std'} | ({'Lean.Elab.Term'} if n=='FjordDigits' else set())
 assert imports and set(imports)<=set(files)|externals,(n,imports)
 deps[n]=sorted(set(imports)-externals);hashes[n]=sha(p.read_bytes())
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
def work(cache):
 out=cache/'olean';logs=cache/'logs'
 for d in (out,logs):d.mkdir(parents=True,exist_ok=True)
 env['LEAN_PATH']=str(out)
 active=set();order={};start=time.monotonic()
 def register(n):
  if n in order:return
  assert n not in active,'cycle '+n
  active.add(n)
  for k in deps[n]:register(k)
  order[n]=len(order)
  active.remove(n)
 for n in args.targets or sorted(files):register(n)
 def build(n,ref):
  check=logs/(n+'.json');obj=out/(n+'.olean')
  assert not check.exists() and not obj.is_symlink()
  cmd=[str(lean),'--trust=0','-j','1','-DwarningAsError=true','--root=proof','-o',str(obj),'proof/'+files[n].name]
  print("begin",n,round(time.monotonic()-start,2),flush=True)
  t=time.monotonic()
  a=sp.run(cmd,env=env,text=True,cwd=root,capture_output=True,timeout=args.timeout)
  log=(a.stdout+a.stderr).strip()
  if a.returncode or re.search(r'sorryAx|Lean.ofReduceBool|error:|warning:',log):
   (logs/(n+'.err')).write_text(log);raise RuntimeError((n,a.returncode,log[:1350]))
  for term in re.findall(r'depends on axioms: \[([^\]]*)\]',log):
   assert set(x.strip()for x in term.split(','))<= {'Classical.choice','propext','Quot.sound'},(n,term)
  seconds=round(time.monotonic()-t,3)
  e=dict(**ref,log=log,seconds=seconds,obj=sha(obj.read_bytes()),exit=0)
  assert sha(files[n].read_bytes())==ref['source']
  tmp=check.with_suffix('.tmp')
  tmp.write_text(json.dumps(e,ensure_ascii=False,sort_keys=True))
  assert not check.exists();tmp.replace(check)
  print('OK',n,seconds,flush=True)
  return e
 pending=set(order);running={};stats={}
 with ThreadPoolExecutor(max_workers=args.workers)as pool:
  checkpoint_start=time.monotonic();first=True
  while pending or running:
   if first or not args.budget or time.monotonic()-checkpoint_start<args.budget:
    first=False
    for n in order:
     if n not in pending or any(k not in stats for k in deps[n]):continue
     check=logs/(n+'.json');obj=out/(n+'.olean')
     ref=dict(git=git,source=hashes[n],deps={k:stats[k]['obj']for k in deps[n]})
     if check.exists():
      e=json.loads(check.read_bytes())
      assert all(e[k]==v for k,v in ref.items()) and e['obj']==sha(obj.read_bytes()) and e['exit']==0,n
      stats[n]=e;pending.remove(n)
     elif len(running)<args.workers:
      running[pool.submit(build,n,ref)]=n;pending.remove(n)
   if running:
    done,_=wait(list(running),return_when=FIRST_COMPLETED)
    for job in done:stats[running.pop(job)]=job.result()
   elif pending:
    assert args.budget and time.monotonic()-checkpoint_start>=args.budget,'no buildable module'
    print('CHECKPOINT',len(stats),'of',len(order),flush=True)
    if not args.resume:
     print('Verification incomplete; rerun with the same cache to continue.',file=sys.stderr,flush=True)
     raise SystemExit(75)
    checkpoint_start=time.monotonic();first=True
 assert len(stats)==len(order)
 records={k:stats[k] for k in order}
 rec=dict(version=ver,git=git,flags=['--trust=0','-j 1','-DwarningAsError=true'],allModules=len(files),verified=len(stats),
  total_s=round(sum(t['seconds']for t in stats.values()),3),elapsed_s=round(time.monotonic()-start,3),checked=records)
 if args.receipt is not None:
  # Publish the complete receipt atomically, without replacing a previous one.
  with tempfile.TemporaryDirectory(dir=args.receipt.parent,prefix='.k3-receipt-')as d:
   tmp=Path(d)/'receipt.json'
   tmp.write_text(json.dumps(rec,ensure_ascii=False,sort_keys=True,indent=2)+'\n',encoding='utf-8')
   os.link(tmp,args.receipt)
 print('verified',len(stats),'of',len(files),'seconds',rec['total_s'],'this call',rec['elapsed_s'],flush=True)
if args.cache:work(args.cache.resolve())
else:
 with tempfile.TemporaryDirectory()as d:work(Path(d))
