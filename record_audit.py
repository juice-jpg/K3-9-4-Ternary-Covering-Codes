#!/usr/bin/env python3
"""Audit the *input* and module dependency consistency of a Lean replay.
This is not a Lean checker. Running verify_graph.py from source is indispensable.
"""
import hashlib,sys,re,json,os,argparse
from pathlib import Path
if not __debug__:
 raise SystemExit('Python assertions are required; run without -O or -OO')
ver='6caaee842e9495688c1567e78c0e68dbb96942aa'
def digest(b):return hashlib.sha256(b).hexdigest()
def axiomLog(t,log):
 if re.search(r"(?m)^'"+re.escape(t)+r"' does not depend on any axioms\s*$",log):return []
 label=re.search(r"'"+re.escape(t)+r"' depends on axioms: \[([^\]]*)\]",log)
 assert label,(t,log[:180])
 axioms=set(x.strip()for x in label[1].split(','))
 assert axioms<={'propext','Classical.choice','Quot.sound'},(t,axioms)
 return sorted(axioms)
def check(rec,locate,stage=34):
 assert rec['git']==ver and 'version 4.19.0,'in rec['version']
 assert rec['flags']==['--trust=0','-j 1','-DwarningAsError=true']
 cs=rec['checked']
 assert rec['verified']==len(cs)
 roots=['FjordSummary']
 expectations={'FjordSummary':['K3.IceCap.primeThree','K3.IceCap.candidateCount'],'FjordFinish':['K3.IceCap.fourthRow','K3.IceCap.mixFourth']}
 if stage>=33:
  roots.append('SailsFinish')
  expectations['SailsFinish']=['K3.IceCap.discard','K3.IceCap.allGone']
 if stage>=34:
  roots.append('LowerFifteen')
  expectations['LowerFifteen']=['K3.IceCap.properQuota','K3.IceCap.noMarsh','K3.lower15']
  expectations['OysterThin']=['K3.Oyster.twoOptions']
  expectations['Breakwater']=['K3.Fair.Reef.Breakwater.narrow']
 summary=[];nbyte=0
 seen=set();openD=set()
 def reach(k):
  if k in seen:return
  assert k not in openD,k
  openD.add(k)
  for u in cs[k]['deps']:reach(u)
  openD.remove(k);seen.add(k)
 for r in roots:reach(r)
 assert seen==set(cs),sorted(set(cs)-seen)[:8]
 for k,e in sorted(cs.items()):
  assert re.fullmatch('[A-Za-z0-9]+',k)
  assert e['exit']==0 and e['git']==ver and e['seconds']>=0
  assert re.fullmatch('[0-9a-f]{64}',e['obj'])
  p=locate(k);assert p.is_file() and not p.is_symlink()
  b=p.read_bytes();nbyte+=len(b)
  assert digest(b)==e['source'],k
  assert not any(d in b for d in (b'/workspace',b'/home/agent',b'/opt/codex')),k
  text=b.decode('utf-8')
  imports=re.findall(r'^import\s+([0-9A-Za-z_.]+)\s*$',text,re.M)
  ex={'Std'} | ({'Lean.Elab.Term'} if k=='FjordDigits' else set())
  assert imports and set(imports)-ex==set(e['deps']),k
  assert all(cs[j]['obj']==d for j,d in e['deps'].items()),k
  assert not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx|unsafe|implemented_by|extern|opaque|partial|unseal|ofReduceBool)\b',text),k
  assert not re.search(r'error:|warning:|Lean.ofReduceBool|sorryAx',e['log']),k
  for s in re.findall(r'depends on axioms: \[([^\]]*)\]',e['log']):
   assert set(x.strip()for x in s.split(','))<={'Classical.choice','propext','Quot.sound'},k
  for t in expectations.get(k,[]):
   a=axiomLog(t,e['log']);print(t,a,flush=True)
  if k=='LowerFifteen':
   assert re.search(r'(?m)^theorem lower15\s*:\s*LowerBound 9 4 15\s*:=',text)
   assert re.search(r'(?m)^(?:K3\.)?lower15\s*:\s*(?:K3\.)?LowerBound 9 4 15\s*$',e['log']),e['log']
  summary.append([k,str(len(b)),e['source'],','.join(sorted(e['deps'])),str(e['seconds'])])
 print('Record integrity only',len(cs),'files',nbyte,'bytes',flush=True)
 return summary
def main():
 p=argparse.ArgumentParser()
 p.add_argument('receipt',type=Path)
 p.add_argument('--stage',type=int,choices=[32,33,34],default=34)
 a=p.parse_args()
 pref=Path(__file__).resolve().parent/'proof'
 rec=json.loads(a.receipt.read_bytes())
 assert set(k.stem for k in pref.glob('*.lean'))==set(rec['checked'])
 check(rec,lambda k:pref/(k+'.lean'),a.stage)
if __name__=='__main__':main()
