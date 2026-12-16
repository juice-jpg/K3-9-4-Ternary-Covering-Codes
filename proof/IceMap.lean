import IceOrbit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
def gain (p:Quad):Nat := Nat.shiftLeft 1 (Nat.mul 3 (Nat.sub 17
  (Nat.add (Nat.add (Nat.mul 9 p.b) (Nat.mul 3 p.c)) p.d)))
def raw : List Quad→Nat
 | []=>0
 | p::ps=>Nat.add (gain p) (raw ps)
def twist (t:Twist): List Quad→Nat
 | []=>0
 | p::ps=>Nat.add (gain (paint (turn t p))) (twist t ps)
def quick (xs:List Quad):Bool:=
 let a:=raw xs
 Nat.ble (twist .bc xs) a && Nat.ble (twist .cd xs) a && Nat.ble (twist .bd xs) a &&
 Nat.ble (twist .rot xs) a && Nat.ble (twist .rev xs) a
theorem gain_is (p:Quad):gain p=mass p:=by
 change (1:Nat) <<< (3*(17-(9*p.b+3*p.c+p.d))) = _
 rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
 rfl
theorem raw_is (xs:List Quad) : raw xs=vol xs:=by
 induction xs with
 | nil=> rfl
 | cons p ps ih=>rw [raw,gain_is,ih];rfl
theorem twist_is (t:Twist)(xs:List Quad) : twist t xs = vol (fresh t xs):=by
 induction xs with
 | nil=>rfl
 | cons p ps ih=>rw [twist,gain_is,ih];rfl
theorem quick_is (xs:List Quad): quick xs=true ↔ win xs=true:=by
  simp [quick,win,wheels,twist_is,raw_is,and_assoc]
def crawl (f:List Quad→Bool) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> f xs
 | n+1,ys,xs=> candidates (crawl f n) ys xs
theorem crawlStep (f:List Quad→Bool) (n:Nat) (q:Quad) (ys xs:List Quad):
    crawl f (n+1) (q::ys) xs=(crawl f n (q::ys) (q::xs) && crawl f (n+1) ys xs) := by
  rw [crawl,candidates,crawl]
variable {g:List Quad→Bool}
theorem walk (v:crawl g n ys xs=true) (s:zs⊆ys) (l:zs.length=n) :
    ∃ ws:List Quad, (zs++xs).Perm ws ∧ g ws=true := by
  induction n generalizing xs ys zs with
  | zero =>
    have z:zs=[]:=List.length_eq_zero_iff.mp l
    subst zs;rw [crawl] at v;exact ⟨xs,List.Perm.refl _,v⟩
  | succ n ih =>
    induction ys with
    | nil =>
      have z:zs=[]:=List.eq_nil_of_subset_nil s
      rw [z] at l;cases l
    | cons a ys jh =>
      rw [crawlStep,Bool.and_eq_true] at v
      by_cases m:a∈zs
      · have del:=List.perm_cons_erase m
        have e:zs.erase a⊆a::ys:=fun _ h=>s (List.mem_of_mem_erase h)
        obtain ⟨w,p,h⟩:=ih v.1 e (by rw [List.length_erase_of_mem m,l];rfl)
        refine ⟨w,?_,h⟩
        exact (del.append_right xs).trans (List.perm_middle.symm.trans p)
      · apply jh v.2
        intro x hx
        exact (List.mem_cons.mp (s hx)).resolve_left (fun e=>m (e ▸ hx))


def tag (v:Quad) := (v.b <<< 24)+(v.c <<< 12)+v.d
def liftTag (k:Nat):Quad:=⟨0,k >>> 24,k >>> 12 % 4096,k%4096⟩
def find (db:Nat→Nat) (k:Nat): Nat→Nat→Nat
 | 0,left=>left
 | n+1,left=>
   let y:=left+(1<<<n)
   if Nat.ble (db y) k then find db k n y else find db k n left
def ident (db:Nat→Nat) (v:Quad):= find db (tag v) 14 0
def pass (db:Nat→Nat) (xs:List Quad):Bool:=
  if quick xs then
    let i:=ident db (form xs)
    decide (i<14176 ∧ liftTag (db i)=form xs)
  else true
def Reach (db:Nat→Nat):Prop:=crawl (pass db) 7 palette []=true
theorem locateChief {A:Family} {db:Nat→Nat}(ok:Reach db)(h:A.ok x M L):
    ∃i,i<14176 ∧ Best A (liftTag (db i)):=by
  obtain ⟨xs,q⟩:=chiefExists h
  obtain ⟨ys,p,e⟩:=walk ok q.1.2.1 q.1.1
  rw [List.append_nil] at p
  have c:=q.order p
  have good:quick ys=true:=(quick_is ys).mpr c.wins
  simp only [pass,good,if_true,decide_eq_true_eq] at e
  exact ⟨_,e.1,by rw [e.2];exact c.1.2.2⟩
#print axioms locateChief

end K3.IceCap
