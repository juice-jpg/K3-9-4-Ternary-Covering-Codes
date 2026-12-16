import OysterPetals
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
variable {rs:Tiles} {f:Nat→Nat→Bool}
noncomputable def signedPass (a j start:Nat)(ts:List Stroke)(n:Nat):Nat:=
 Nat.rec (motive:=fun _=>Nat) marked
  (fun t prev=>Nat.land prev (screen a j (passKey (Nat.add start t)) ts)) n
theorem signedPassBit (g:Actual rs)(p:j<9)(a start n:Nat):
    (signedPass a j start (ink j 0 (view a rs)) n).testBit (32*label j rs+15)=true:=by
  induction n with
  | zero=>exact initialMark (g.sign j p)
  | succ n ih=>
    let ts:=ink j 0 (view a rs)
    change ((signedPass a j start ts n) &&& screen a j (passKey (start+n)) ts).testBit _=true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨ih,litScreen g a j _ p⟩
def forkSign (start offset:Nat):=Nat.land (forkKey (Nat.add start offset)) 511
def forkDest (start offset:Nat):=Nat.shiftRight (forkKey (Nat.add start offset)) 9
def eraseSign (x u:Nat):=minus x (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 u) 15))
theorem carry (e:x.testBit (32*u+15)=true)(r:y≠u):(eraseSign x y).testBit (32*u+15)=true:=by
  rw [eraseSign,negbit]
  change x.testBit (32*u+15)=true ∧ (((1:Nat) <<< (32*y+15)).testBit (32*u+15)=false)
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  exact ⟨e,Nat.testBit_two_pow_of_ne (by change 32*y+15≠32*u+15;omega)⟩
noncomputable def scrub (f:Nat→Nat→Bool)(start n:Nat):Nat→Bool:=
  Nat.rec (motive:=fun _=>Nat→Bool) (fun x=>Nat.beq x 0)
    (fun k prev x=>f (forkSign start k) (forkDest start k) && prev (eraseSign x (forkSign start k))) n
theorem scrubKeeps {start:Nat}(p:scrub f start n x=true)(v:x.testBit (32*u+15)=true):
    ∃d,f u d=true:=by
  induction n generalizing x with
  | zero=>
    change Nat.beq x 0=true at p
    rw [Nat.beq_eq.mp p] at v
    simp at v
  | succ n ih=>
    change (f (forkSign start n) (forkDest start n) && scrub f start n (eraseSign x (forkSign start n)))=true at p
    rw [Bool.and_eq_true] at p
    by_cases e:forkSign start n=u
    · exact ⟨forkDest start n,e ▸ p.1⟩
    · exact ih p.2 (carry v e)
def target (k:Nat):=Nat.land (headKey k) 255
def opLen (k:Nat):=Nat.land (Nat.shiftRight (headKey k) 8) 65535
def opAt (k:Nat):=Nat.land (Nat.shiftRight (headKey k) 24) 65535
def childLen (k:Nat):=Nat.land (Nat.shiftRight (headKey k) 40) 1023
def childAt (k:Nat):=Nat.shiftRight (headKey k) 50
noncomputable def visit (fuel:Nat):Nat→Nat→Tiles→Bool:=
  Nat.rec (motive:=fun _=>Nat→Nat→Tiles→Bool) (fun _ _ _=>false)
   (fun _ prev k a vs=>
      let j:=target k
      let ts:=ink j 0 vs
      Nat.ble j 8 &&
       scrub (fun u d=>prev d (a ||| 2^j) (develop j u ts))
         (childAt k) (childLen k) (signedPass a j (opAt k) ts (opLen k))) fuel
theorem outcome (g:Actual rs)(p:visit n k a (view a rs)=true):False:=by
  induction n generalizing k a with
  | zero=>exact Bool.noConfusion p
  | succ n ih=>
    let j:=target k
    let ts:=ink j 0 (view a rs)
    change (Nat.ble j 8 &&
      scrub (fun u d=>visit n d (a ||| 2^j) (develop j u ts))
        (childAt k) (childLen k) (signedPass a j (opAt k) ts (opLen k)))=true at p
    rw [Bool.and_eq_true] at p
    have l:j<9:=Nat.lt_succ_of_le (Nat.ble_eq.mp p.1)
    obtain ⟨d,b⟩:=scrubKeeps p.2 (signedPassBit g l a (opAt k) (opLen k))
    rw [show develop j (label j rs) ts=view (a ||| 2^j) rs from opened a j] at b
    exact ih b
noncomputable def terminate (i:Nat):Bool:=
  visit 3 i 0 ((restore (catalog i) 14).map (fun z=>(z,0)))
theorem stops (h:terminate i=true):¬Witness (restore (catalog i) 14):=by
  intro e
  obtain ⟨rs,g,w⟩:=actualRows e
  unfold terminate at h
  rw [w,List.map_map] at h
  apply outcome (n:=3) (k:=i) (a:=0) g
  have e₀:glimpse 0=(fun r:Tile=>(r.1,0)):=by funext r;simp [glimpse,minus]
  simpa only [view,e₀,Function.comp_def] using h
#print axioms stops
end K3.Oyster
