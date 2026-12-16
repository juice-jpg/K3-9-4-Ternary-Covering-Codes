import OysterRun
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
variable {r:Gauge}
def blocker (u i:Nat):=
  let f:=field u i
  if f==0 then 0 else strand i &&& pass fillLo fillHi 5 f
def blockers (u:Nat):=blocker u 0 ||| blocker u 1 ||| blocker u 2 ||| blocker u 3 ||| blocker u 4 ||| blocker u 5 ||| blocker u 6 ||| blocker u 7 ||| blocker u 8
def offer (r:Gauge)(n t d z:Nat):=
  let p:=pool r n t d z
  if p==0 then 0 else
  let u:=needs r
  if u==0 then p else minus p (blockers u)
theorem Run.swept (h:Run r n t d z (x::vs))(p:0<t):(offer r n t d z).testBit x=true:=by
  have g:=h.fit x List.mem_cons_self
  have a:=h.pooled p
  have weak:∀i<9,(blocker (needs r) i).testBit x=false:=by
    intro i hi
    simp only [blocker]
    split
    · exact Nat.zero_testBit _
    rw [Nat.testBit_and,occupied g hi]
    by_cases c:x.testBit i=true
    · have s:∀j<4+5,(field (needs r) i).testBit j=true→(spare j).testBit x=false:=by
        intro j hj f
        rw [readField _ _ hj] at f
        apply Bool.eq_false_iff.mpr;intro w
        have u:=((negbit _ _ _).mp w).2
        rw [occupied g hj,h.toTracks.forcePair hi hj f c] at u
        contradiction
      rw [unclipped clothB s,Bool.and_false]
    rw [Bool.eq_false_iff.mpr c,Bool.false_and]
  have f:(blockers (needs r)).testBit x=false:=by
    simp only [blockers,Nat.testBit_or,weak 0 (by decide),
    weak 1 (by decide),
    weak 2 (by decide),
    weak 3 (by decide),
    weak 4 (by decide),
    weak 5 (by decide),
    weak 6 (by decide),
    weak 7 (by decide),
    weak 8 (by decide),Bool.false_or]
  have u:¬(pool r n t d z==0)=true:=by
    intro w;rw [beq_iff_eq.mp w,Nat.zero_testBit] at a;contradiction
  simp only [offer,if_neg u]
  split
  · exact a
  exact (negbit _ _ _).mpr ⟨a,f⟩
def race (f:Nat→Bool):Nat→Gauge→Nat→Nat→Nat→Nat→Bool
 | 0,_,_,_,_,p=>f p
 | n+1,r,t,d,z,p=>
   if t==0 then f (p*512^(n+1))
   else each (fun x=>race f n (r.advance x) (t-mass9 x) (cap x) (last x) (p*512+x))
     512 (offer r (n+1) t d z)
theorem Run.raced {f:Nat→Bool} (g:Run r n t d z vs)(ok:race f n r t d z p=true):
    f (traceCode p vs)=true:=by
  induction n generalizing r t d z p vs with
  | zero=>
    have k:=List.eq_nil_of_length_eq_zero g.len
    rw [k,traceCode];exact ok
  | succ n ih=>
    rw [race] at ok
    by_cases k:t=0
    · rw [if_pos (beq_iff_eq.mpr k)] at ok
      rwa [pad p (g.weight.trans k) g.fit,g.len]
    rw [if_neg (by simpa using k:¬(t==0)=true)] at ok
    cases vs with
    | nil=>have h:=g.len;simp at h
    | cons x vs=>
      have h:=passBit ok (g.swept (Nat.pos_of_ne_zero k))
      rw [traceCode]
      exact ih g.step h
theorem fastCheck {f:Nat→Bool} (ok:race f 14 new 36 9 511 0=true)(h:Plot vs):
    f (traceCode 0 vs)=true:=(start h).raced ok
#print axioms fastCheck
end K3.Oyster
