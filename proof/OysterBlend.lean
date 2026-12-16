import OysterDye
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
variable {posTone negTone:Tone}
def blend (p q:Tone) :List Col→Nat→Tone
 | [],_=>p
 | i::A,w=>alter i (if w.testBit 0 then p i else q i) (blend p q A (w/2))
theorem blendClean (hp:Clean posTone)(hq:Clean negTone)(A:List Col)(w:Nat):
    Clean (blend posTone negTone A w):=by
  induction A generalizing w with
  | nil=>exact hp
  | cons i A ih=>
    intro j
    rw [blend,alter]
    split
    · split
      · exact hp i
      · exact hq i
    · exact ih _ j
theorem blendAt (h:A[i]?=some I)(d:A.Nodup)(w:Nat):
    blend posTone negTone A w I=if w.testBit i then posTone I else negTone I:=by
  induction A generalizing i w with
  | nil=>simp at h
  | cons k A ih=>
    rw [blend,alter]
    obtain ⟨m,d⟩:=List.nodup_cons.mp d
    cases i with
    | zero=>
      change some k=some I at h
      have e:=Option.some.inj h;subst k
      exact if_pos rfl
    | succ i=>
      change A[i]?=some I at h
      have ne:I≠k:=by
        intro z; subst k;exact m (List.mem_of_getElem? h)
      rw [if_neg ne,Nat.testBit_succ]
      exact ih h d _
def agrees (z p w:Nat):=cut9 (minus (p ^^^ w ^^^ 511) z)
theorem trueBit {x y:Bool}(h:x=true↔y=true):x=y:=by cases x <;> cases y <;> simp_all
theorem agreesBit (z p w:Nat)(h:i<9):
    (agrees z p w).testBit i=true ↔ z.testBit i=false ∧ p.testBit i=w.testBit i:=by
  rw [agrees,known _ h,negbit,Nat.testBit_xor,Nat.testBit_xor,lit h]
  cases z.testBit i <;> cases p.testBit i <;> cases w.testBit i <;> decide
theorem lowBits (h:x<512)(v:y<512)(t:∀i,i<9→x.testBit i=y.testBit i):x=y:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l:i<9
  · exact t i l
  have p:512≤2^i:=Nat.pow_le_pow_right (by decide:0<2) (by omega:9≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h p),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v p)]
theorem coloring (g:Polar s A cs)(o:Oriented s posTone negTone cs)(x w:Nat):
    agrees (mask s A x) (mask posTone A x) w=mask (blend posTone negTone A w) A x:=by
  have d:A.Nodup:=g.order.nodup_iff.mpr (by decide +kernel)
  apply lowBits
  · exact narrow _
  · have e:=fits (blend posTone negTone A w) A x;rw [exact9 g.order] at e;exact e
  intro i h
  obtain ⟨I,k⟩:=everywhere A g.order i h
  apply trueBit
  rw [agreesBit _ _ _ h,readBit _ _ k,blendAt k d]
  have e:=readBit s x k
  have f:=readBit posTone x k
  have z:= (o I).1
  have q:digit x I<3:=Nat.mod_lt _ (by decide)
  unfold Alternative at z
  have t:(mask s A x).testBit i=false ↔ digit x I≠s I:=by simp [←e]
  rw [t]
  cases w.testBit i with
  | true=>rw [f,if_pos rfl];omega
  | false=>
    rw [if_neg (by decide:false≠true)]
    have r:(mask posTone A x).testBit i=false ↔ digit x I≠posTone I:=by simp [←f]
    rw [r];omega
def quoteRow (z p S D W:Nat):=
  fare (Direct.width (busy z S D)) (Direct.width (fixedBits z (agrees z p W) S D))
theorem quoteValid (a:z<512)(b:x<512)(h:y<512):
    quoteRow z p x y w=pay 9 z (agrees z p w) x y 0:=by
  have e:busy z x y<512:=Nat.or_lt_two_pow (n:=9) (Nat.or_lt_two_pow (n:=9) a b) h
  have u:x &&& z<512:=Nat.lt_of_le_of_lt Nat.and_le_left b
  have r:minus (y &&& agrees z p w) x<512:=by
    unfold minus
    have m:y &&& agrees z p w<512:=Nat.lt_of_le_of_lt Nat.and_le_left h
    exact Nat.xor_lt_two_pow (n:=9) m (Nat.lt_of_le_of_lt Nat.and_le_left m)
  have t:fixedBits z (agrees z p w) x y<512:=Nat.or_lt_two_pow (n:=9) u r
  change fare (mass9 (busy z x y)) (mass9 (fixedBits z (agrees z p w) x y))=_
  rw [countMass e,countMass t,price (massCap _ _) (massCap _ _),pay,Nat.zero_add]
structure Actual (rs:Tiles):Prop where
  size:rs.length=14
  sign:∀i,i<9→Sign (label i rs)
  paid:∀S D W,S<512→D<512→512≤total rs (fun r=>quoteRow r.1 r.2 S D W)
theorem actualRows (h:Witness vs):
    ∃rs:Tiles,Actual rs ∧ vs=rs.map Prod.fst:=by
  obtain ⟨s,A,cs,g,rfl⟩:=h
  obtain ⟨p,q,o⟩:=orientation g
  refine ⟨tileMap s p A cs,⟨?_,?_,?_⟩,?_⟩
  · simp [tileMap,g.shape.2.2]
  · intro i l
    obtain ⟨I,k⟩:=everywhere A g.order i l
    rw [labels _ _ k];exact (o I).2
  · intro S D W v d
    have bp:Clean p:=fun i=>(o i).1.2.1
    have bq:Clean q:=fun i=>(o i).1.2.2.1
    have t:=capacityCount g (blendClean bp bq A W) S D
    unfold tileMap
    rw [along]
    apply Nat.le_trans t
    apply total_le
    intro x _
    have e:=fits s A x;rw [exact9 g.order] at e
    dsimp only
    rw [quoteValid e v d,coloring g o]
    exact Nat.le_refl _
  · simp [tileMap,List.map_map,Function.comp_def]
#print axioms actualRows
end K3.Oyster
