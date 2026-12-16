import TwelveRegular
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
variable {cs : List Nat} {i j : Col} {a : Nat}

def agreements (js : List Col) (x y : Nat) :=
  total js fun i => on y i (digit x i)

def rowCost (cs : List Nat) (i j : Col) :=
  total cs (fun x => overlap cs i j (digit x i) (digit x j))
theorem moment (js : List Col) (cs : List Nat) :
    total cs (fun x => total cs (fun y => agreements js x y * agreements js x y)) =
    total js (fun i => total js (fun j => rowCost cs i j)) := by
  have per (x : Nat) :
      total cs (fun y => agreements js x y*agreements js x y) =
      total js (fun i => total js (fun j => overlap cs i j (digit x i) (digit x j))) := by
    have d (y : Nat) : agreements js x y*agreements js x y =
        total js (fun i => total js (fun j => on y i (digit x i)*on y j (digit x j))) := by
      simp only [agreements,total_lmul,total_mul]
    rw [total_eq cs _ _ (fun y _ => d y)]
    rw [total_swap cs js (fun y i => total js (fun j => on y i (digit x i)*on y j (digit x j)))]
    apply total_eq;intro i _
    exact total_swap cs js (fun y j => on y i (digit x i)*on y j (digit x j))
  rw [total_eq cs _ _ (fun x _ => per x)]
  rw [total_swap cs js (fun x i => total js (fun j => overlap cs i j (digit x i) (digit x j)))]
  apply total_eq;intro i _
  exact total_swap cs js (fun x j => overlap cs i j (digit x i) (digit x j))

theorem splitDigit (cs : List Nat) (i : Col) (f : Nat → Nat → Nat) :
    total cs (fun x => f x (digit x i)) =
    total cs (fun x => on x i 0*f x 0) + total cs (fun x => on x i 1*f x 1) +
    total cs (fun x => on x i 2*f x 2) := by
  rw [←total_add,←total_add]
  apply total_eq
  intro x _
  have h : digit x i<3 := Nat.mod_lt _ (by decide)
  rcases (show digit x i=0 ∨ digit x i=1 ∨ digit x i=2 by omega) with e|e|e <;> simp [on,e]

theorem partCost (B : Context cs) (ri : Regular cs i) (rj : Regular cs j) (ij : i≠j)
    (ha : a<3) :
    total cs (fun x => on x i a * overlap cs i j a (digit x j))=6 := by
  have sum := split_overlaps cs i j a
  rw [ri a ha] at sum
  have per (q : Nat) (hq : q<3) :
      total cs (fun x => on x j q * (on x i a * overlap cs i j a q)) =
      3*overlap cs i j a q-2 := by
    have s : total cs (fun x => on x j q * (on x i a * overlap cs i j a q)) =
        overlap cs i j a q * overlap cs i j a q := by
      change _ = (total cs fun x => on x i a * on x j q) * _
      rw [←total_mul]
      exact total_eq _ _ _ (fun _ _ => by ac_rfl)
    rw [s]
    have u := full B ri rj ij ha hq
    have v := regCap B ri rj ij ha hq
    rcases (show overlap cs i j a q=1 ∨ overlap cs i j a q=2 by omega) with e|e <;>
      rw [e] <;> decide
  rw [splitDigit cs j (fun x q => on x i a*overlap cs i j a q),
    per 0 (by decide),per 1 (by decide),per 2 (by decide)]
  have g:=full B ri rj ij ha (b:=0) (by decide)
  have v:=full B ri rj ij ha (b:=1) (by decide)
  have w:=full B ri rj ij ha (b:=2) (by decide)
  omega

theorem cellCost (B : Context cs) (ri : Regular cs i) (rj : Regular cs j) :
    rowCost cs i j = if i=j then 48 else 18 := by
  unfold rowCost
  by_cases e : i=j
  · subst j
    rw [if_pos rfl,total_eq cs _ (fun _ => 4) (by
      intro x _
      rw [overlap_self]; exact ri (digit x i) (Nat.mod_lt _ (by decide))),total_const,B.len]
  · rw [if_neg e,splitDigit cs i (fun x a => overlap cs i j a (digit x j)),
      partCost B ri rj e (a:=0) (by decide),partCost B ri rj e (a:=1) (by decide),
      partCost B ri rj e (a:=2) (by decide)]
#print axioms cellCost
end K3.OldTwelve

namespace K3.OldTwelve
variable {cs : List Nat}

theorem curve (r : Nat) : 5*r≤r*r+6 := by
  by_cases h : 5≤r
  · have l := Nat.mul_le_mul_right r h;omega
  exact (show ∀ x : Fin 5, 5*x.val≤x.val*x.val+6 by decide +kernel) ⟨r,by omega⟩

theorem lowerRow (B : Context cs) (js : List Col) (n : js.length=8)
    (regular : ∀ i∈js, Regular cs i) (x : Nat) (m : x ∈ cs) :
    118≤total cs (fun y => agreements js x y * agreements js x y) := by
  let f := fun y => agreements js x y
  have self : f x=8 := by
    simp [f,agreements,on,total_const,n]
  have mass : total cs f=32 := by
    dsimp only [f,agreements]
    rw [total_swap cs js (fun y i => on y i (digit x i))]
    rw [total_eq js _ (fun _ => 4) (by
      intro i mi;exact regular i mi (digit x i) (Nat.mod_lt _ (by decide))),total_const,n]
  have k : total cs (fun y => 5*f y + (if x=y then 30 else 0)) ≤
      total cs (fun y => f y*f y +6) := by
    apply total_le
    intro y _
    by_cases e : x=y
    · subst y;rw [if_pos rfl,self];decide
    · rw [if_neg e,Nat.add_zero];exact curve _
  rw [total_add,total_lmul,mass,Rich.atOne cs B.unique m 30,total_add,total_const,B.len] at k
  change 118≤total cs (fun y => f y*f y)
  omega

theorem noEight (B : Context cs) (w : Col) (regular : ∀ i : Col, i≠w → Regular cs i) : False := by
  let js := cols.erase w
  have n : js.length=8 := (show ∀ w : Col, (cols.erase w).length=8 by decide +kernel) w
  have reg : ∀ i∈js, Regular cs i := by
    intro i m
    exact regular i ((show ∀ i w : Col, i∈cols.erase w → i≠w by decide +kernel) i w m)
  have k := total_le cs (fun _ => 118) _ (lowerRow B js n reg)
  rw [total_const,B.len,moment] at k
  have eq : total js (fun i => total js (fun j => rowCost cs i j)) =
      total js (fun i => total js (fun j => if i=j then 48 else 18)) := by
    apply total_eq;intro i mi
    exact total_eq _ _ _ (fun j mj => cellCost B (reg i mi) (reg j mj))
  have a : ∀ w : Col, total (cols.erase w) (fun i =>
      total (cols.erase w) (fun j => if i=j then 48 else 18))=1392 := by decide +kernel
  rw [eq,a w] at k;omega

theorem twoShort (B : Context cs) :
    ∃ i j : Col, i≠j ∧ ¬Regular cs i ∧ ¬Regular cs j := by
  have any (w : Col) : ∃ i : Col, i≠w ∧ ¬Regular cs i := by
    apply Classical.byContradiction
    intro denied
    apply noEight B w
    intro i ne
    exact Classical.byContradiction (fun h => denied ⟨i,ne,h⟩)
  obtain ⟨i,_,hi⟩ := any 0
  obtain ⟨j,m,hj⟩ := any i
  exact ⟨i,j,m.symm,hi,hj⟩
#print axioms twoShort
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Double
theorem inject {α β : Type} [DecidableEq β] {us : List α} {vs : List β} (f : α → β)
    (nd : us.Nodup) (mem : ∀ i∈us, f i∈vs)
    (eq : ∀ i∈us, ∀ j∈us, f i=f j → i=j) : us.length≤vs.length := by
  induction us generalizing vs with
  | nil => simp
  | cons i us ih =>
    have mi := mem i List.mem_cons_self
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    have less : us.length≤(vs.erase (f i)).length := by
      apply ih d
      · intro j m
        have ne : f j ≠ f i := by
          intro e
          have u := eq j (List.mem_cons_of_mem _ m) i List.mem_cons_self e
          exact no (u ▸ m)
        exact (List.mem_erase_of_ne ne).mpr (mem j (List.mem_cons_of_mem _ m))
      · exact fun j m k n => eq j (List.mem_cons_of_mem _ m) k (List.mem_cons_of_mem _ n)
    rw [List.length_erase_of_mem mi] at less
    have pos : 0<vs.length := by cases vs <;> simp_all
    rw [List.length_cons];omega

theorem size_of_sub {xs ys : List Nat} (nd : xs.Nodup) (m : xs ⊆ ys) :
    xs.length ≤ ys.length :=
  inject (vs:=ys) id nd (fun _ h => m h) (fun _ _ _ _ e => e)

theorem split {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x=true <;> simp [h] <;> omega

theorem inF {cs : List Nat} {i : Col} {a x : Nat} :
    x∈fiber cs i a ↔ x∈cs ∧ digit x i=a := by simp [fiber]

theorem shared {cs : List Nat} {i j : Col} {a b x : Nat} :
    x∈fiber (fiber cs i a) j b ↔ x∈cs ∧ digit x i=a ∧ digit x j=b := by
  simp only [inF,and_assoc]

def avoid (cs : List Nat) (i j : Col) (a b : Nat) :=
  (fiber cs i a).filter fun x => !(decide (digit x j=b))
theorem avoidLen (cs : List Nat) (i j : Col) (a b : Nat) :
    overlap cs i j a b + (avoid cs i j a b).length=group cs i a := by
  have u := split (fun x => decide (digit x j=b)) (fiber cs i a)
  change (fiber (fiber cs i a) j b).length+(avoid cs i j a b).length=(fiber cs i a).length at u
  rwa [fiber_group,fiber_group,fiber_pair] at u
theorem inA {cs : List Nat} {i j : Col} {a b x : Nat} :
    x∈avoid cs i j a b ↔ x∈cs ∧ digit x i=a ∧ digit x j≠b := by
  simp [avoid,inF,and_assoc]

theorem oneItem {xs : List Nat} (l : xs.length=1) :
    ∃ x ∈ xs, ∀ y∈xs, y=x := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
  exact ⟨x,by simp,fun _ h => List.mem_singleton.mp h⟩
theorem oneCell {cs : List Nat} {i j : Col} {a b : Nat} (one : overlap cs i j a b=1) :
    ∃ x, (x∈cs ∧ digit x i=a ∧ digit x j=b) ∧
    ∀ y, y∈cs → digit y i=a → digit y j=b → y=x := by
  obtain ⟨x,m,h⟩ := oneItem (xs:=fiber (fiber cs i a) j b) (by rw [fiber_group,fiber_pair,one])
  exact ⟨x,shared.mp m,fun y t u v => h y (shared.mpr ⟨t,u,v⟩)⟩

theorem allCols : ∀ i : Col, i∈cols := by decide +kernel
theorem colsUnique : cols.Nodup := by decide +kernel
theorem cSize : cols.length=9 := by decide +kernel
#print axioms inject
end K3.OldTwelve
