import PairTable
import Projection
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
variable {cs : List Nat} {x y : Nat} {i j : Col} {a p : Nat}
def letter (x : Nat) (i : Col) : T := ⟨digit x i,Nat.mod_lt _ (by decide)⟩
def third (x y : T) : T := ⟨(6-x.val-y.val)%3,Nat.mod_lt _ (by decide)⟩
def tag (x y z : T) : T := if z=x then 0 else if z=y then 1 else 2
def key (x y d : T) : T := if d=0 then x else if d=1 then y else third x y
theorem trits : ∀ x y : T, x≠y →
    third x y ≠ x ∧ third x y ≠ y ∧
    (∀ z : T, tag x y z=2 ↔ z=third x y) ∧
    (∀ z d : T, z.val=(key x y d).val ↔ (tag x y z).val=d.val) := by decide +kernel

def relabel (x y : Nat) : List Col → List T → List Nat
  | i::ks, d::q => (key (letter x i) (letter y i) d).val :: relabel x y ks q
  | _,_ => []
def prof (x y c : Nat) (ks : List Col) :=
  ks.map (fun k => tag (letter x k) (letter y k) (letter c k))
def Apart (x y : Nat) (ks : List Col) := ∀ k ∈ ks, letter x k ≠ letter y k
theorem labels (x y : Nat) (ks : List Col) (q : List T) (len : q.length=ks.length) :
    (relabel x y ks q).length=ks.length ∧ ternary (relabel x y ks q) := by
  induction ks generalizing q with
  | nil =>
    have e := List.length_eq_zero_iff.mp len
    simp [e,relabel,ternary]
  | cons k ks ih =>
    cases q with
    | nil => contradiction
    | cons d q =>
      obtain ⟨hl,ht⟩ := ih q (Nat.succ.inj len)
      rw [relabel,List.length_cons,List.length_cons,hl]
      refine ⟨rfl,?_⟩
      intro w h
      rcases List.mem_cons.mp h with rfl|m
      · exact Fin.isLt _
      · exact ht _ m
theorem relabel_dist (x y c : Nat) (ks : List Col) (q : List T)
    (sep : Apart x y ks) (len : q.length=ks.length) :
    mismatch (ks.map (digit c)) (relabel x y ks q) = misses (prof x y c ks) q := by
  induction ks generalizing q with
  | nil => simp [relabel,misses,prof,mismatch]
  | cons k ks ih =>
    cases q with
    | nil => contradiction
    | cons d q =>
      have u := ih q (fun j h => sep j (List.mem_cons_of_mem _ h)) (Nat.succ.inj len)
      have v := (trits _ _ (sep k (by simp))).2.2.2 (letter c k) d
      simp only [letter] at v
      simp only [relabel,List.map_cons,mismatch,prof,misses] at u ⊢
      rw [u]
      simp only [letter,v]

def tailCols : List Col := [7,6,5,4,3,2,1,0]
def rest (i : Col) := tailCols.map (exch 8 i)
def tgt (x y a : Nat) (i : Col) (q : List T) := encode (a::relabel x y (rest i) q)
theorem tailSpec : ∀ i : Col, (rest i).length=8 ∧ i ∉ rest i ∧ exch 8 i 8 = i :=
  by decide +kernel

theorem good_target (x y : Nat) (i : Col) (ha : a<3) (q : List T) (len : q.length=8) :
    tgt x y a i q < 3^9 ∧ decode 9 (tgt x y a i q) = a::relabel x y (rest i) q := by
  obtain ⟨w,t⟩ := labels x y (rest i) q (len.trans (tailSpec i).1.symm)
  have ok : ternary (a::relabel x y (rest i) q) := by
    intro d m
    rcases List.mem_cons.mp m with rfl|g
    · exact ha
    · exact t _ g
  have e : (a::relabel x y (rest i) q).length=9 := by rw [List.length_cons,w,(tailSpec i).1]
  have u := encode_bound _ ok
  have v := decode_encode _ ok
  rw [e] at u v
  exact ⟨u,v⟩

theorem reward (i : Col) (a c x y : Nat) (ha : a<3) (sep : Apart x y (rest i))
    (q : List T) (len : q.length=8) :
    gain 9 4 (rename (exch 8 i) c) (tgt x y a i q) =
      hit (prof x y c (rest i)) (4+on c i a) q := by
  have v := relabel_dist x y c (rest i) q sep (len.trans (tailSpec i).1.symm)
  unfold gain hit on
  rw [dist_is_hamming,decode9 _ (renamed_bound _ _),(good_target x y i ha q len).2]
  change (if mismatch ((8::tailCols).map (digit (rename (exch 8 i) c)))
     (a::relabel x y (rest i) q) ≤ 4 then 1 else 0) = _
  rw [List.map_cons,mismatch,digit_rename,(tailSpec i).2.2]
  have sw : tailCols.map (digit (rename (exch 8 i) c)) = (rest i).map (digit c) := by
    simp only [rest,List.map_map,Function.comp_def]
    apply List.map_inj_left.mpr
    exact fun _ _ => digit_rename _ _ _
  rw [sw,v]
  split <;> split <;> split <;> omega


theorem fixed_left (ks : List Col) :
    prof x y x ks = List.replicate ks.length 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [prof,List.map_cons,List.length_cons,List.replicate_succ] at ih ⊢
    rw [ih];simp [tag]
theorem fixed_right (ks : List Col) (sep : Apart x y ks) :
    prof x y y ks = List.replicate ks.length 1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have e := ih (fun j h => sep j (List.mem_cons_of_mem _ h))
    simp only [prof,List.map_cons,List.length_cons,List.replicate_succ] at e ⊢
    rw [e];simp [tag,Ne.symm (sep k (by simp))]

theorem point_limit (i : Col) (a c x y : Nat) (ha : a<3) (sep : Apart x y (rest i))
    (chosen : digit c i = a → c=x ∨ c=y) :
    total (targets 8 0 0) (fun q => gain 9 4 (rename (exch 8 i) c) (tgt x y a i q)) +
      88*on c i a ≤ 11*live (prof x y c (rest i)) := by
  have len : (prof x y c (rest i)).length=8 := by rw [prof,List.length_map,(tailSpec i).1]
  have val := match_count (prof x y c (rest i)) 0 0 (4+on c i a)
  rw [len] at val
  rw [total_eq _ _ _ (fun q m => reward i a c x y ha sep q (target_len 8 0 0 q m)),val]
  by_cases inside : digit c i=a
  · rw [show on c i a=1 by simp [on,inside]]
    change cost _ 0 0 5 + 88*1 ≤ _
    rcases chosen inside with xx|yy
    · rw [xx,fixed_left,(tailSpec i).1,endpoints.1]
      decide +kernel
    · rw [yy,fixed_right _ sep,(tailSpec i).1,endpoints.2]
      decide +kernel
  · rw [show on c i a=0 by simp [on,inside],Nat.add_zero]
    exact eleven _ len

theorem column_limit (G : PairFloor cs p) (len : cs.length≤p+6)
    (ha : a<3) (pairs : group cs i a=2)
    (chosen : ∀ c ∈ cs, digit c i = a → c=x ∨ c=y)
    (k : Col) (ki : k≠i) (sep : letter x k ≠ letter y k) :
    total cs (fun c => if tag (letter x k) (letter y k) (letter c k)=2 then 0 else 1) ≤ 8 := by
  let d := third (letter x k) (letter y k)
  have e := trits _ _ sep
  have no : overlap cs i k a d.val = 0 := by
    apply Eq.trans _ (show total cs (fun _ => 0)=0 by simp [total_const])
    apply total_eq
    intro c mem
    by_cases u : digit c i=a
    · have ne : digit c k≠d.val := by
        rcases chosen _ mem u with h|h
        · subst c;exact fun z => e.1 (Fin.ext z.symm)
        · subst c;exact fun z => e.2.1 (Fin.ext z.symm)
      simp [on,ne]
    · simp [on,u]
  have lo := G i k a d.val (Ne.symm ki) ha d.isLt no
  have part :
      total cs (fun c => if tag (letter x k) (letter y k) (letter c k)=2 then 0 else 1)
       + group cs k d.val = cs.length := by
    unfold group
    rw [←total_add]
    apply Eq.trans _ (show total cs (fun _ => 1)=cs.length by simp [total_const])
    apply total_eq
    intro c _
    have iff : tag (letter x k) (letter y k) (letter c k)=2 ↔ digit c k=d.val := by
      rw [e.2.2.1]
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    dsimp only [on]
    simp only [iff]
    split <;> decide
  omega

theorem no_separated_pair (hg : Good 9 cs) (hc : Covers 9 4 cs) (G : PairFloor cs p)
    (len : cs.length≤p+6) (ha : a<3) (pairs : group cs i a=2)
    (chosen : ∀ c ∈ cs, digit c i = a → c=x ∨ c=y)
    (sep : Apart x y (rest i)) : False := by
  have l1 : 560 ≤ total cs (fun c => total (targets 8 0 0)
        (fun q => gain 9 4 (rename (exch 8 i) c) (tgt x y a i q))) := by
    rw [total_swap]
    have one (q : List T) (mem : q ∈ targets 8 0 0) :
        1 ≤ total cs (fun c => gain 9 4 (rename (exch 8 i) c) (tgt x y a i q)) := by
      have h := (cover_swap hg hc 8 i) _ (good_target x y i ha q (target_len _ _ _ _ mem)).1
      simpa only [total,List.map_map,Function.comp_def] using sum_of_hit h
    have e := total_le _ (fun _ => 1) _ one
    rwa [total_const,target_size,Nat.mul_one] at e
  have l2 := total_le cs _ _ (fun c mem => point_limit i a c x y ha sep (chosen c mem))
  rw [total_add,total_lmul,total_lmul] at l2
  have l3 : total cs (fun c => live (prof x y c (rest i))) ≤ 64 := by
    have eq (c : Nat) : live (prof x y c (rest i)) =
        total (rest i) (fun k => if tag (letter x k) (letter y k) (letter c k)=2 then 0 else 1) := by
      simp only [live,prof,total,List.map_map,Function.comp_def]
    rw [total_eq _ _ _ (fun c _ => eq c),total_swap]
    have h := total_le (rest i) _ (fun _ => 8) (fun k hk =>
      column_limit G len ha pairs chosen k (fun z => (tailSpec i).2.1 (z ▸ hk)) (sep k hk))
    rwa [total_const,(tailSpec i).1] at h
  unfold group at pairs
  omega
#print axioms no_separated_pair
end K3.Double
