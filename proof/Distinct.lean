import Weighted
import Extension
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

/- Exact top-q bound with a threshold price.  The sum of excesses is over
   allowed vectors, not equivalence classes.  Repetitions do not raise
   the union's weight: eliminate them separately in the two pools. -/
theorem total_subset {s t : List Nat} (ns : s.Nodup) (st : s ⊆ t) (f : Nat → Nat) :
    total s f ≤ total t f := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (st (by simp : a ∈ a::s))
    obtain ⟨ha,ns⟩ := List.nodup_cons.mp ns
    have k : s ⊆ u ++ v := by
      intro b hb
      have h := st (List.mem_cons_of_mem _ hb)
      rw [List.mem_append,List.mem_cons] at h
      rcases h with g|rfl|g
      · exact List.mem_append.mpr (Or.inl g)
      · exact False.elim (ha hb)
      · exact List.mem_append.mpr (Or.inr g)
    have := ih ns k
    simp only [total_append,total_cons] at this ⊢
    omega

def topCap (pool : List Nat) (q : Nat) (value : Nat → Nat) (p : Nat) :=
  q*p + total pool (fun c => value c - p)

theorem top_bound {xs pool : List Nat} (hn : xs.Nodup) (sub : xs ⊆ pool)
    {q : Nat} (len : xs.length ≤ q) (value : Nat → Nat) (p : Nat) :
    total xs value ≤ topCap pool q value p := by
  have h := total_le xs value (fun c => p + (value c - p)) (by intro c _; dsimp only;omega)
  rw [total_add,total_const] at h
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right _ len)
    (total_subset hn sub (fun c => value c - p)))

def gain (n r c x : Nat) := if dist n c x ≤ r then 1 else 0
def score (n r : Nat) (F : List Nat) (w : Nat → Nat) (c : Nat) :=
  total F (fun x => w x * gain n r c x)

theorem sum_of_hit {n r x : Nat} {cs : List Nat} (h : Hit n r cs x) :
    1 ≤ total cs (fun c => gain n r c x) := by
  obtain ⟨c,mem,k⟩ := h
  have b := term_le_total mem (fun c => gain n r c x)
  simpa only [gain,if_pos k] using b

theorem hit_mono {n r x : Nat} {cs ds : List Nat} (h : Hit n r cs x) (sub : cs ⊆ ds) :
    Hit n r ds x := by
  obtain ⟨c,mem,k⟩ := h
  exact ⟨c,sub mem,k⟩

theorem union_bound {n a b : Nat} (F A B : List Nat) (w : Nat → Nat)
    (hc : ∀ x ∈ F, Hit n a A x ∨ Hit n b B x) :
    total F w ≤ total A (score n a F w) + total B (score n b F w) := by
  unfold score
  rw [total_swap A F (fun c x => w x * gain n a c x),
      total_swap B F (fun c x => w x * gain n b c x), ← total_add]
  apply total_le
  intro x hx
  rw [total_lmul, total_lmul, ← Nat.mul_add]
  have k : 1 ≤ total A (fun c => gain n a c x) + total B (fun c => gain n b c x) := by
    rcases hc x hx with h|h <;> have := sum_of_hit h <;> omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (w x) k

theorem distinct_leaf {n a b : Nat} (F A B P Q : List Nat)
    (w : Nat → Nat) (p q : Nat) (ap : A ⊆ P) (bq : B ⊆ Q)
    (cut : topCap P A.length (score n a F w) p +
        topCap Q B.length (score n b F w) q < total F w) :
    ¬(∀ x ∈ F, Hit n a A x ∨ Hit n b B x) := by
  intro hc
  obtain ⟨U,un,ua,au,ul⟩ := thin A
  obtain ⟨V,vn,vb,bv,vl⟩ := thin B
  have k := union_bound (n:=n) (a:=a) (b:=b) F U V w
    (fun x hx => (hc x hx).imp (fun h => hit_mono h au) (fun h => hit_mono h bv))
  have u := top_bound un (show U ⊆ P from fun _ hx => ap (ua hx)) ul (score n a F w) p
  have v := top_bound vn (show V ⊆ Q from fun _ hx => bq (vb hx)) vl (score n b F w) q
  exact (Nat.not_lt_of_ge (Nat.le_trans k (Nat.add_le_add u v))) cut

#print axioms distinct_leaf
end K3
