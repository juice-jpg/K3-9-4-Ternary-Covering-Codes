import PacketTax
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldSixBill
set_option maxHeartbeats 24000000
open K3.OldSheet K3.OldPacket

structure Value where
  price : Nat
  tax : Nat

def extra (q:Quad) (v:Nat) := if dist 6 q.a q.b=6 then v else 0
def pay (q:Quad) (k s:Nat) :=
  (k &&& mask 6 == k) && allows 6 k 2 s &&
  decide (influence 6 k 3 q.a + influence 6 k 1 q.b + extra q (influence 6 k 2 q.c) +
          5*load s 6 < bill 6 k + 3*duty s 6 q.a + duty s 6 q.b + extra q (duty s 6 q.c))
def eligible (q:Quad) :=
  q.a=q.d ∧ ((dist 6 q.a q.b < 6 ∧ q.a=q.c) ∨ (dist 6 q.a q.b=6 ∧ dist 6 q.a q.c ≤ 4))
instance (q:Quad) : Decidable (eligible q) := by unfold eligible;infer_instance
def run (pick:Nat→Value) (q:Quad) :=
  if eligible q then
    let v:=pick (q.b*730 + if dist 6 q.a q.b=6 then q.c else 729)
    pay q (highPrice v.price) v.tax
  else true

def visit (f:Quad→Bool) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> f (form xs)
 | n+1,ys,xs=> candidates (visit f n) ys xs
theorem visitStep (f:Quad→Bool) (n:Nat) (q:Quad) (ys xs:List Quad):
    visit f (n+1) (q::ys) xs=(visit f n (q::ys) (q::xs) && visit f (n+1) ys xs) := by
  rw [visit,candidates,visit]
variable {xs ys zs : List Quad} {f:Quad→Bool} {p q:Quad} {n:Nat}
theorem walk (v:visit f n ys xs=true) (s:zs⊆ys) (l:zs.length=n) :
    ∃ ws:List Quad, (zs++xs).Perm ws ∧ f (form ws)=true := by
  induction n generalizing xs ys zs with
  | zero =>
    have z:zs=[]:=List.length_eq_zero_iff.mp l
    subst zs;rw [visit] at v;exact ⟨xs,List.Perm.refl _,v⟩
  | succ n ih =>
    induction ys with
    | nil =>
      have z:zs=[]:=List.eq_nil_of_subset_nil s
      rw [z] at l;cases l
    | cons a ys jh =>
      rw [visitStep,Bool.and_eq_true] at v
      by_cases m:a∈zs
      · have del:=List.perm_cons_erase m
        have e:zs.erase a⊆a::ys:=fun _ h=>s (List.mem_of_mem_erase h)
        obtain ⟨w,p,h⟩:=ih v.1 e (by rw [List.length_erase_of_mem m,l];rfl)
        refine ⟨w,?_,h⟩
        exact (del.append_right xs).trans (List.perm_middle.symm.trans p)
      · apply jh v.2
        intro x hx
        exact (List.mem_cons.mp (s hx)).resolve_left (fun e=>m (e ▸ hx))

def colors:=palette.filter (fun p=>p.a==p.d)
theorem thin (s:xs⊆palette) (eq:(form xs).a=(form xs).d) : xs⊆colors := by
  induction xs with
  | nil => exact List.nil_subset _
  | cons t l ih =>
    have hl:= (List.cons_subset.mp s).2
    have h:=Qsmall (paletteOK hl)
    have q:dig l.length t.a (form l).a=dig l.length t.d (form l).d :=eq
    have e:=congrArg (fun x:Nat=>x/3^l.length) q
    have e2:=congrArg (fun x:Nat=>x%3^l.length) q
    simp only [(dig_parts t.a h.1).1,(dig_parts t.d h.2.2.2).1] at e
    simp only [(dig_parts t.a h.1).2,(dig_parts t.d h.2.2.2).2] at e2
    exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨(List.cons_subset.mp s).1,by simp [e]⟩,ih hl e2⟩
end K3.OldSixBill
