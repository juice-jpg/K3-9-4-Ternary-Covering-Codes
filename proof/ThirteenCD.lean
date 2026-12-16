import ThirteenShell
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.Thirteen
open K3.OldTwelve K3.OldTwelve.Rich K3.OldEleven
variable {a z : Nat} {ms us ps : List Nat}

theorem diag (n a : Nat) : tag n a a a=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [tag,ih];simp [mark,Nat.add_comm]

theorem estimate (ha : a<243) (hz : z<243) :
    Five.due shell a a a=80 ∧ Five.benefit shell a a a z 0≤1 ∧
    Five.benefit shell a a a z 1≤5 ∧ Five.benefit shell a a a z 2≤25 := by
  have u := check shellPass (a:=a) (b:=a) (c:=a) (d:=z) ha ha ha hz
  obtain ⟨qa,qb,qc,qd⟩ := Five.valueCost validShell a a a z
  simp only [ruleCD,diag,↓reduceIte,qa,qb,qc,qd,Bool.and_eq_true,decide_eq_true_eq] at u
  exact ⟨u.1.1.1,u.1.1.2,u.1.2,u.2⟩

structure Big (a : Nat) (ms us ps : List Nat) : Prop where
  first : a<243
  mgood : Good 5 ms
  ugood : Good 5 us
  pgood : Good 5 ps
  cover : ∀ t<243,dist 5 a t≤3 ∨ Hit 5 2 ms t ∨ Hit 5 1 us t ∨ Hit 5 0 ps t

theorem budget (B : Big a ms us ps) :
    80≤total ms (fun x => Five.benefit shell a a a x 2) +
       total us (fun x => Five.benefit shell a a a x 1) +
       total ps (fun x => Five.benefit shell a a a x 0) := by
  let pay := fun r x t => if dist 5 x t ≤ r then Five.fee shell a a a t else 0
  rw [←(estimate B.first B.first).1,
      show (fun x => Five.benefit shell a a a x 2)=(fun x => total (List.range 243) (pay 2 x)) from rfl,
      show (fun x => Five.benefit shell a a a x 1)=(fun x => total (List.range 243) (pay 1 x)) from rfl,
      show (fun x => Five.benefit shell a a a x 0)=(fun x => total (List.range 243) (pay 0 x)) from rfl,
      total_swap _ _ (pay 2),total_swap _ _ (pay 1),total_swap _ _ (pay 0),←total_add,←total_add]
  apply total_le;intro t ht
  have e := Nat.le_trans (OldEleven.bound 5 a t) (show 5≤6 by decide)
  rcases maskRange validShell e e e with zero|⟨u,_,_⟩
  · unfold Five.fee;rw [zero];exact Nat.zero_le _
  change 3<dist 5 a t at u
  have via {x r : Nat} {xs : List Nat} (m : x∈xs) (d : dist 5 x t≤r) :
      Five.fee shell a a a t ≤ total xs (fun y => pay r y t) := by
    have v := term_le_total m (fun y => pay r y t)
    rwa [show pay r x t = Five.fee shell a a a t from if_pos d] at v
  rcases B.cover t (List.mem_range.mp ht) with h|⟨x,m,h⟩|⟨x,m,h⟩|⟨x,m,h⟩
  · omega
  · have k := via m h;omega
  · have k := via m h;omega
  · have k := via m h;omega

theorem outer (B : Big a ms us ps) : 80≤ms.length*25+us.length*5+ps.length := by
  have m := Five.cap (f:=fun x => Five.benefit shell a a a x 2) B.mgood
    (fun _ h => (estimate B.first h).2.2.2)
  have u := Five.cap (f:=fun x => Five.benefit shell a a a x 1) B.ugood
    (fun _ h => (estimate B.first h).2.2.1)
  have p := Five.cap (f:=fun x => Five.benefit shell a a a x 0) B.pgood
    (fun _ h => (estimate B.first h).2.1)
  have b := budget B
  omega

theorem C (B : Big a [] us []) (n : us.length≤12) : False := by
  have h := outer B;simp only [List.length_nil] at h;omega

theorem D (B : Big a ms us ps) (m : ms.length≤1) (u : us.length≤10)
    (p : ps.length≤1) : False := by
  have h := outer B;omega
#print axioms C
#print axioms D
end K3.Thirteen
