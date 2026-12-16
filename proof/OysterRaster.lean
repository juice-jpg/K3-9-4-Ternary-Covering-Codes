import OysterSpread
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
theorem stripesOK:spanOK stripeRow 0 512=true:=by decide +kernel
theorem checkStripe (h:u<512):
    testMark u=true ∧ testUnit u true=true ∧ testUnit u false=true ∧
    (∀k,k<10→testStripe u k true=true ∧ testStripe u k false=true):=by
  have e:=spanCovers stripesOK (Nat.zero_le u) h
  rw [stripeRow,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at e
  refine ⟨e.1.1.1,e.1.1.2,e.1.2,?_⟩
  intro k hk
  have v:=spanCovers e.2 (Nat.zero_le k) hk
  rw [Bool.and_eq_true] at v
  exact v
theorem initialMark (h:Sign u):marked.testBit (32*u+15)=true:=by
  have e:=(checkStripe h.1).1
  simpa [testMark,h.2.1,h.2.2] using e
theorem unitGap (h:u<512)(s:Bool):Gap multi (lane u s) 1 1:=by
  obtain ⟨_,b,c,_⟩:=checkStripe h
  cases s
  · exact aligned c
  · exact aligned b
theorem stripeGap (h:u<512)(k:Nat)(s v:Bool):
    Gap (stroke k v) (lane u s) 1 (pickSign u k s v):=by
  have l:limit k<10:=by unfold limit;split <;> omega
  have g:limit (limit k)=limit k:=by
    by_cases r:k<9
    · simp [limit,r]
    · simp [limit,r]
  have eq:u.testBit (limit k)=u.testBit k:=by
    unfold limit
    split
    · rfl
    next e=>
      have p:512≤2^k:=Nat.pow_le_pow_right (by decide:0<2) (by omega:9≤k)
      rw [Nat.testBit_lt_two_pow (show u<2^9 from h),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h p)]
  have t:testStripe u (limit k) s=true:=by
    have r:=(checkStripe h).2.2.2 _ l
    cases s
    · exact r.2
    · exact r.1
  rw [testStripe,Bool.and_eq_true] at t
  have b:positioned (stroke (limit k) v) (lane u s) (pickSign u (limit k) s v)=true:=by
    cases v
    · exact t.2
    · exact t.1
  simpa only [stroke,pickSign,g,eq] using (aligned b)
#print axioms stripeGap
end K3.Oyster
