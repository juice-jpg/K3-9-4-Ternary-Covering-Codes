import PacketStack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldPacket
set_option maxHeartbeats 12000000
variable {n r k x u m : Nat}
theorem roll235 {d : Nat} (hd:d<3) (f : Nat→Nat) :
    total (List.range 3) (fun j => f (2+d-j)) ≤ total (List.range 5) f := by
  rw [show List.range 3=[0,1,2] from rfl,show List.range 5=[0,1,2,3,4] from rfl]
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with h|h|h <;> subst d <;>
    simp only [total_cons,total_nil] <;> simp <;> omega

theorem upper (hk:bounded k 511) (hn:n≤6) (hx:x<3^n) (o r:Nat) :
    income n k o x r ≤ cell (kernel n r*k) (o+top n+key n x) := by
  induction n generalizing x r o with
  | zero =>
    unfold income
    rw [Nat.pow_zero,show List.range 1=[0] from rfl,kernel,Nat.one_mul,top,key]
    simp [total_cons,total_nil,cost,key,dist]
  | succ n ih =>
    cases r with
    | zero => exact at0 hx _ _
    | succ r =>
      let d := x/3^n
      have hd:d<3 := Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
      let i := o+top (n+1)+key (n+1) x
      rw [income,bank,local5 hk hn]
      let f:=fun j=>cell (channel n r k j * pp (j*5^n)) i
      apply Nat.le_trans _ (roll235 hd f)
      apply total_le
      intro j hj
      have ht:=List.mem_range.mp hj
      have e : i=o+j*5^n+top n+key n (x%3^n)+(2+d-j)*5^n := by
        dsimp only [i];rw [top,key,Nat.sub_mul,Nat.add_mul]
        have g:=Nat.mul_le_mul_right (5^n) (show j≤2 by omega)
        dsimp only [d];omega
      dsimp only [f];rw [e,dshift,channel]
      let q:=if 2+d-j=2 then r+1 else r
      have xlo:x%3^n<3^n:=Nat.mod_lt _ (Nat.pow_pos (by decide))
      apply Nat.le_trans _ (ih (by omega) xlo (o+j*5^n) q)
      apply Nat.le_of_eq;apply total_eq;intro t mt
      have h:=List.mem_range.mp mt
      rw [OldEleven.digitstep n x j t h,cost_step n k o j t h]
      have eq : OldEleven.miss (x/3^n) j + dist n (x%3^n) t ≤ r+1 ↔ dist n (x%3^n) t ≤ q := by
        dsimp only [q,d,OldEleven.miss]
        split <;> split <;> omega
      simp only [eq]

theorem reach (hk:bounded k 511) (hn:n≤6) (hx:x<3^n) (r : Nat) :
    income n k 0 x r ≤ influence n k r x := by
  simpa only [Nat.zero_add,influence] using upper hk hn hx 0 r

theorem boundedFive (n k r:Nat) (hk:bounded k 511) (hn:n≤6) {u:Nat}
    (hc:fit (2*5^n) (kernel n r*k) u=true) (small:u<half)
    (hx:x<3^n) : income n k 0 x r≤u :=
  Nat.le_trans (reach hk hn hx _) (accepted hc (weight (prices hk hn r) (lim6 hn)) small _)


open K3.Thirteen
variable {a b c d q p lo md pt : Nat} {H M U : List Nat}

theorem charge (B:Loose H M U) (hk:bounded k 511) :
    bill 5 k≤total H (fun y=>income 5 k 0 y 2) +
      total M (fun y=>income 5 k 0 y 1)+total U (fun y=>income 5 k 0 y 0) := by
  let pay := fun r y t => if dist 5 y t≤r then cost 5 k 0 t else 0
  unfold income
  rw [←budget hk (by decide : 5≤6),total_swap H _ (pay 2),total_swap M _ (pay 1),total_swap U _ (pay 0),
        ←total_add,←total_add]
  apply total_le;intro t ht
  have via {y r : Nat} {xs : List Nat} (m:y∈xs) (h:dist 5 y t≤r):
      cost 5 k 0 t ≤ total xs (fun z=>pay r z t) := by
    have g:=term_le_total m (fun z=>pay r z t)
    rwa [show pay r y t=cost 5 k 0 t from if_pos h] at g
  rcases B.cover t (List.mem_range.mp ht) with ⟨y,m,h⟩|⟨y,m,h⟩|⟨y,m,h⟩
  · have v:=via m h;omega
  · have v:=via m h;omega
  · have v:=via m h;omega

theorem exclude (ok : check 5 k lo md pt a b c d = true)
    (B : Loose [a,b,c,d,q] M [p]) (len:M.length=7) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨sig,pl⟩,ll⟩,ml⟩,pw⟩,lw⟩,mw⟩,unpaid⟩ := ok
  have hk:=clean (n:=5^5) (p:=511) sig (by decide)
  have ptb:=accepted pw (weight hk (by decide : 511≤half)) (Nat.lt_of_le_of_lt pl (by decide))
  have p0: income 5 k 0 p 0≤pt:=by
    have g:=at0 (n:=5) (x:=p) (B.lgood p List.mem_cons_self) 0 k
    have kz:kernel 5 0=pp (top 5) := by rw [kernel]
    rw [kz,Nat.mul_comm,show 0+top 5+key 5 p=0+key 5 p+top 5 by omega,dshift] at g
    exact Nat.le_trans g (ptb _)
  have lm:=OldTwelve.Five.cap (f:=fun y=>income 5 k 0 y 1) B.mgood
    (fun _ h=>boundedFive 5 k 1 hk (by decide) lw ll h)
  rw [len] at lm
  have mm:=boundedFive 5 k 2 hk (by decide) mw ml (B.good q (by simp))
  have fa:=reach (x:=a) hk (by decide : 5≤6) (B.good a (by simp)) 2
  have fb:=reach (x:=b) hk (by decide : 5≤6) (B.good b (by simp)) 2
  have fc:=reach (x:=c) hk (by decide : 5≤6) (B.good c (by simp)) 2
  have fd:=reach (x:=d) hk (by decide : 5≤6) (B.good d (by simp)) 2
  have h:=charge B hk
  simp only [total_cons,total_nil] at h
  omega
#print axioms exclude

end K3.OldPacket
