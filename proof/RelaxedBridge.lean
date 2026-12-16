import RelaxedCases
import RelaxedP999
import DemandBridge
import Repaired
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Relaxed
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open Tariff (Slice)
open K3.OldCut (Can)
theorem promote (B:Can H M U) (w:Quota H M) (hm:M.length≤m) (eq:M.length+U.length=m+u) :
    ∃ M' U', M'.length=m ∧ U'.length=u ∧ Quota H M' ∧ Can H M' U' := by
  let j:=m-M.length
  have le:j≤U.length:=by unfold j;omega
  refine ⟨M++U.take j,U.drop j,?_,?_,?_,B.high,?_,?_,?_⟩
  · rw [List.length_append,List.length_take,Nat.min_eq_left le];dsimp [j];omega
  · rw [List.length_drop];dsimp [j];omega
  · intro i e a d
    have h:=w i e a d
    simp only [total_append] at h ⊢
    omega
  · exact One.append B.mid (fun _ h=>B.low _ (List.mem_of_mem_take h))
  · exact fun _ h=>B.low _ (List.mem_of_mem_drop h)
  intro t ht
  rcases B.cover t ht with e|⟨y,r,d⟩|⟨y,r,d⟩
  · exact .inl e
  · exact .inr (.inl ⟨y,List.mem_append.mpr (.inl r),d⟩)
  rw [←List.take_append_drop j U] at r
  rcases List.mem_append.mp r with z|z
  · exact .inr (.inl ⟨y,List.mem_append.mpr (.inr z),by omega⟩)
  · exact .inr (.inr ⟨y,z,d⟩)
theorem spend (T:Slice cs) (sh:Shape14 cs) (cov:Covers 9 4 cs) :
    Quota T.A6 T.B6:=by
  intro v hv a ha
  obtain ⟨l,⟨li,lj,lk⟩,h⟩:=T.coordinate hv
  have none (x:Nat) (hx:x∈cs):increment T.digits l a x<4:=by
    have p:T.digits x≤2:=no3 T.cap x hx
    unfold increment on
    split <;> omega
  have z:=Back.weak cs sh cov T.i T.j T.k l T.a T.b T.c a T.ij T.ki T.kj li lj lk T.A T.B T.C ha none
  have u:=add_digit (f:=T.digits) (no3 T.cap) l a
  have b:subgroup cs T.digits 2 l a ≤ CrossBridge.number cs T.digits 2:=by
    have y:=CrossBridge.partition cs T.digits 2 l
    have ea:a=0 ∨ a=1 ∨ a=2:=by omega
    rcases ea with rfl|rfl|rfl <;> omega
  simp only [Slice.A6,Slice.B6,Slice.alone,Slice.doubles,List.length_map,Slice.count, total_append,Slice.piece T.digits T.rest v a l h]
  unfold Slice.digits at *
  omega
theorem enough (q:Quota H M) (t:H.length+M.length+U.length=14):1≤H.length:=by
  have s : ∀ x, qty 0 0 x + qty 0 1 x + qty 0 2 x = 1:=by
    intro x
    have p : byPlace x 0 < 3:=Nat.mod_lt _ (by decide)
    unfold qty
    split <;> split <;> split <;> omega
  have h:=q 0 (by decide)
  have a:=h 0 (by decide)
  have b:=h 1 (by decide)
  have c:=h 2 (by decide)
  let A:=H++H++M
  have u:=total_add A (fun x => qty 0 0 x+qty 0 1 x) (qty 0 2)
  rw [show (fun x=>qty 0 0 x+qty 0 1 x+qty 0 2 x)=(fun x=>1) from funext s,
       total_const,Nat.mul_one,total_add] at u
  dsimp only [A] at u
  rw [List.length_append,List.length_append] at u
  omega
theorem normalizeOne (e:Empty [0] [] 11 2) (B:Can H M U) (w:Quota H M)
    (hi:H.length=1) (mi:M.length=11) (lo:U.length=2) : False:=by
  obtain ⟨x,rfl⟩:=List.length_eq_one_iff.mp hi
  obtain ⟨f,i,a⟩:=Back.origin (n:=6) (B.high x (by simp))
  have G:Live [x] [] M U:=⟨B,w⟩
  have z:=G.image i
  simp only [List.map_cons,List.map_nil,a] at z
  exact e (by rw [List.length_map,mi]) (by rw [List.length_map,lo]) z
theorem closeCore (e:Empty [0] [] 11 2) : K3.Double.R13Core:=by
  intro cs sh cov i j k a b c ij ki kj ha hb hc cap
  let T : Slice cs := ⟨i,j,k,a,b,c,ij,ki,kj,ha,hb,hc,cap⟩
  have q:=spend T sh cov
  have fit:=T.proj sh.1 cov
  have v : T.A6.length=CrossBridge.number cs T.digits 2:=by
    rw [Slice.A6,List.length_map,Slice.doubles,T.count]
  have w : T.B6.length=CrossBridge.number cs T.digits 1:=by
    rw [Slice.B6,List.length_map,Slice.alone,T.count]
  have total:T.A6.length+T.B6.length+T.C6.length=14:=by
    rw [Slice.A6,Slice.B6,Slice.C6,List.length_map,List.length_map,List.length_map,
      ←List.length_append,←List.length_append,T.partition.length_eq,sh.2.2]
  have g:=enough q total
  have once:T.A6.length=1 → 12≤T.B6.length:=by
    intro r
    by_cases t:T.B6.length≤11
    · obtain ⟨M,U,m,u,z,f⟩:=promote (u:=2) fit q t (by omega)
      exact False.elim (normalizeOne e f z r m u)
    omega
  have two:T.A6.length=2 → 9≤T.B6.length:=by
    intro r
    by_cases t:T.B6.length≤8
    · obtain ⟨M,U,m,u,z,f⟩:=promote (u:=4) fit q t (by omega)
      exact False.elim (noTwo f z r m u)
    omega
  have three:T.A6.length=3 → 5≤T.B6.length:=by
    intro r
    by_cases t:T.B6.length≤4
    · obtain ⟨M,U,m,u,z,f⟩:=promote (u:=7) fit q t (by omega)
      exact False.elim (noThree f z r m u)
    omega
  have cl:=CrossBridge.classify cap
  change T.A6.length=CrossBridge.number cs (CrossBridge.tally i j k a b c) 2 at v
  change T.B6.length=CrossBridge.number cs (CrossBridge.tally i j k a b c) 1 at w
  dsimp only at cl ⊢
  omega
#print axioms closeCore
#check closeCore
end K3.Fair.Relaxed
namespace K3.Bridge
open K3.Fair.Relaxed
theorem fullCross : K3.R13 := K3.Double.r13_of_core (closeCore emptyP999)
theorem residueNew (r14 : R14X)
    (r15 : Charges.SliceRoot 0) (r16 : Charges.SliceRoot 1) : Residue := by
  intro cs s cov
  obtain ⟨mn,p,cross⟩ := fullCross cs s cov
  have m := minimumX r14 s cov mn p cross
  refine ⟨m,?_⟩
  intro i j a b ij ha hb ga gb
  have q := quota_of_cross m cross ij ha hb ga gb
  have no (t : Nat) (r : TwoSlice t) : overlap cs i j a b ≠ t := by
    intro h
    obtain ⟨x,hx,_,_,bad⟩ := r cs s m i j a b ij ha hb ga gb h q
    exact bad (cov x hx)
  have u := no 0 (Charges.slice15 r15)
  have v := no 1 (Charges.slice16 r16)
  omega

theorem lower15New (r14 : R14X) (r15 : Charges.SliceRoot 0) (r16 : Charges.SliceRoot 1) (r17 : R17) :
    LowerBound 9 4 15 := reduce14 (residueNew r14 r15 r16) r17
#print axioms fullCross
#check fullCross
#print axioms lower15New
#check lower15New
end K3.Bridge
