import FanClone
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fan
set_option maxHeartbeats 24000000
open K3.Double K3.Fair.Pivot K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
theorem lowerStand (h:Stand cs x y z L)(u:a<3):group cs L a≤5:=by
  have l:=val x L;have m:=val y L;have n:=val z L
  have p:=h.xy;have q:=h.xz;have r:=h.yz
  rcases (show a=digit x L ∨ a=digit y L ∨ a=digit z L by omega) with t|t|t <;> rw [t] <;>
    first |exact Nat.le_of_eq h.gy|exact Nat.le_of_eq h.gz|rw [h.gx];decide
namespace Range
variable (D:Range cs I J a x y z)
include D
theorem small (r:remote I J K)(h:c<3):group cs K c≤5:=by
  rcases D.select with p|p|p<;>exact lowerStand (p.shape K r) h
theorem twin (r:remote I J K)(hb:b<3)(g:group cs J b=3)
    (o:overlap cs I J a b=2)(nz:digit z J≠b)(m:w∈cs)(ew:part I a J b w=1):
    NoTriple cs I J K a b (digit z K) ∧
      twice cs I J K a b (digit z K)=4 ∧ digit z K=digit w K:=by
  have R:=D.split _ r
  have B:=D.core
  have V:=B.wheel R
  have cap:=B.dis (J:=J) (K:=K) (b:=b) (c:=digit z K)
    (fun e=>V.ac e.2) (fun e=>V.bc e.2) (fun e=>nz e.1)
  have d:=B.debt D.ij r.1 r.2 hb V.third cap
  have low:=D.small r V.third
  have num:=R.every _ V.third
  have r1:total cs (part I a J b)=1:=by have x:=part_split cs I J a b;omega
  have e:∀u∈cs,part I a J b u*part I a K (digit z K) u≤part I a J b u:=by
    intro u _
    have p:=part_le u I K a (digit z K)
    simpa using Nat.mul_le_mul_left (part I a J b u) p
  have p:prod cs (part I a J b) (part I a K (digit z K))≤1:=by
    rw [←r1];apply total_le;exact e
  dsimp only at d
  have eq:prod cs (part I a J b) (part I a K (digit z K))=1:=by omega
  have t:=flat e (eq.trans r1.symm) _ m
  rw [ew,Nat.one_mul] at t
  rw [p_over cap] at eq
  exact ⟨cap,by rw [twice,o,num,eq],((part_hit _ _ _ _ _).mp t).2.symm⟩
theorem collapse (hb:b<3)(g:group cs J b=3)(o:overlap cs I J a b=2)
    (ux:digit x J=b)(uy:digit y J=b)(uz:digit z J≠b):False:=by
  have e:=part_split cs I J a b
  have e1:total cs (part I a J b)=1:=by omega
  obtain ⟨w,m,h⟩:=witnesses (show 0<total cs (part I a J b) by omega)
  have t:=part_le w I J a b
  have ew:part I a J b w=1:=by omega
  obtain ⟨iw,jw⟩:=(part_hit _ _ _ _ _).mp ew
  have H:=D.core
  obtain ⟨k,r⟩:=pick D.ij
  have V:=D.twin r hb g o uz m ew
  let T:Slice cs:=⟨I,J,k,a,b,digit z k,D.ij,r.1,r.2,H.good,hb,val _ _,V.1⟩
  have q:T.doubles.length=4:=(lengths T H.F.shape).1.trans V.2.1
  have length:T.alone.length≤3:=by
    have c: T.alone.length+2*T.doubles.length=group cs I a+group cs J b+group cs k (digit z k):=(lengths T H.F.shape).2.1
    have d:=D.small r (val z k);have a0:=H.size;omega
  have a0:=H.wheel (D.split _ r)
  have xw:x≠w:=fun u=>iw (u ▸ H.ax)
  have yw:y≠w:=fun u=>iw (u ▸ H.ay)
  have zw:z≠w:=fun u=>iw (u ▸ H.az)
  have nd:[x,y,z,w].Nodup:=by simp [H.xy,H.xz,H.yz,xw,yw,zw]
  have s:∀L,T.out L→digit z L=digit w L:=fun _ p=>(D.twin ⟨p.1,p.2.1⟩ hb g o uz m ew).2.2
  apply singleCopy H.F T (fun L p=>H.wheel (D.split L ⟨p.1,p.2.1⟩)) s q length nd
  intro i l
  have kw:=V.2.2.symm
  have mx:=H.mx;have my:=H.my;have mz:=H.mz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with l|l|l|l <;> subst i <;>
    simp [Slice.doubles,Slice.digits,CrossBridge.tally,T,on,H.ax,H.ay,H.az,mx,my,mz,m,ux,uy,uz,iw,jw,kw,a0.ac,a0.bc]
theorem noPair (hb:b<3)(g:group cs J b=3)(o:overlap cs I J a b=2):False:=by
  have u:=o;rw [D.core.piece] at u
  unfold on at u
  split at u <;>split at u <;>split at u<;>
    first
    |omega
    |exact D.collapse hb g o (by assumption) (by assumption) (by assumption)
    |exact D.flip.collapse hb g o (by assumption) (by assumption) (by assumption)
    |exact D.swap.flip.collapse hb g o (by assumption) (by assumption) (by assumption)
end Range
#print axioms Range.noPair
namespace Crown
variable (D:Crown cs I J a x y z)
include D
theorem dues (b:Nat)(hb:b<3):6≤overlap cs I J a b+group cs J b:=by
  have F:=D.core.F
  have s:=D.core.size
  have low:=F.low J b hb
  have n:overlap cs I J a b=0→6≤group cs J b:=by
    intro o
    have k:=(K3.Bridge.fullCross cs F.shape F.cover).2.1 I J a b D.ij D.core.good hb o
    have ne:group cs J b≠5:=fun t=>D.emptyFive hb t o
    omega
  have t:overlap cs I J a b=1→5≤group cs J b:=by
    intro o
    obtain ⟨w,m,p,q⟩:=witness o
    have u:group cs J b≠3:=fun h=>noSingle F.shape F.cover D.ij s h o
    have v:group cs J b≠4:=fun h=>D.noArrow (b:=b) (w:=w) ⟨D.ij,h,o,m,p,q⟩
    omega
  have q:overlap cs I J a b=2→4≤group cs J b:=by
    intro o
    have ne:group cs J b≠3:=fun t=>D.range.noPair hb t o
    omega
  omega
theorem impossible :False:=by
  have p:=D.dues 0 (by decide);have q:=D.dues 1 (by decide);have r:=D.dues 2 (by decide)
  have s:=sum_groups cs J
  have t:=split_overlaps cs I J a
  rw [D.core.F.shape.2.2] at s
  rw [D.core.size] at t
  omega
end Crown
theorem noFan (B:Trio cs I a x y z)(ij:I≠J)(s:∀K,remote I J K→Spread cs I a K):False:=by
  have h:Range cs I J a x y z:=⟨B,ij,s⟩
  rcases h.select with u|u|u <;>exact u.impossible
#print axioms noFan
theorem unpack (F:Facts cs)(g:group cs I a=3):∃x y z,Trio cs I a x y z:=by
  let f:=fun v=>digit v I==a
  have aux (l:List Nat):(l.filter f).length=group l I a:=by
    induction l with
    |nil=>rfl
    |cons w l ih=>
      unfold group at *
      by_cases u:digit w I=a
      · rw [List.filter_cons,if_pos (by simp [f,u]),List.length_cons,ih,total_cons];simp [on,u,Nat.add_comm]
      rw [List.filter_cons,if_neg (by simp [f,u]),ih,total_cons];simp [on,u]
  have l: (cs.filter f).length=3:=(aux cs).trans g
  obtain ⟨x,L,p⟩:=OldTwelve.pickHead (xs:=cs.filter f) (by omega)
  rw [p,List.length_cons] at l
  obtain ⟨y,M,q⟩:=OldTwelve.pickHead (xs:=L) (by omega)
  rw [q,List.length_cons] at l
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp (show M.length=1 by omega)
  rw [q] at p
  have n:(cs.filter f).Nodup:=List.Pairwise.filter f F.shape.2.1
  rw [p] at n
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  have t:∀v∈[x,y,z],v∈cs ∧ digit v I=a:=by
    intro v m;rw [←p] at m;simpa [f] using m
  have i:=t x (by simp);have j:=t y (by simp);have k:=t z (by simp)
  exact ⟨x,y,z,F,g,i.1,j.1,k.1,i.2,j.2,k.2,n.1.1,n.1.2,n.2.1⟩
theorem absent (F:Facts cs)(g:group cs I a=3)(ij:I≠J):
    ∃K,remote I J K ∧ ∃b<3,overlap cs I K a b=0:=by
  obtain ⟨x,y,z,B⟩:=unpack F g
  by_cases h:∃K,remote I J K ∧ ∃b<3,overlap cs I K a b=0
  · exact h
  apply False.elim
  apply noFan B ij
  intro K r
  have q:=split_overlaps cs I K a
  rw [g] at q
  have v (b:Nat)(u:b<3):overlap cs I K a b≠0:=fun w=>h ⟨K,r,b,u,w⟩
  have i:=v 0 (by decide);have j:=v 1 (by decide);have k:=v 2 (by decide)
  refine ⟨r.1,?_⟩
  intro b hb
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;>omega
theorem twoMissing (shape:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3):
    ∃J K:Col,J≠I ∧ K≠I ∧ K≠J ∧ ∃b<3,∃c<3,
      overlap cs I J a b=0 ∧ overlap cs I K a c=0 ∧ 5≤group cs J b ∧ 5≤group cs K c:=by
  obtain ⟨x,y,z,B⟩:=unpack ⟨shape,cov⟩ g
  obtain ⟨L,t⟩:=outside [I] (by simp)
  have u:I≠L:=by intro p;exact t (by simp [p])
  obtain ⟨J,h,b,hb,v⟩:=absent B.F g u
  obtain ⟨K,k,c,hc,w⟩:=absent B.F g (Ne.symm h.1)
  have r:=(K3.Bridge.fullCross cs shape cov).2.1
  have m:=r I J a b (Ne.symm h.1) B.good hb v
  have n:=r I K a c (Ne.symm k.1) B.good hc w
  exact ⟨J,K,h.1,k.1,k.2,b,hb,c,hc,v,w,by omega,by omega⟩
#print axioms twoMissing
#check twoMissing
end K3.Fair.Fan
