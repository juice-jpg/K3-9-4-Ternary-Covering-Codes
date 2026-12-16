import ArcPair
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Arc
namespace Pair
variable (D:Pair cs I J a b)
include D
theorem nonzero (hc:c<3)(n:overlap cs I J a c=1):4≤group cs J c:=by
  have t:=D.F.low J c hc
  have v:group cs J c≠3:=fun g=>Pivot.noSingle D.F.shape D.F.cover D.ij D.A g n
  omega
theorem shape (h:overlap cs I J a b=2)(hd:d<3)(ad:d≠b):
    (overlap cs I J a d=1 ∧ group cs J d=4) ∨
    (overlap cs I J a d=0 ∧ group cs J d=7):=by
  obtain ⟨K,r,c,hc,g⟩:=D.another h
  have Y:Pair cs K J c b:=⟨D.F,r.2,hc,D.hb,g,D.B⟩
  have V:Pair cs I K a c:=⟨D.F,Ne.symm r.1,D.ha,hc,D.A,g⟩
  have w:=Y.equalOnly ⟨Ne.symm r.1,D.ij⟩ D.ha D.A
  have t:=V.equalOnly ⟨Ne.symm D.ij,Ne.symm r.2⟩ D.hb D.B
  obtain ⟨u,v,p⟩:=Tangent.wheel D.hb
  have s:=firstSum (cs:=cs) p J
  rw [D.F.shape.2.2,D.B] at s
  obtain ⟨x,y,z,T⟩:=unpack D.F D.A
  obtain ⟨x',y',z',W⟩:=unpack D.F g
  have a0:=overlapSum T J p;have a1:=overlapSum W J p
  have q:remote I K J:=⟨Ne.symm D.ij,Ne.symm r.2⟩
  have r':remote K I J:=⟨q.2,q.1⟩
  have solve {i j:Nat} (hi:i<3) (hj:j<3)
      (m:overlap cs I J a i+overlap cs I J a j=1)
      (n:overlap cs K J c i+overlap cs K J c j=1)
      (u:group cs J i+group cs J j=11) (pos:overlap cs I J a i=1):
      group cs J i=4 ∧ group cs J j=7:=by
    have h0:=V.gap q hj (by omega)
    have k0:overlap cs K J c i≠0:=by
      intro void;have e:=V.swap.gap r' hi void;omega
    have b0:=V.hollow t q hj (by omega) (by omega)
    have y0:=D.nonzero hi pos
    omega
  have d0:=p.first;have d1:=p.second;have d2:=p.third;have n0:=p.ab;have n1:=p.ac;have n2:=p.bc
  have choice:d=u ∨ d=v:=by omega
  by_cases e:overlap cs I J a u=1
  · have m0:=solve p.second p.third (by omega) (by omega) (by omega) e
    rcases choice with rfl|rfl
    · exact .inl ⟨e,m0.1⟩
    exact .inr ⟨by omega,m0.2⟩
  have m1:=solve p.third p.second (by omega) (by omega) (by omega) (by omega)
  rcases choice with rfl|rfl
  · exact .inr ⟨by omega,m1.2⟩
  exact .inl ⟨by omega,m1.1⟩
theorem max (h:overlap cs I J a b=2)(hd:d<3):group cs J d≤7:=by
  by_cases q:d=b
  · rw [q,D.B];decide
  have p:=D.shape h hd q;omega
theorem dart (h:overlap cs I J a b=2)(m:z∈cs)(i:digit z I=a)(j:digit z J≠b):
    Arrow cs I a J (digit z J) z:=by
  have p:=D.shape h (val z J) j
  have v:overlap cs I J a (digit z J)≠0:=fun e=>disjoint_imp e z m i rfl
  exact ⟨D.ij,by omega,by omega,m,i,rfl⟩
end Pair
#print axioms Pair.dart
end Arc
namespace Arc
structure Link (cs:List Nat)(I J:Col)(a b x y z w:Nat):Prop where
  A:Trio cs I a x y z
  B:Trio cs J b x y w
  ij:I≠J
  off:digit z J≠b
  out:digit w I≠a
namespace Link
variable (D:Link cs I J a b x y z w)
include D
theorem swap:Link cs J I b a x y w z:=⟨D.B,D.A,Ne.symm D.ij,D.out,D.off⟩
theorem flip:Link cs I J a b y x z w:=⟨D.A.swap,D.B.swap,D.ij,D.off,D.out⟩
theorem zw:z≠w:=by intro e;subst z;exact D.out D.A.az
theorem pair:Pair cs I J a b:=⟨D.A.F,D.ij,D.A.good,D.B.good,D.A.size,D.B.size⟩
theorem two:overlap cs I J a b=2:=by rw [D.A.piece];simp [on,D.B.ax,D.B.ay,D.off]
theorem arrow:Arrow cs I a J (digit z J) z:=D.pair.dart D.two D.A.mz D.A.az D.off
theorem narrow (r:remote I J K):group cs K (digit z K)≤5:=by
  obtain ⟨u,v,t⟩:=Tangent.wheel (val z K)
  have s:=firstSum (cs:=cs) t K
  rw [D.A.F.shape.2.2] at s
  have o:=overlapSum D.A K t
  have z0:overlap cs I K a (digit z K)≠0:=fun e=>disjoint_imp e z D.A.mz D.A.az rfl
  have a0:=D.pair.gap r t.second;have a1:=D.pair.gap r t.third
  have b0:=D.pair.otherOverlap r.1 t.second;have b1:=D.pair.otherOverlap r.1 t.third
  have n0:=D.A.F.low K u t.second;have n1:=D.A.F.low K v t.third
  by_cases q:group cs K (digit z K)≤5
  · exact q
  have p0:=seen D.arrow D.A.flip.swap r.1 r.2 t.second t.ab (by omega)
  have p1:=seen D.arrow D.A.flip.swap r.1 r.2 t.third t.ac (by omega)
  have m:=Spread.sumProd (K:=K) D.arrow t
  omega
theorem touched (r:remote I J K)(e:digit z K≠digit w K):digit z K=digit x K ∨ digit z K=digit y K:=by
  by_cases p:digit z K=digit x K ∨ digit z K=digit y K
  · exact p
  have t:overlap cs J K b (digit z K)=0:=by
    rw [D.B.piece];simp [on,Ne.symm (not_or.mp p).1,Ne.symm (not_or.mp p).2,Ne.symm e]
  have a:=D.swap.pair.gap ⟨r.2,r.1⟩ (val z K) t
  have h:=D.narrow r;omega

theorem agree (r:remote I J K):digit z K=digit w K:=by
  by_cases p:digit z K=digit w K
  · exact p
  have h:=D.touched r p
  have j:=D.swap.touched ⟨r.2,r.1⟩ (Ne.symm p)
  have t:=val z K;have s:=val w K
  obtain ⟨v,u,g⟩:=Tangent.wheel t
  have w0:=g.second;have w1:=g.third;have l:=g.ab;have m:=g.ac;have k:=g.bc
  have wx:digit x K=digit z K ∨ digit x K=digit w K:=by omega
  have wy:digit y K=digit z K ∨ digit y K=digit w K:=by omega
  have ne:digit x K≠digit y K:=by omega
  have a0:overlap cs I K a (digit w K)=1:=by
    rw [D.A.piece];simp only [on,if_neg p];split<;>split<;>omega
  have a1:overlap cs J K b (digit z K)=1:=by
    rw [D.B.piece];simp only [on,if_neg (Ne.symm p)];split<;>split<;>omega
  have y0:4≤group cs K (digit z K):=by
    have u0:=D.B.F.low K _ t
    have u1:=D.swap.pair.otherOverlap r.2 t;omega
  have y1:4≤group cs K (digit w K):=by
    have u0:=D.A.F.low K _ s
    have u1:=D.pair.otherOverlap r.1 s;omega
  have n {c:Nat}(hc:c<3)(nz:digit z K≠c)(nw:digit w K≠c):7≤group cs K c:=by
    have nx:digit x K≠c:=by omega
    have ny:digit y K≠c:=by omega
    apply D.pair.hollow D.two r hc
    · rw [D.A.piece];simp [on,nx,ny,nz]
    rw [D.B.piece];simp [on,nx,ny,nw]
  have ps:=firstSum (cs:=cs) g K
  rw [D.A.F.shape.2.2] at ps
  rcases (show digit w K=v ∨ digit w K=u by omega) with e|e
  · have q:=n w1 m (by omega);rw [e] at y1;omega
  have q:=n w0 l (by omega);rw [e] at y1;omega
end Link
#print axioms Link.agree
end Arc
namespace Arc
namespace Link
variable (D:Link cs I J a b x y z w)
include D
theorem forced (r:remote I J K)(m:digit y K=digit z K):
    group cs K (digit z K)=3 ∧ digit x K≠digit z K:=by
  have e:=D.agree r
  obtain ⟨u,v,t⟩:=Tangent.wheel (val z K)
  have s:=firstSum (cs:=cs) t K
  rw [D.A.F.shape.2.2] at s
  have p:=D.A.F.low K _ t.first
  have cost {d:Nat} (hd:d<3)(od:digit z K≠d):
      (digit x K≠d→7≤group cs K d) ∧ 4≤group cs K d:=by
    have f:digit y K≠d:=by omega
    have g:digit w K≠d:=by omega
    by_cases k:digit x K=d
    · have b0:overlap cs I K a d=1:=by rw [D.A.piece];simp [on,k,f,od]
      have u0:=D.A.F.low K d hd
      have c0:=D.pair.otherOverlap r.1 hd
      exact ⟨fun l=>False.elim (l k),by omega⟩
    have z0:=D.pair.hollow D.two r hd (by rw [D.A.piece];simp [on,k,f,od]) (by rw [D.B.piece];simp [on,k,f,g])
    exact ⟨fun _=>z0,by omega⟩
  have i:=cost t.second t.ab;have j:=cost t.third t.ac
  have h0:=t.ab;have h1:=t.ac;have n:=t.bc
  omega
theorem recoil (r:remote I J K)(m:digit y K=digit z K)(l:remote I J L)(v:L≠K):
    digit x L=digit z L:=by
  have t:=D.forced r m
  have c:Trio cs K (digit z K) y z w:=
    ⟨D.A.F,t.1,D.A.my,D.A.mz,D.B.mz,m,rfl,(D.agree r).symm,D.A.yz,D.B.yz,D.zw⟩
  have u:Link cs I K a (digit z K) y z x w:=⟨D.A.swap.flip,c,Ne.symm r.1,t.2,D.out⟩
  exact (u.agree ⟨l.1,v⟩).trans (D.agree l).symm
theorem separate (r:remote I J K):digit y K≠digit z K:=by
  intro e
  obtain ⟨L,u⟩:=outside [I,J,K] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at u
  obtain ⟨M,t⟩:=outside [I,J,K,L] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at t
  have g:remote I J L:=⟨u.1,u.2.1⟩
  have h:remote I J M:=⟨t.1,t.2.1⟩
  have q:=D.recoil r e g u.2.2
  have y0:=D.flip.recoil g q h t.2.2.2
  exact (D.forced h y0).2 (D.recoil r e h t.2.2.1)
end Link
#print axioms Link.separate
end Arc
end K3.Fair.Ridge
