import FairLimit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
open K3.Tangent (Context Wheel)
variable {i j k l:Col}
theorem lightThree (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j) (p:light cs i a) (q:light cs j b)
    (r:light cs k c) (g:NoTriple cs i j k a b c) : 3≤twice cs i j k a b c :=
  Triple.three B ⟨i,j,k,a,b,c,ij,ki,kj,p,q,r,g⟩

theorem spread (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j) (p:light cs i a) (q:light cs j b)
    (e:overlap cs i j a b=0) (c:Nat) (hc:c<3) :
    overlap cs i k a c + overlap cs j k b c + group cs k c=7:=by
  obtain ⟨x,y,z,w,u,v,h⟩:=column B k
  have n (d:Nat) : NoTriple cs i j k a b d :=by
    intro t m
    by_cases t0:digit t i=a
    · exact .inr (.inl (disjoint_imp e t m t0))
    exact .inl t0
  have l:=lightThree B ij ki kj p q u (n x)
  have r:=lightThree B ij ki kj p q v (n y)
  have t:=Tangent.triple B ij ki kj p.1 q.1 h.1 (n z)
  have h0:twice cs i j k a b z≠0:=t.1
  have h1:twice cs i j k a b z≠1:=by
    intro x;have g:=t.2.1 x;rw [p.2,q.2,h.2] at g;omega
  have R:=w.cross cs i k a;have S:=w.cross cs j k b
  rw [p.2] at R;rw [q.2] at S
  unfold twice at l r h0 h1
  rcases w.cases hc with rfl|rfl|rfl
  · rw [u.2];omega
  · rw [v.2];omega
  · rw [h.2];omega
#print axioms spread
theorem noMatching (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (li:l≠i) (lj:l≠j) (lk:l≠k) (p:light cs i a) (q:light cs j b)
    (r:light cs k c) (s:light cs l d) (e:overlap cs i j a b=0) :
    1≤overlap cs k l c d:=by
  by_cases h:overlap cs k l c d=0
  · have t:=spread B ij ki kj p q e c r.1
    have w:=spread B ij li lj p q e d s.1
    rw [r.2] at t;rw [s.2] at w
    have cap:ceiling4 cs i j k l a b c d:=by
      intro x m
      have u:=disjoint_imp e x m;have v:=disjoint_imp h x m
      unfold on;split <;> split <;> split <;> split <;> omega
    have v:=fourCase B ij ki kj li lj lk p.1 q.1 r.1 s.1 cap
    rw [p.2,q.2,r.2,s.2] at v
    have z:=v.2.2 rfl
    unfold twice4 twice at z
    omega
  omega
#print axioms noMatching
#check noMatching
end K3.Fair
