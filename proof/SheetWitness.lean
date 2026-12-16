import SheetIso
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldSheet
set_option maxHeartbeats 11000000
open K3.Thirteen
variable {p q : Quad} {xs ys:List Quad} {f:Nat→Nat} {a b c d n:Nat}
def tri (a b c : Nat) := if dist 5 a b≠4 ∧ dist 5 a c≠4 ∧ dist 5 b c≠4 then 1 else 0
def tally (q:Quad) := tri q.a q.b q.c+tri q.a q.b q.d+tri q.a q.c q.d+tri q.b q.c q.d
structure Fails (q:Quad) : Prop where
  bad : tally q≠1
  witness : ∃ z x M, Loose (row q++[x]) M [z] ∧ M.length=7

theorem small (F:Fails q) : GoodQ (3^5) q := by
  obtain ⟨z,x,M,B,_⟩:=F.witness
  exact ⟨B.good q.a (by simp [row]),B.good q.b (by simp [row]),B.good q.c (by simp [row]),B.good q.d (by simp [row])⟩
theorem flipDist (n a b:Nat) : dist n a b = dist n b a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [dist,dist,ih (a%3^n) (b%3^n)]
    simp only [show (a/3^n=b/3^n) ↔ (b/3^n=a/3^n) from eq_comm]
theorem tri12 (a b c:Nat) : tri b a c=tri a b c := by
  unfold tri;rw [flipDist _ b a]
  simp only [and_comm, and_left_comm,and_assoc]
theorem tri23 (a b c:Nat) : tri a c b=tri a b c := by
  unfold tri;rw [flipDist _ c b]
  simp only [and_comm,and_left_comm,and_assoc]
theorem mapGood {xs:List Nat} (I:Iso 5 f) (g:Good 5 xs) : Good 5 (xs.map f) := by
  intro x mx;obtain ⟨y,m,rfl⟩:=List.mem_map.mp mx
  exact I.valid _ (g _ m)
theorem mapHit {xs:List Nat} (I:Iso 5 f) (g:Good 5 xs) (h:Hit 5 n xs a) (ha:a<3^5) :
    Hit 5 n (xs.map f) (f a) := by
  obtain ⟨x,m,r⟩:=h
  exact ⟨_,List.mem_map_of_mem m,by rwa [I.dists _ _ (g _ m) ha]⟩
theorem relocateMap {H M L:List Nat} (I:Iso 5 f) (B:Loose H M L):
    Loose (H.map f) (M.map f) (L.map f) where
  good := mapGood I B.good
  mgood := mapGood I B.mgood
  lgood := mapGood I B.lgood
  cover := by
    intro x hx;obtain ⟨a,ha,rfl⟩:=I.onto _ hx
    rcases B.cover a ha with u|v|w
    · exact .inl (mapHit I B.good u ha)
    · exact .inr (.inl (mapHit I B.mgood v ha))
    · exact .inr (.inr (mapHit I B.lgood w ha))
theorem Fails.image (F:Fails q) (I:Iso 5 f) : Fails (q.app f) := by
  obtain ⟨a,b,c,d⟩:=small F
  obtain ⟨z,x,M,B,len⟩:=F.witness
  refine ⟨?_,f z,f x,M.map f,relocateMap I B,by rwa [List.length_map]⟩
  simpa only [tally,tri,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ a d,
      I.dists _ _ b c,I.dists _ _ b d,I.dists _ _ c d] using F.bad
def move (j:Nat) (q:Quad) : Quad :=
  match j with
  | 0 => ⟨q.b,q.a,q.c,q.d⟩
  | 1 => ⟨q.a,q.c,q.b,q.d⟩
  | _ => ⟨q.a,q.b,q.d,q.c⟩
theorem moveRow (j:Nat) (q:Quad) : (row q).Perm (row (move j q)) := by
  match j with
  | 0 => exact List.Perm.swap _ _ _
  | 1 => exact .cons _ (.swap _ _ _)
  | n+2 => exact .cons _ (.cons _ (.swap _ _ _))
theorem Fails.turn (F:Fails q) (j:Nat) : Fails (move j q) := by
  obtain ⟨z,x,M,B,l⟩:=F.witness
  refine ⟨?_,z,x,M,relocate B ((moveRow j q).append_right [x]),l⟩
  have h:=F.bad;unfold tally at h ⊢
  match j with
  | 0 => simp only [move,tri12 q.a q.b];omega
  | 1 => simp only [move,tri23 q.a q.b q.c,tri12 q.b q.c];omega
  | n+2 => simp only [move,tri23 q.a q.c q.d,tri23 q.b q.c q.d];omega
theorem moveSmall (j:Nat) (h:GoodQ 3 q) : GoodQ 3 (move j q) := by
  obtain ⟨a,b,c,d⟩:=h
  match j with
  | 0 => exact ⟨b,a,c,d⟩
  | 1 => exact ⟨a,c,b,d⟩
  | n+2 => exact ⟨a,b,d,c⟩
theorem moveForm (j:Nat) (xs:List Quad) : form (xs.map (move j))=move j (form xs) := by
  induction xs with
  | nil => match j with | 0 | 1 | _+2 => rfl
  | cons q l ih =>
    rw [List.map_cons,form,List.length_map,ih,form]
    match j with | 0 | 1 | _+2 => rfl
def perm : List Nat → Quad → Quad
 | [],p => p
 | j::js,p => move j (perm js p)
theorem permRows (l:List Nat) (ok:proper xs) (h:Fails (form xs)) :
    proper (xs.map (perm l)) ∧ Fails (form (xs.map (perm l))) := by
  induction l with
  | nil =>
    rw [show perm []=id from rfl,List.map_id];exact ⟨ok,h⟩
  | cons j js ih =>
    rw [show perm (j::js)=move j ∘ perm js from rfl,←List.map_map,moveForm]
    refine ⟨?_,ih.2.turn j⟩
    intro p hp
    obtain ⟨z,m,rfl⟩:=List.mem_map.mp hp
    exact moveSmall j (ih.1 z m)

end K3.OldSheet
