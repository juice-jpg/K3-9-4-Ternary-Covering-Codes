import ReefRank
import InletPlace
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Reef
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
namespace Marks
def joint (i j a b:Nat) := a*3^i+b*3^j
def freely (i j a b:Nat) := i==j || (joint i j a b<3^7 &&
     byPlace (joint i j a b) i==a && byPlace (joint i j a b) j==b)
theorem choose (hi:i<7)(hj:j<7)(ha:a<3)(hb:b<3)(h:i≠j) :
    ∃x<3^7,byPlace x i=a ∧ byPlace x j=b:=by
  have q:(List.range 7).all (fun i=>(List.range 7).all (fun j=>(List.range 3).all
       (fun a=>(List.range 3).all (freely i j a))))=true:=by decide +kernel
  have l:=List.all_eq_true.mp q i (List.mem_range.mpr hi)
  have z:=List.all_eq_true.mp l j (List.mem_range.mpr hj)
  have t:=List.all_eq_true.mp z a (List.mem_range.mpr ha)
  have m:=List.all_eq_true.mp t b (List.mem_range.mpr hb)
  simp only [freely,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,h,
    false_or] at m
  exact ⟨_,m.1.1,m.1.2,m.2⟩

def Position (f:Nat→Nat) (i j:Nat):Prop:=∀a<3,∃b<3,∀x<3^7,qty i a (f x)=qty j b x
theorem position (I:Iso 7 f)(hi:i<7):∃j<7,Position f i j:=by
  obtain ⟨j,hj,b,hb,m⟩:=backward I hi (show 0<3 by decide)
  refine ⟨_,hj,?_⟩
  intro a ha
  by_cases h:a=0
  · exact h.symm ▸ (show ∃b<3,∀x<3^7,qty i 0 (f x)=qty j b x from ⟨_,hb,m⟩)
  obtain ⟨k,hk,c,hc,g⟩:=backward I hi ha
  have kj:k=j:=by
    apply Classical.byContradiction;intro w
    obtain ⟨x,hx,v,u⟩:=choose hk hj hc hb w
    have q:=m x hx;have r:=g x hx
    rw [qty,qty,if_pos u] at q
    rw [qty,qty,if_pos v] at r
    split at q <;> split at r <;> omega
  subst k;exact ⟨_,hc,g⟩
theorem Position.equal (p:Position f i j)(hx:x<3^7)(hy:y<3^7) :
    byPlace (f x) i=byPlace (f y) i ↔ byPlace x j=byPlace y j:=by
  obtain ⟨b,_,g⟩:=p (byPlace (f x) i) (Nat.mod_lt _ (by decide))
  have l:=g _ hx;have r:=g _ hy
  rw [qty,qty,if_pos rfl] at l
  rw [qty,qty] at r
  split at l <;> split at r <;> split at r <;> omega
theorem positionInj (I:Iso 7 f) (hi:i<7) (hk:k<7) (p:Position f i j) (q:Position f k j):i=k:=by
  apply Classical.byContradiction;intro v
  obtain ⟨x,hx,x0,x1⟩:=choose hi hk (show 0<3 by decide) (show 1<3 by decide) v
  obtain ⟨y,hy,y0,y1⟩:=choose hi hk (show 0<3 by decide) (show 0<3 by decide) v
  obtain ⟨u,hu,rfl⟩:=I.onto _ hx;obtain ⟨t,ht,rfl⟩:=I.onto _ hy
  have z:=(q.equal hu ht).mpr ((p.equal hu ht).mp (x0.trans y0.symm))
  omega
end Marks
namespace Marks
theorem uniqueMap {e:Nat→Nat} {z:List Nat} (h:z.Nodup)
    (p:∀i∈z,∀j∈z,e i=e j→i=j) : (z.map e).Nodup:=by
  induction z with
  | nil=>exact List.nodup_nil
  | cons a z ih=>
    rw [List.map_cons,List.nodup_cons]
    obtain ⟨m,b⟩:=List.nodup_cons.mp h
    refine ⟨?_,ih b (fun i g j l=>p i (by simp [g]) j (by simp [l]))⟩
    intro x
    obtain ⟨v,g,q⟩:=List.mem_map.mp x
    exact m ((p v (by simp [g]) a (by simp) q) ▸ g)
theorem shuffle (I:Iso 7 f):∃g:Nat→Nat, ((List.range 7).map g).Perm (List.range 7) ∧
    ∀i<7,Position f i (g i):=by
  have b:∀i,∃j,i<7→j<7 ∧ Position f i j:=by
    intro i
    by_cases k:i<7
    · obtain ⟨j,h,u⟩:=position I k;exact ⟨j,fun _=>⟨h,u⟩⟩
    exact ⟨0,fun t=>False.elim (k t)⟩
  let g:=fun i=>Classical.choose (b i)
  have h:∀i<7,g i<7 ∧ Position f i (g i):=fun i=>Classical.choose_spec (b i)
  refine ⟨g,Inlet.full (uniqueMap List.nodup_range ?_) ?_ (List.length_map ..),fun i hi=>(h i hi).2⟩
  · intro i hi j hj eq
    have a:=List.mem_range.mp hi;have c:=List.mem_range.mp hj
    exact positionInj I a c (h i a).2 (by rw [eq];exact (h j c).2)
  intro w m
  obtain ⟨i,l,rfl⟩:=List.mem_map.mp m
  exact List.mem_range.mpr (h i (List.mem_range.mp l)).1
theorem equalSum {g A B:Nat→Nat} (p:((List.range 7).map g).Perm (List.range 7))
    (u:∀i<7,A i=B (g i)):total (List.range 7) A=total (List.range 7) B:=by
  rw [←total_perm p B]
  unfold total
  rw [List.map_map]
  exact congrArg List.sum (List.map_inj_left.mpr (fun i m=>u _ (List.mem_range.mp m)))
end Marks
namespace Marks
def kind (a b c:Nat) :=
 if a=b then (if a=c then 0 else 1)
 else if a=c then 2 else if b=c then 3 else 4
def forms (a b c:Nat) := total (List.range 7) (fun i=>
  8^kind (byPlace a i) (byPlace b i) (byPlace c i))
def size (h i:Nat) := h / 8^i % 8
def choose2 (n:Nat):=n*(n-1)/2
def choose3 (n:Nat):=n*(n-1)*(n-2)/6
def choose4 (n:Nat):=n*(n-1)*(n-2)*(n-3)/24
def room (r:Nat) :=
 let a:=size r 0
 let b:=a+1+size r 1
 let c:=b+1+size r 2
 a+choose2 b+choose3 c+choose4 (c+1+size r 3)
def scale (h i:Nat):=
 if i=0 then size h 0+1 else size h i*(size h i+1)+1
def step (h:Nat) : Nat→Nat
 | 0=>1
 | i+1=>step h i*scale h i
def lift (h a b c y:Nat) :=
 let i:=kind a b c
 if y=a then 0 else if i=0 ∨ y=b ∨ (a=b ∧ y=c) then step h i else (size h i+1)*step h i
def fee (h a b c i t:Nat) :=lift h (byPlace a i) (byPlace b i) (byPlace c i) t
def label (h a b c d:Nat) := total (List.range 7) (fun i=>fee h a b c i (byPlace d i))
def tag (a b c d:Nat):=
 let h:=forms a b c
 room h*2048+label h a b c d
theorem near (p:Position f i j) (ha:a<3^7) (hb:b<3^7) (hc:c<3^7):
    kind (byPlace (f a) i) (byPlace (f b) i) (byPlace (f c) i)=
    kind (byPlace a j) (byPlace b j) (byPlace c j):=by
  simp only [kind,p.equal ha hb,p.equal ha hc,p.equal hb hc]
theorem normal (I:Iso 7 f)(ha:a<3^7) (hb:b<3^7) (hc:c<3^7) (hd:d<3^7):
    tag (f a) (f b) (f c) (f d)=tag a b c d:=by
  obtain ⟨g,p,t⟩:=shuffle I
  have r:forms (f a) (f b) (f c)=forms a b c:=by
    unfold forms
    apply equalSum p
    intro i hi
    rw [near (t _ hi) ha hb hc]
  simp only [tag,r]
  apply congrArg _
  apply equalSum p
  intro i hi
  have e:=t i hi
  simp only [fee,lift,near e ha hb hc,e.equal hd ha,e.equal hd hb,e.equal ha hb,e.equal hd hc]
#print axioms normal
end Marks
namespace Marks
def code (q:Quad) := tag q.a q.b q.c q.d
def badge (s:Nat)(v:Quad):Bool :=
  s.testBit (code ⟨v.a,v.b,v.c,v.d⟩) &&
  s.testBit (code ⟨v.a,v.b,v.d,v.c⟩) &&
  s.testBit (code ⟨v.a,v.c,v.b,v.d⟩) &&
  s.testBit (code ⟨v.a,v.c,v.d,v.b⟩) &&
  s.testBit (code ⟨v.a,v.d,v.b,v.c⟩) &&
  s.testBit (code ⟨v.a,v.d,v.c,v.b⟩) &&
  s.testBit (code ⟨v.b,v.a,v.c,v.d⟩) &&
  s.testBit (code ⟨v.b,v.a,v.d,v.c⟩) &&
  s.testBit (code ⟨v.b,v.c,v.a,v.d⟩) &&
  s.testBit (code ⟨v.b,v.c,v.d,v.a⟩) &&
  s.testBit (code ⟨v.b,v.d,v.a,v.c⟩) &&
  s.testBit (code ⟨v.b,v.d,v.c,v.a⟩) &&
  s.testBit (code ⟨v.c,v.a,v.b,v.d⟩) &&
  s.testBit (code ⟨v.c,v.a,v.d,v.b⟩) &&
  s.testBit (code ⟨v.c,v.b,v.a,v.d⟩) &&
  s.testBit (code ⟨v.c,v.b,v.d,v.a⟩) &&
  s.testBit (code ⟨v.c,v.d,v.a,v.b⟩) &&
  s.testBit (code ⟨v.c,v.d,v.b,v.a⟩) &&
  s.testBit (code ⟨v.d,v.a,v.b,v.c⟩) &&
  s.testBit (code ⟨v.d,v.a,v.c,v.b⟩) &&
  s.testBit (code ⟨v.d,v.b,v.a,v.c⟩) &&
  s.testBit (code ⟨v.d,v.b,v.c,v.a⟩) &&
  s.testBit (code ⟨v.d,v.c,v.a,v.b⟩) &&
  s.testBit (code ⟨v.d,v.c,v.b,v.a⟩)
def Marked (s:Nat) (v:Quad):=badge s v=true
theorem head (g:Marked s v):Nat.testBit s (code v)=true:=by
  simp only [Marked,badge,Bool.and_eq_true] at g
  exact g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
theorem sameCode (s:Nat) (h:Risk v) (I:Iso 7 f) : badge s (v.app f)=badge s v:=by
  obtain ⟨a,b,c,d⟩:=h.good
  simp only [badge,code,Quad.app,normal I a b c d,
   normal I a b d c,
   normal I a c b d,
   normal I a c d b,
   normal I a d b c,
   normal I a d c b,
   normal I b a c d,
   normal I b a d c,
   normal I b c a d,
   normal I b c d a,
   normal I b d a c,
   normal I b d c a,
   normal I c a b d,
   normal I c a d b,
   normal I c b a d,
   normal I c b d a,
   normal I c d a b,
   normal I c d b a,
   normal I d a b c,
   normal I d a c b,
   normal I d b a c,
   normal I d b c a,
   normal I d c a b,
   normal I d c b a]
theorem moved (s:Nat) (v:Quad) (j:Nat) (h:Marked s v) : Marked s (move j v):=by
  simp only [Marked,badge,Bool.and_eq_true] at h ⊢
  match j with
  | 0 => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.2⟩, h.1.2⟩
  | 1 => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩, h.1.1.2⟩
  | k+2 => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩
theorem twice (v:Quad)(j:Nat) : move j (move j v)=v:=by
  match j with
  | 0 | 1 | _+2 =>rfl
theorem missing (s:Nat):Stable (fun q=>¬Marked s q):=by
  constructor
  · intro v f h b I
    rwa [Marked,sameCode s h I]
  intro v _ b j hp
  have m:=moved s _ j hp
  rw [twice] at m
  exact b m


def Layer (s:Nat):Prop:=∀{v:Quad}, Risk v→Marked s v
theorem showMarks {s:Nat}{t:Catalogue} (v:allOf (badge s) t=true) : Verified (Marked s) t:= audit v
theorem known {g:Catalogue} (b:Stage g)(e:Verified (Marked s) g):Layer s:=by
  intro v z
  apply Classical.byContradiction;intro h
  obtain ⟨u,_,l,k⟩:=b (missing s) z h
  exact l (e _ k)
#print axioms known
end Marks
end K3.Fair.Reef
