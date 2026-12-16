import IceBasisB
import Walrus
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
/-- A family of valid instances; row permutations and coordinate isometries do not leave it. -/
structure Family where
 ok : Nat → List Nat → List Nat → Prop
 counts : ∀{x M L}, ok x M L → M.length=6 ∧ L.length=7
 words : ∀{x M L}, ok x M L → x<3^7 ∧ Good 7 M ∧ Good 7 L
 act : ∀{x M L f}, ok x M L → Iso 7 f → ok (f x) (M.map f) (L.map f)
 rear : ∀{x M L D}, ok x M L → M.Perm D → ok x D L
 cover : ∀{x M L}, ok x M L → ∀t<3^7,
     dist 7 x t≤4 ∨ (∃y∈M, dist 7 y t≤3) ∨ (∃z∈L,dist 7 z t≤2)
variable {A:Family}
def left (v:Quad) (t:Nat):Nat:=
  if 4<dist 7 v.a t ∧ 3<dist 7 v.b t ∧ 3<dist 7 v.c t ∧ 3<dist 7 v.d t then 1 else 0
def loss (v:Quad) := total (List.range (3^7)) (left v)
def chosen (v:Quad) := [v.b,v.c,v.d]
def Ready (A:Family) (v:Quad) := ∃M L,A.ok v.a (chosen v++M) L
def Best (A:Family) (v:Quad) := Ready A v ∧ ∀w:Quad,Ready A w → loss v ≤ loss w

theorem minimal {α:Type} (g:α→Nat) (P:α→Prop) (h:∃x,P x):
    ∃x,P x ∧ ∀y,P y→g x≤g y:=by
  obtain ⟨x,h⟩:=h
  suffices aux:∀n,∀x,P x→g x=n→∃x,P x ∧ ∀y,P y→g x≤g y from aux _ _ h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro z b c
    by_cases lower:∃y,P y ∧ g y<n
    · obtain ⟨y,p,k⟩:=lower;exact ih _ k _ p rfl
    refine ⟨z,b,?_⟩
    intro y p
    exact c ▸ Nat.le_of_not_lt (fun t=>lower ⟨y,p,t⟩)

theorem byLength (nd:C.Nodup) (sub:C⊆D) (len:D.length≤C.length) : C.Perm D:=by
  induction C generalizing D with
  | nil=>
    have e:D=[]:=List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    subst D;exact .nil
  | cons a C ih=>
    obtain ⟨abs,nd'⟩:=List.nodup_cons.mp nd
    have x:a∈D:=sub List.mem_cons_self
    have p:=List.perm_cons_erase x
    have s:C⊆D.erase a:=by
      intro y m
      have k:=p.mem_iff.mp (sub (List.mem_cons_of_mem a m))
      exact (List.mem_cons.mp k).resolve_left (fun e=>abs (e ▸ m))
    exact ((ih nd' s (by rw [List.length_erase_of_mem x];rw [List.length_cons] at len;omega)).cons a).trans p.symm

theorem isoRange (I:Iso 7 f): (List.range (3^7)).Perm ((List.range (3^7)).map f):=by
  refine byLength List.nodup_range ?_ (by simp only [List.length_map,Nat.le_refl])
  intro y m
  obtain ⟨x,k,rfl⟩:=I.onto y (List.mem_range.mp m)
  exact List.mem_map_of_mem (List.mem_range.mpr k)

theorem Ready.good (u:Ready A v): GoodQ (3^7) v:=by
  obtain ⟨M,L,o⟩:=u
  obtain ⟨a,b,_⟩:=A.words o
  exact ⟨a,b _ (by simp [chosen]),b _ (by simp [chosen]),b _ (by simp [chosen])⟩

theorem lossIso (g:GoodQ (3^7) v) (I:Iso 7 f):loss (v.app f)=loss v:=by
  rw [loss,total_perm (isoRange I),loss]
  have r:(total ((List.range (3^7)).map f) (left (v.app f))) =
      total (List.range (3^7)) (fun x=>left (v.app f) (f x)):=by
    simp only [total,List.map_map,Function.comp_def]
  rw [r];apply total_eq;intro t m
  have b:=List.mem_range.mp m
  simp only [left,Quad.app,I.dists _ _ g.1 b,I.dists _ _ g.2.1 b,
    I.dists _ _ g.2.2.1 b,I.dists _ _ g.2.2.2 b]

theorem Best.image (u:Best A v)(I:Iso 7 f):Best A (v.app f):=by
  refine ⟨?_,by rw [lossIso u.1.good I];exact u.2⟩
  obtain ⟨M,L,o⟩:=u.1
  exact ⟨M.map f,L.map f,A.act o I⟩

theorem Best.perm (u:Best A v)(a:v'.a=v.a)(p:(chosen v).Perm (chosen v')):Best A v':=by
  have e:loss v'=loss v:=by
    apply total_eq;intro t _
    have eq (w:Quad):left w t=if 4<dist 7 w.a t ∧ ∀x∈chosen w,3<dist 7 x t then 1 else 0:=by
      simp [left,chosen]
    rw [eq,eq,a]
    have iff:(∀x∈chosen v',3<dist 7 x t)↔(∀x∈chosen v,3<dist 7 x t):=by
      exact ⟨fun h x m=>h x (p.mem_iff.mp m),fun h x m=>h x (p.mem_iff.mpr m)⟩
    simp only [iff]
  refine ⟨?_,by rw [e];exact u.2⟩
  obtain ⟨M,L,o⟩:=u.1
  exact ⟨M,L,by rw [a];exact A.rear o (p.append_right M)⟩

theorem bestExists (h:A.ok x M L):∃v:Quad,Best A v:=by
  apply minimal loss (Ready A)
  have g: M.length=6 := (A.counts h).1
  rcases M with _|⟨a,M⟩
  · simp at g
  rcases M with _|⟨b,M⟩
  · simp at g
  rcases M with _|⟨c,M⟩
  · simp at g
  exact ⟨⟨x,a,b,c⟩,M,L,h⟩
#print axioms bestExists
#print axioms Best.perm

variable {A:Family}
inductive Twist where
 | bc | cd | bd | rot | rev
def wheels : List Twist := [.bc,.cd,.bd,.rot,.rev]
def turn (t:Twist)(p:Quad):Quad:=match t with
 | .bc => ⟨p.a,p.c,p.b,p.d⟩
 | .cd => ⟨p.a,p.b,p.d,p.c⟩
 | .bd => ⟨p.a,p.d,p.c,p.b⟩
 | .rot => ⟨p.a,p.c,p.d,p.b⟩
 | .rev => ⟨p.a,p.d,p.b,p.c⟩
theorem turned (t:Twist)(p:Quad) : (chosen p).Perm (chosen (turn t p)):=by
  have f:([p.b,p.c,p.d] : List Nat).Perm [p.c,p.b,p.d]:= List.Perm.swap _ _ _
  have g:([p.b,p.c,p.d] : List Nat).Perm [p.b,p.d,p.c]:= (List.Perm.swap _ _ _).cons _
  cases t with
  | bc=>exact f
  | cd=>exact g
  | rot=>exact f.trans ((List.Perm.swap _ _ _).cons _)
  | rev=>exact g.trans (List.Perm.swap _ _ _)
  | bd=>exact (g.trans (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).cons _)
theorem turnForm (t:Twist) (xs:List Quad) : form (xs.map (turn t))=turn t (form xs):=by
  induction xs with
  | nil=>cases t <;> rfl
  | cons p xs ih=>
    rw [List.map_cons,form,form,List.length_map,ih]
    cases t <;> rfl
def fresh (t:Twist)(xs:List Quad):=(xs.map (turn t)).map paint
def Page (A:Family)(xs:List Quad):Prop:=xs.length=7 ∧ xs⊆palette ∧ Best A (form xs)
theorem Page.turns (B:Page A xs)(t:Twist):Page A (fresh t xs):=by
  have p:proper (xs.map (turn t)):=by
    intro v m
    obtain ⟨u,mu,rfl⟩:=List.mem_map.mp m
    obtain ⟨a,b,c,d⟩:=paletteOK B.2.1 _ mu
    cases t <;> simp only [turn,GoodQ,a,b,c,d,and_self]
  obtain ⟨q,f,F,e⟩:=convert p
  rw [List.length_map,B.1] at F
  rw [turnForm] at e
  refine ⟨by rw [fresh,List.length_map,List.length_map,B.1],q,?_⟩
  have k:=B.2.2.perm (by cases t <;> rfl) (turned t (form xs))
  exact e ▸ k.image F
theorem Page.order (B:Page A xs)(p:xs.Perm ys):Page A ys:=by
  obtain ⟨f,F,g⟩:=permute p (paletteOK B.2.1)
  rw [B.1] at F
  refine ⟨p.length_eq.symm.trans B.1,fun _ m=>B.2.1 (p.mem_iff.mpr m),?_⟩
  exact g ▸ B.2.2.image F
theorem canStart (h:A.ok x M L) : ∃xs,Page A xs:=by
  obtain ⟨v,b⟩:=bestExists h
  obtain ⟨xs,len,p,r⟩:=pack (n:=7) b.1.good
  obtain ⟨s,f,F,q⟩:=convert p
  rw [len] at F
  rw [r] at q
  exact ⟨xs.map paint, by rw [List.length_map,len],s,q ▸ b.image F⟩

def mass (p:Quad):Nat:=8^(17-(9*p.b+3*p.c+p.d))
def vol (xs:List Quad):Nat:=total xs mass
def win (xs:List Quad):Bool:=wheels.all fun t=>decide (vol (fresh t xs)≤vol xs)
def Chief (A:Family)(xs:List Quad):Prop:=Page A xs ∧
    ∀ys:List Quad,Page A ys→(8^18-vol xs)≤(8^18-vol ys)
theorem Chief.order (B:Chief A xs)(p:xs.Perm ys):Chief A ys:=by
  refine ⟨B.1.order p,?_⟩
  have e:vol xs=vol ys:=total_perm p mass
  rw [←e];exact B.2
theorem Chief.wins (B:Chief A xs):win xs=true:=by
  apply List.all_eq_true.mpr;intro t _
  apply decide_eq_true
  have bound {q:List Quad}(b:Page A q):vol q≤8^18:=by
    have l:vol q≤total q (fun _=>8^17):=by
      apply total_le;intro y _
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    rw [total_const,b.1] at l
    exact Nat.le_trans l (by decide)
  have q:=B.1.turns t
  have r:=B.2 _ q
  have e:=bound B.1;have f:=bound q
  omega
theorem chiefExists (h:A.ok x M L):∃xs,Chief A xs:=
  minimal (fun ys=>8^18-vol ys) (Page A) (canStart h)
#print axioms chiefExists
#print axioms Chief.wins

end K3.IceCap
