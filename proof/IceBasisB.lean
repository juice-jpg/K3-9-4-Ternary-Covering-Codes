import IceBasisA
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1500000
namespace K3.Packet
variable {m u : Nat}
def T (s i j:Nat) := if j<3 then (s >>> (18*(3*i+j)))%262144 else 262143
def duty (s:Nat):Nat→Nat→Nat
 | 0,_=>0
 | n+1,x=>duty s n (x%3^n)+T s n (x/3^n)

theorem taxSmall (s n j:Nat):T s n j≤262143 := by
  unfold T
  split
  · have e:=Nat.mod_lt (s >>> (18*(3*n+j))) (show 0<262144 by decide);omega
  · exact Nat.le_refl _

theorem pile (f : Nat → Nat) (ok:∀ j, bounded (f j) u) (lt : m*u<base) :
  bounded (total (List.range m) f) (m*u) ∧ ∀ i,cell (total (List.range m) f) i =
    total (List.range m) (fun j=>cell (f j) i) := by
  induction m with
  | zero =>
    simp only [List.range_zero,total_nil,Nat.zero_mul]
    exact ⟨fun i=>by simp [cell],fun i=>by simp [cell]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at lt ⊢
    obtain ⟨b,e⟩:=ih (by omega)
    simp only [List.range_succ,total_append,total_nil,total_cons,Nat.add_zero]
    obtain ⟨a,g⟩:=block b (ok m) lt
    exact ⟨a,fun i=>by rw [g,e]⟩

end K3.Packet

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.Packet
variable {m i j c n q u x y z b p r o k v s : Nat}

structure Bounded (n x b:Nat) : Prop where
 lim : bounded x b
 stop : ∀ i,3^n≤i → cell x i=0
def layer (n:Nat) (f:Nat→Nat) := total (List.range 3) (fun j=>f j*pp (j*3^n))

theorem sole {f:Nat→Nat} (h:∀j,Bounded n (f j) b) (i j:Nat)
    (ne : j≠i/3^n) : cell (f j*pp (j*3^n)) i=0 := by
  by_cases lt:i<j*3^n
  · exact belowShift _ lt
  have ja:j≤i/3^n:= (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr (by omega)
  have e: (j+1)*3^n≤i:=(Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mp (by omega)
  rw [Nat.succ_mul] at e
  rw [show i=i-j*3^n+j*3^n by omega]
  rw [dshift,(h j).stop _ (by omega)]

theorem compose {f:Nat→Nat} (h:∀ j,Bounded n (f j) b) (lim:3*b<base) :
    Bounded (n+1) (layer n f) b ∧
    ∀j<3,∀ i<3^n,cell (layer n f) (i+j*3^n)=cell (f j) i := by
  have e:=(pile (m:=3) (fun j=> f j*pp (j*3^n)) (fun j=>shiftBound (h j).lim _) lim).2
  have u (i:Nat) :
      cell (layer n f) i ≤cell (f (i/3^n)*pp ((i/3^n)*3^n)) i:=by
    rw [layer,e]
    exact spike _ List.nodup_range _ _ (fun j _ ne=>sole h i j ne)
  constructor
  · constructor
    · exact fun i=>Nat.le_trans (u i) (shiftBound (h _).lim _ _)
    intro i hi
    rw [layer,e]
    have y:3≤i/3^n := (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr (by rwa [Nat.pow_succ'] at hi)
    have z:=total_eq (List.range 3) (fun j=>cell (f j*pp (j*3^n)) i) (fun _=>0)
      (fun j m=>sole h i j (by have w:=List.mem_range.mp m;omega))
    rw [z,total_const,Nat.mul_zero]
  · intro j hj i hi
    have z:=(u (i+j*3^n))
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hi,Nat.zero_add,dshift] at z
    apply Nat.le_antisymm z
    rw [layer,e]
    have v:=term_le_total (List.mem_range.mpr hj)
      (fun l=>cell (f l*pp (l*3^n)) (i+j*3^n))
    rw [dshift] at v;exact v

def invoice (s:Nat) : Nat→Nat
 | 0=>0
 | n+1=> layer n (fun j=>invoice s n+panel (3^n) (T s n j))
theorem taxPanel (s n j:Nat) : Bounded n (panel (3^n) (T s n j)) 262143 := by
  have h:=taxSmall s n j
  have e:T s n j<base:=by unfold base;omega
  constructor
  · intro i;rw [dpanel _ _ _ e];split <;> omega
  intro i g;rw [dpanel _ _ _ e,if_neg (by omega)]
theorem mult (n s:Nat) (hn:n≤8) :
    Bounded n (invoice s n) (n*262143) ∧
    ∀ x<3^n,cell (invoice s n) x=duty s n x := by
  induction n with
  | zero =>
    simp only [invoice,duty ,Nat.zero_mul]
    exact ⟨⟨fun i=>by simp [cell],fun i _=>by simp [cell]⟩,fun x _=>by simp [cell]⟩
  | succ n ih =>
    obtain ⟨b,g⟩:=ih (by omega)
    have l : n*262143+262143<base:=by unfold base;omega
    have h(j:Nat):Bounded n (invoice s n+panel (3^n) (T s n j)) (n*262143+262143) := by
      obtain ⟨v,r⟩:=Packet.block b.lim (taxPanel s n j).lim l
      exact ⟨v,fun i u=>by rw [r,b.stop _ u,(taxPanel s n j).stop _ u]⟩
    obtain ⟨p,c⟩:=compose h (by unfold base;omega)
    rw [invoice,Nat.succ_mul]
    refine ⟨p,?_⟩
    intro x hx
    have sm:x/3^n<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    have rem:x%3^n<3^n:=Nat.mod_lt _ (Nat.pow_pos (by decide))
    have fix:x=x%3^n+x/3^n*3^n:=by rw [Nat.mul_comm (x/3^n),Nat.mod_add_div]
    conv=> lhs;arg 2;rw [fix]
    rw [duty,c _ (by omega) _ rem,(Packet.block b.lim (taxPanel s n (x/3^n)).lim l).2,
        g _ rem,dpanel _ _ _ (Nat.lt_of_le_of_lt (taxSmall _ _ _) (by decide)),if_pos rem]



def board (n p s r:Nat) := wave n p n r + invoice s n
theorem boardCell (hp:bounded p 511) (hn:n≤8) (s r:Nat) :
    bounded (board n p s r) half ∧ ∀ x<3^n, cell (board n p s r) x=cell (wave n p n r) x+duty s n x := by
  have g:=room8 hn
  obtain ⟨b,e⟩:=mult n s hn
  obtain ⟨m,h⟩:=Packet.block (waveBound hp hn n r) b.lim (by unfold base;omega)
  refine ⟨weight m (by unfold half;omega),?_⟩
  intro x hx
  rw [board,h,e _ hx]
theorem carry {xs:List Nat} (hp:bounded p 511) (hn:n≤8) (g:Good n xs)
   (chk:fit (3^n) (board n p s r) b=true) (size:b<half) :
   total xs (fun x=>cell (wave n p n r) x) + total xs (duty s n) ≤ xs.length*b := by
  obtain ⟨m,h⟩:=boardCell hp hn s r
  rw [←total_add,←total_const]
  apply total_le
  intro x hx
  rw [←h _ (g _ hx)];exact accepted chk m size _

#print axioms carry
end K3.Tide


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Sheet
set_option maxHeartbeats 16000000
structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def row (q : Quad) := [q.a,q.b,q.c,q.d]
def GoodQ (m : Nat) (q : Quad) := q.a<m ∧ q.b<m ∧ q.c<m ∧ q.d<m
def Quad.app (q : Quad) (f : Nat→Nat) : Quad := ⟨f q.a,f q.b,f q.c,f q.d⟩
def dig (n a x : Nat) := a*3^n+x
def place (n : Nat) (p q : Quad) : Quad :=
  ⟨dig n p.a q.a, dig n p.b q.b, dig n p.c q.c, dig n p.d q.d⟩
def form : List Quad → Quad
 | [] => ⟨0,0,0,0⟩
 | p::xs => place xs.length p (form xs)
def proper (xs : List Quad) := ∀ p∈xs, GoodQ 3 p
variable {n x y a b c d : Nat} {p q u : Quad} {f g : Nat→Nat} {xs ys : List Quad}

structure Iso (m : Nat) (f : Nat→Nat) : Prop where
  valid : ∀ x, x<3^m → f x<3^m
  onto : ∀ z, z<3^m → ∃ x, x<3^m ∧ f x=z
  dists : ∀ x y, x<3^m → y<3^m → dist m (f x) (f y)=dist m x y
structure UnitIso (g : Nat→Nat) : Prop where
  valid : ∀ x, x<3 → g x<3
  onto : ∀ z, z<3 → ∃ x, x<3 ∧ g x=z
  inj : ∀ x y, x<3 → y<3 → (g x=g y ↔ x=y)

theorem idUnit : UnitIso id :=
 ⟨fun _ e=>e,fun z e=>⟨z,e,rfl⟩,fun _ _ _ _=>Iff.rfl⟩
theorem idIso (n:Nat) : Iso n id :=
 ⟨fun _ e=>e,fun z e=>⟨z,e,rfl⟩,fun _ _ _ _=>rfl⟩

theorem dbnd (ha:a<3) (hx:x<3^n) : dig n a x<3^(n+1) := by
  have e:=Nat.mul_le_mul_right (3^n) (show a≤2 by omega)
  rw [dig,Nat.pow_succ];omega
theorem dig_parts (a : Nat) (hx:x<3^n) :
    dig n a x/3^n=a ∧ dig n a x%3^n=x := by
  rw [dig,Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hx,
      Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
  exact ⟨rfl,rfl⟩
theorem split1 (h:x<3^(n+1)) : ∃ i y, i<3 ∧ y<3^n ∧ x=dig n i y := by
  refine ⟨x/3^n,x%3^n,Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at h),Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  rw [dig,Nat.mul_comm,Nat.div_add_mod]
theorem dstep (a b:Nat) (hx:x<3^n) (hy:y<3^n) :
    dist (n+1) (dig n a x) (dig n b y) = dist n x y + if a=b then 0 else 1 := by
  rw [dist,(dig_parts a hx).1,(dig_parts b hy).1,(dig_parts a hx).2,(dig_parts b hy).2]

def lift (n:Nat) (g f:Nat→Nat) (x:Nat) := dig n (g (x/3^n)) (f (x%3^n))
theorem lift_dig (g f:Nat→Nat) (a:Nat) (hx:x<3^n) :
    lift n g f (dig n a x)=dig n (g a) (f x) := by
  rw [lift,(dig_parts a hx).1,(dig_parts a hx).2]
theorem Iso.lifted (G:UnitIso g) (F:Iso n f) : Iso (n+1) (lift n g f) where
  valid := by
    intro x hx
    obtain ⟨i,z,h,hz,rfl⟩:=split1 hx
    rw [lift_dig _ _ _ hz];exact dbnd (G.valid _ h) (F.valid _ hz)
  onto := by
    intro x hx
    obtain ⟨i,z,h,hz,rfl⟩:=split1 hx
    obtain ⟨j,hj,rfl⟩:=G.onto _ h
    obtain ⟨u,hu,rfl⟩:=F.onto _ hz
    exact ⟨dig n j u,dbnd hj hu,lift_dig _ _ _ hu⟩
  dists := by
    intro x y hx hy
    obtain ⟨i,z,h,hz,rfl⟩:=split1 hx
    obtain ⟨j,w,k,hw,rfl⟩:=split1 hy
    rw [lift_dig _ _ _ hz,lift_dig _ _ _ hw,dstep _ _ hz hw,
      dstep _ _ (F.valid _ hz) (F.valid _ hw),F.dists _ _ hz hw]
    simp only [G.inj _ _ h k]
theorem Iso.seq (F:Iso n f) (G:Iso n g) : Iso n (g ∘ f) where
  valid := fun _ h=>G.valid _ (F.valid _ h)
  onto := by
    intro y hy;obtain ⟨x,hx,rfl⟩:=G.onto _ hy
    obtain ⟨z,hz,rfl⟩:=F.onto _ hx
    exact ⟨z,hz,rfl⟩
  dists := by
    intro x y hx hy;rw [Function.comp_apply,Function.comp_apply,
      G.dists _ _ (F.valid _ hx) (F.valid _ hy),F.dists _ _ hx hy]

def switch (n x : Nat) :=
  dig (n+1) (x%3^(n+1)/3^n) (dig n (x/3^(n+1)) (x%3^(n+1)%3^n))
theorem sapply (a:Nat) (hb:b<3) (hx:x<3^n) :
    switch n (dig (n+1) a (dig n b x)) = dig (n+1) b (dig n a x) := by
  rw [switch,(dig_parts a (dbnd hb hx)).1,(dig_parts a (dbnd hb hx)).2,(dig_parts b hx).1,(dig_parts b hx).2]
theorem switching (n:Nat) : Iso (n+2) (switch n) where
 valid := by
  intro x hx
  obtain ⟨a,w,ha,hw,rfl⟩:=split1 hx
  obtain ⟨b,y,hb,hy,rfl⟩:=split1 hw
  rw [sapply _ hb hy];exact dbnd hb (dbnd ha hy)
 onto := by
  intro x hx
  obtain ⟨a,w,ha,hw,rfl⟩:=split1 hx
  obtain ⟨b,y,hb,hy,rfl⟩:=split1 hw
  exact ⟨_,dbnd hb (dbnd ha hy),sapply _ ha hy⟩
 dists := by
  intro x y hx hy
  obtain ⟨a,w,ha,hw,rfl⟩:=split1 hx
  obtain ⟨b,xt,hb,hxt,rfl⟩:=split1 hw
  obtain ⟨c,w2,hc,hw2,rfl⟩:=split1 hy
  obtain ⟨d,yt,hd,hyt,rfl⟩:=split1 hw2
  rw [sapply _ hb hxt,sapply _ hd hyt,dstep _ _ (dbnd ha hxt) (dbnd hc hyt),
    dstep _ _ (dbnd hb hxt) (dbnd hd hyt),dstep _ _ hxt hyt,dstep _ _ hxt hyt];omega


theorem pack (hp:GoodQ (3^n) q) :
    ∃ xs : List Quad,xs.length=n ∧ proper xs ∧ form xs=q := by
  induction n generalizing q with
  | zero =>
    obtain ⟨a,b,c,d⟩:=q;simp only [GoodQ,Nat.pow_zero] at hp
    refine ⟨[],rfl,(fun _ m=>by cases m),?_⟩
    rw [show a=0 by omega,show b=0 by omega,show c=0 by omega,show d=0 by omega];rfl
  | succ n ih =>
    obtain ⟨a,b,c,d⟩:=q;obtain ⟨ha,hb,hc,hd⟩:=hp
    obtain ⟨ia,ra,ua,ea,pa⟩:=split1 ha
    obtain ⟨ib,rb,ub,eb,pb⟩:=split1 hb
    obtain ⟨ic,rc,uc,ec,pc⟩:=split1 hc
    obtain ⟨id,rd,ud,ed,pd⟩:=split1 hd
    obtain ⟨ys,len,ok,p⟩:=ih (q:=⟨ra,rb,rc,rd⟩) ⟨ea,eb,ec,ed⟩
    refine ⟨⟨ia,ib,ic,id⟩::ys,by rw [List.length_cons,len],?_,?_⟩
    · intro z mz
      rcases List.mem_cons.mp mz with rfl|m
      · exact ⟨ua,ub,uc,ud⟩
      · exact ok z m
    · dsimp only at pa pb pc pd
      rw [form,p,len,pa,pb,pc,pd];rfl
theorem rest (h:proper (p::xs)) : proper xs := fun _ m=>h _ (List.mem_cons_of_mem _ m)
theorem start (h:proper (p::xs)) : GoodQ 3 p := h _ List.mem_cons_self
theorem Qsmall (h:proper xs) : GoodQ (3^xs.length) (form xs) := by
  induction xs with
  | nil => exact ⟨by decide,by decide,by decide,by decide⟩
  | cons z zs ih =>
    obtain ⟨a,b,c,d⟩:=start h;obtain ⟨i,j,k,l⟩:=ih (rest h)
    exact ⟨dbnd a i,dbnd b j,dbnd c k,dbnd d l⟩
theorem liftQ (g f:Nat→Nat) (p:Quad) (h:GoodQ (3^n) q) :
    (place n p q).app (lift n g f)=place n (p.app g) (q.app f) := by
  obtain ⟨a,b,c,d⟩:=h
  simp only [Quad.app,place,lift_dig _ _ _ a,lift_dig _ _ _ b,lift_dig _ _ _ c,lift_dig _ _ _ d]
theorem switchQ (p:Quad) (g:GoodQ 3 u) (h:GoodQ (3^n) q):
    (place (n+1) p (place n u q)).app (switch n)=place (n+1) u (place n p q) := by
  obtain ⟨a,b,c,d⟩:=h;obtain ⟨e,f,g,i⟩:=g
  simp only [Quad.app,place,sapply _ e a,sapply _ f b,sapply _ g c,sapply _ i d]

theorem permute (p:xs.Perm ys) (h:proper xs) :
    ∃ f, Iso xs.length f ∧ (form xs).app f=form ys := by
  induction p with
  | nil => exact ⟨id,idIso _,rfl⟩
  | cons z p ih =>
    obtain ⟨f,i,e⟩:=ih (rest h)
    refine ⟨_,Iso.lifted idUnit i,?_⟩
    rw [form,form,liftQ _ _ _ (Qsmall (rest h)),e,p.length_eq];rfl
  | swap u v l =>
    exact ⟨_,switching _,switchQ v (start (rest h)) (Qsmall (rest (rest h)))⟩
  | trans p q ih jh =>
    obtain ⟨f,i,e⟩:=ih h
    obtain ⟨g,j,t⟩:=jh (fun _ m=>h _ (p.mem_iff.mpr m))
    rw [←p.length_eq] at j
    refine ⟨_,i.seq j,?_⟩
    rw [←t,←e];rfl

def palette : List Quad := [⟨0,0,0,0⟩, ⟨0,0,0,1⟩, ⟨0,0,1,0⟩, ⟨0,0,1,1⟩, ⟨0,0,1,2⟩, ⟨0,1,0,0⟩, ⟨0,1,0,1⟩, ⟨0,1,0,2⟩, ⟨0,1,1,0⟩, ⟨0,1,1,1⟩, ⟨0,1,1,2⟩, ⟨0,1,2,0⟩, ⟨0,1,2,1⟩, ⟨0,1,2,2⟩]
def pivot (q:Quad) := if q.b≠q.a then q.b else if q.c≠q.a then q.c else
  if q.d≠q.a then q.d else (q.a+1)%3
def ink (p : Quad) (z:Nat) := if z=p.a then 0 else if z=pivot p then 1 else 2
def paint (p:Quad) := p.app (ink p)
def choices (p:Quad) :=
 paint p ∈ palette ∧ (∀ a:Fin 3,ink p a.val <3) ∧
   (∀ a:Fin 3,ink p 0=a.val ∨ ink p 1=a.val ∨ ink p 2=a.val) ∧
   (∀ a b:Fin 3,ink p a.val=ink p b.val ↔ a.val=b.val)
instance (p:Quad) : Decidable (choices p) := by unfold choices;infer_instance
theorem options (h:GoodQ 3 p) : paint p∈palette ∧ UnitIso (ink p) := by
  have ok:∀ a b c d:Fin 3,choices ⟨a.val,b.val,c.val,d.val⟩ := by decide +kernel
  obtain ⟨i,j,l,r⟩:=h
  obtain ⟨m,e,f,k⟩:=ok ⟨p.a,i⟩ ⟨p.b,j⟩ ⟨p.c,l⟩ ⟨p.d,r⟩
  refine ⟨m,fun a ha=>e ⟨a,ha⟩,?_,fun a b ha hb=>k ⟨a,ha⟩ ⟨b,hb⟩⟩
  intro a ha;rcases f ⟨a,ha⟩ with t|t|t
  · exact ⟨0,by decide,t⟩
  · exact ⟨1,by decide,t⟩
  · exact ⟨2,by decide,t⟩

theorem convert (h:proper xs) :
    xs.map paint ⊆ palette ∧ ∃ f, Iso xs.length f ∧ (form xs).app f=form (xs.map paint) := by
  induction xs with
  | nil => exact ⟨List.nil_subset _,id,idIso _,rfl⟩
  | cons p xs ih =>
    obtain ⟨e,f,F,r⟩:=ih (rest h)
    obtain ⟨m,g⟩:=options (start h)
    rw [List.map_cons]
    refine ⟨List.cons_subset.mpr ⟨m,e⟩,_,Iso.lifted g F,?_⟩
    rw [form,form,liftQ _ _ _ (Qsmall (rest h)),r,List.length_map];rfl
theorem paletteOK (h:xs⊆palette) : proper xs := by
  have all:palette.all (fun p=>decide (p.a<3 ∧ p.b<3 ∧ p.c<3 ∧ p.d<3))=true := by decide +kernel
  intro p m
  unfold GoodQ; exact of_decide_eq_true (List.all_eq_true.mp all p (h m))

end K3.Sheet

namespace K3.Sheet
def candidates (next : List Quad → List Quad → Bool) : List Quad → List Quad → Bool
 | [],_=>true
 | q::qs,xs=>next (q::qs) (q::xs) && candidates next qs xs

end K3.Sheet
namespace K3.SixBill
open K3.Sheet K3.Packet
def visit (f:Quad→Bool) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> f (form xs)
 | n+1,ys,xs=> candidates (visit f n) ys xs
theorem visitStep (f:Quad→Bool) (n:Nat) (q:Quad) (ys xs:List Quad):
    visit f (n+1) (q::ys) xs=(visit f n (q::ys) (q::xs) && visit f (n+1) ys xs) := by
  rw [visit,candidates,visit]
variable {xs ys zs : List Quad} {f:Quad→Bool} {p q:Quad} {n:Nat}
theorem walk (v:visit f n ys xs=true) (s:zs⊆ys) (l:zs.length=n) :
    ∃ ws:List Quad, (zs++xs).Perm ws ∧ f (form ws)=true := by
  induction n generalizing xs ys zs with
  | zero =>
    have z:zs=[]:=List.length_eq_zero_iff.mp l
    subst zs;rw [visit] at v;exact ⟨xs,List.Perm.refl _,v⟩
  | succ n ih =>
    induction ys with
    | nil =>
      have z:zs=[]:=List.eq_nil_of_subset_nil s
      rw [z] at l;cases l
    | cons a ys jh =>
      rw [visitStep,Bool.and_eq_true] at v
      by_cases m:a∈zs
      · have del:=List.perm_cons_erase m
        have e:zs.erase a⊆a::ys:=fun _ h=>s (List.mem_of_mem_erase h)
        obtain ⟨w,p,h⟩:=ih v.1 e (by rw [List.length_erase_of_mem m,l];rfl)
        refine ⟨w,?_,h⟩
        exact (del.append_right xs).trans (List.perm_middle.symm.trans p)
      · apply jh v.2
        intro x hx
        exact (List.mem_cons.mp (s hx)).resolve_left (fun e=>m (e ▸ hx))


end K3.SixBill
namespace K3.Cut
open K3.Sheet K3.Packet
variable {n v k t i x y r s u m : Nat}
def flag (v i:Nat) := v.testBit (24*i + 23) = true
theorem limb (v i : Nat) : flag v i ↔ half≤cell v i := by
  have t:(cell v i).testBit 23=v.testBit (24*i+23):=by
    change ((v >>> (24*i)) % 2^24).testBit 23=_
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    rfl
  have e:cell v i<16777216:=Nat.mod_lt _ (by decide)
  unfold flag half
  rw [←t,show 23=0+23 from rfl,Nat.testBit_add,Nat.testBit_zero,decide_eq_true_eq]
  rw [show 2^23=8388608 from rfl]
  omega

def signed (v t:Nat) := v + panel (5^6) (half-t)
theorem atLeast (hv:bounded v (half-1)) (hi:i<5^6) (ht:t≤half) :
    flag (signed v t) i ↔ t≤cell v i := by
  have l:half-t<base:=by unfold half base;omega
  have p:bounded (panel (5^6) (half-t)) half:=by
    intro j;rw [dpanel _ _ _ l];split <;> omega
  rw [limb,signed,(Packet.block hv p (by decide)).2,dpanel _ _ _ l,if_pos hi];omega
theorem shared (h:flag v i) (f:flag x i) : flag (v &&& x) i := by
  unfold flag at *;rw [Nat.testBit_and,h,f];rfl
theorem quota (h:flag v i) (hv:bounded s (half-1)) (hi:i<5^6)
    (ht:t<half) (test:v &&& signed s (t+1)=0) : cell s i≤t := by
  by_cases e:cell s i≤t
  · exact e
  have z:=shared h ((atLeast hv hi ht).mpr (by omega))
  rw [test,limb] at z
  simp [half,cell] at z
end K3.Cut
