import PacketBall
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldSheet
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

end K3.OldSheet
