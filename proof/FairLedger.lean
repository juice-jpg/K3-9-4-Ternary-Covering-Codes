import FairZone
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
namespace Two
open K3.Thirteen (Loose)
variable {v:Quad}
structure Case (v:Quad) (M U Z:List Nat) : Prop where
  cover:Loose (row v++M) U Z
  zone:Zone 5 v.a v.b ([v.c,v.d]++M++U) Z
theorem Case.front (B:Case v M U Z) : Good 5 (row v):=fun _ m=>B.cover.good _ (List.mem_append.mpr (.inl m))
theorem Case.mid (B:Case v M U Z) : Good 5 M:=fun _ m=>B.cover.good _ (List.mem_append.mpr (.inr m))
theorem Case.major (B:Case v M U Z) : Good 5 ([v.c,v.d]++M++U):=by
  refine One.append ?_ B.cover.mgood
  intro x m
  apply B.cover.good
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
theorem Case.due (B:Case v M U Z) (A:Far 5 v.a v.b) (hk:bounded k 255) (ok:checkDues 5 s t=true) :
    bill 5 k+4*load s 5+surcharge 5 t ≤ credit 5 k s 2 (row v) + earned 5 k s 2 M + earned 5 k s 1 U + earned 5 k t 0 Z := by
  have g:=charge B.cover (weight hk (by decide))
  have Q:=One.append B.cover.good B.cover.mgood
  have l:=B.zone.aggregate A Q B.cover.lgood ok
  have c:=credits (s:=s) (r:=2) (.inl rfl) hk B.front
  change 4*load s 5+surcharge 5 t ≤ total (row v++M++U) (duty s 5)+total Z (duty t 5) at l
  simp only [total_append] at g l
  unfold earned gain at c ⊢
  simp only [total_add] at c ⊢
  omega
#print axioms Case.due
structure Fee where
  w : Nat
  tax : Nat
  endtax : Nat
  m : Nat
  u : Nat
  z : Nat
def appraise (H:List Nat) (m u z:Nat) : Nat→Nat→Nat→List Fee→Bool
 | _,_,_,[]=>false
 | a,b,c,t::ts=>
    let k:=spreadPrice t.w
    let s:=t.tax
    let h:=credit 5 k s 2 H
    let w:=bill 5 k+4*load s 5+surcharge 5 t.endtax
    let y:=board 5 k s 2
    let v:=board 5 k s 1
    let p:=board 5 k t.endtax 0
    ((k &&& panel (5^5) 255)==k) && checkDues 5 s t.endtax && test a y t.m && test b v t.u && test c p t.z &&
      (decide (h+m*t.m+u*t.u+z*t.z<w) ||
       appraise H m u z
        (keep a y w (h+(m-1)*t.m+u*t.u+z*t.z))
        (keep b v w (h+m*t.m+(u-1)*t.u+z*t.z))
        (keep c p w (h+m*t.m+u*t.u+(z-1)*t.z)) ts)
theorem byPrices (B:Case v M U Z) (A:Far 5 v.a v.b) (ha:Allowed 5 a M) (hb:Allowed 5 b U) (hc:Allowed 5 c Z)
    {ts:List Fee} (e:appraise (row v) M.length U.length Z.length a b c ts=true) : False := by
  induction ts generalizing a b c with
  | nil => cases e
  | cons t ts ih=>
    simp only [appraise,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨sig,ok⟩,bm⟩,bu⟩,bz⟩,last⟩:=e
    have hk:=clean (n:=5^5) (p:=255) sig (by decide)
    have val:Valid 5:=.inl rfl
    have r:=B.due A hk ok
    obtain ⟨r1,p1⟩:=bound val hk B.mid ha bm
    obtain ⟨r2,p2⟩:=bound val hk B.cover.mgood hb bu
    obtain ⟨r3,p3⟩:=bound val hk B.cover.lgood hc bz
    rcases last with z|z
    · omega
    apply ih _ _ _ z
    · apply survives val hk B.mid ha
      intro x m;specialize p1 _ m;omega
    · apply survives val hk B.cover.mgood hb
      intro x m;specialize p2 _ m;omega
    · apply survives val hk B.cover.lgood hc
      intro x m;specialize p3 _ m;omega
theorem close (B:Case v M U Z) (A:Far 5 v.a v.b) {ts:List Fee}
    (e:appraise (row v) M.length U.length Z.length (live 5) (live 5) (live 5) ts=true) : False :=
  byPrices B A (beginSet (.inl rfl) B.mid) (beginSet (.inl rfl) B.cover.mgood)
    (beginSet (.inl rfl) B.cover.lgood) e
#print axioms close
end Two
namespace Two
variable {v:Quad} {xs ys:List Quad}
def colors := palette.filter (fun q=>!(q.a==q.b))
def label (v:Quad):=v.c*243+v.d
def verify (f:Nat→List Fee) (v:Quad) :=
  v.a==0 && v.b==121 && appraise (row v) 2 5 2 (live 5) (live 5) (live 5) (f (label v))
def Risk (v:Quad) :=
  ∃ M U Z,M.length=2 ∧ U.length=5 ∧ Z.length=2 ∧ Case v M U Z
theorem Risk.good (h:Risk v) : GoodQ (3^5) v:=by
  obtain ⟨M,U,Z,_,_,_,b⟩:=h
  exact ⟨b.front _ (by simp [row]),b.front _ (by simp [row]),b.front _ (by simp [row]),b.front _ (by simp [row])⟩
theorem Risk.image (h:Risk v) (I:Iso 5 f) : Risk (v.app f):=by
  obtain ⟨a,b,_,_⟩:=h.good
  obtain ⟨M,U,Z,m,u,z,c⟩:=h
  refine ⟨M.map f,U.map f,Z.map f,by rwa [List.length_map],by rwa [List.length_map],by rwa [List.length_map],?_,?_⟩
  · have y:=relocateMap I c.cover;rw [List.map_append] at y;exact y
  · have y:=c.zone.shift a b c.major c.cover.lgood I
    simp only [List.map_append] at y
    exact y
def Distant (n x y:Nat) := ∀i<n, byPlace x i≠byPlace y i
theorem Risk.distant (h:Risk v) : Distant 5 v.a v.b := by
  obtain ⟨M,U,Z,_,_,_,b⟩:=h
  exact b.zone.diff
theorem thin (s:xs⊆palette) (d:Distant xs.length (form xs).a (form xs).b) : xs⊆colors:=by
  induction xs with
  | nil=>exact List.nil_subset _
  | cons p xs ih=>
    have ok:=paletteOK s
    obtain ⟨ha,hb,_,_⟩:=start ok
    obtain ⟨x,y,_,_⟩:=Qsmall (rest ok)
    have z:=d xs.length (by simp)
    simp only [form,place,byPlace,(dig_parts _ x).1,(dig_parts _ y).1,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at z
    apply List.cons_subset.mpr
    refine ⟨List.mem_filter.mpr ⟨s List.mem_cons_self,by simp [z]⟩,ih (fun _ m=>s (List.mem_cons_of_mem _ m)) ?_⟩
    intro i hi
    have j:=d i (by simp;omega)
    simp only [form,place] at j
    rw [←One.lowPlace _ hi,←One.lowPlace (dig xs.length p.b _) hi,(dig_parts _ x).2,(dig_parts _ y).2] at j
    exact j
theorem excluded {f:Nat→List Fee}
    (t:OldSixBill.visit (verify f) 5 colors []=true) (r:Risk v) : False := by
  obtain ⟨xs,len,ok,p⟩:=pack r.good
  obtain ⟨h,g,I,z⟩:=convert ok
  rw [len] at I
  rw [p] at z
  have w:=r.image I
  rw [z] at w
  have l:(xs.map paint).length=5:=by rwa [List.length_map]
  have m:=thin h (by rw [l];exact w.distant)
  obtain ⟨ys,P,e⟩:=OldSixBill.walk t m l
  rw [List.append_nil] at P
  obtain ⟨g,J,j⟩:=permute P (paletteOK h)
  rw [l] at J
  have r:=w.image J
  rw [j] at r
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at e
  have far:Far 5 (form ys).a (form ys).b:=by
    rw [e.1.1,e.1.2]
    have u:∀i:Fin 5,byPlace 0 i.val≠2 ∧ byPlace 121 i.val≠2:=by decide
    exact fun i hi=>u ⟨i,hi⟩
  obtain ⟨M,U,Z,nm,nu,nz,b⟩:=r
  apply close b far (ts:=f (label (form ys)))
  rw [nm,nu,nz];exact e.2
#print axioms excluded
end Two
end K3.Fair
