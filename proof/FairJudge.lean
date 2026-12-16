import FairTax
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
structure Fee where
  w : Nat
  tax : Nat
  m : Nat
  u : Nat
  z : Nat
def appraise (H:List Nat) (m u z:Nat) : Nat→Nat→Nat→List Fee→Bool
 | _,_,_,[]=>false
 | a,b,c,t::ts=>
    let k:=spreadPrice t.w
    let s:=t.tax
    let h:=credit 5 k s 2 H
    let w:=bill 5 k+4*load s 5
    let y:=board 5 k s 2
    let v:=board 5 k s 1
    let p:=board 5 k s 0
    ((k &&& panel (5^5) 255)==k) && test a y t.m && test b v t.u && test c p t.z &&
      (decide (h+m*t.m+u*t.u+z*t.z<w) ||
       appraise H m u z
        (keep a y w (h+(m-1)*t.m+u*t.u+z*t.z))
        (keep b v w (h+m*t.m+(u-1)*t.u+z*t.z))
        (keep c p w (h+m*t.m+u*t.u+(z-1)*t.z)) ts)
theorem byPrices (B:Case H M U Z) (ha:Allowed 5 a M) (hb:Allowed 5 b U) (hc:Allowed 5 c Z)
    {ts:List Fee} (e:appraise H M.length U.length Z.length a b c ts=true) : False := by
  induction ts generalizing a b c with
  | nil => cases e
  | cons t ts ih=>
    simp only [appraise,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨sig,bm⟩,bu⟩,bz⟩,last⟩:=e
    have hk:=clean (n:=5^5) (p:=255) sig (by decide)
    have val:Valid 5:=.inl rfl
    have r:=B.due hk t.tax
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
theorem close (B:Case H M U Z) {ts:List Fee}
    (e:appraise H M.length U.length Z.length (live 5) (live 5) (live 5) ts=true) : False :=
  byPrices B (beginSet (.inl rfl) B.mid) (beginSet (.inl rfl) B.cover.mgood)
    (beginSet (.inl rfl) B.cover.lgood) e
#print axioms close
namespace Four
variable {v:Quad} {xs ys zs : List Quad} {m u z:Nat}
def Risk (v:Quad) (m u z:Nat) :=
  ∃ M U Z,M.length=m ∧ U.length=u ∧ Z.length=z ∧ Case (row v) M U Z
theorem small (b:Risk v m u z) : GoodQ (3^5) v := by
  obtain ⟨M,U,Z,_,_,_,c⟩:=b
  exact ⟨c.major v.a (by simp [row]),c.major v.b (by simp [row]),
    c.major v.c (by simp [row]),c.major v.d (by simp [row])⟩
theorem Risk.image (b:Risk v m u z) (I:Iso 5 f) : Risk (v.app f) m u z := by
  obtain ⟨M,U,Z,a,e,g,c⟩:=b
  refine ⟨M.map f,U.map f,Z.map f,by rwa [List.length_map],by rwa [List.length_map],
      by rwa [List.length_map],?_,?_⟩
  · have r:=relocateMap I c.cover
    rw [List.map_append] at r;exact r
  · have r:=Fair.image c.good c.full I
    simp only [List.map_append] at r
    exact r
theorem Risk.turn (b:Risk v m u z) (j:Nat) : Risk (move j v) m u z := by
  obtain ⟨M,U,Z,a,e,g,c⟩:=b
  have p:=(moveRow j v).append_right M
  exact ⟨M,U,Z,a,e,g,Thirteen.relocate c.cover p,sameOrder c.full ((p.append_right U).append_right Z)⟩
theorem permRows (l:List Nat) (ok:proper xs) (h:Risk (form xs) m u z) :
    proper (xs.map (perm l)) ∧ Risk (form (xs.map (perm l))) m u z := by
  induction l with
  | nil =>
    rw [show perm []=id from rfl,List.map_id];exact ⟨ok,h⟩
  | cons j js ih =>
    rw [show perm (j::js)=move j ∘ perm js from rfl,←List.map_map,moveForm]
    refine ⟨?_,ih.2.turn j⟩
    intro p hp
    obtain ⟨x,d,rfl⟩:=List.mem_map.mp hp
    exact moveSmall j (ih.1 x d)
end Four
#print axioms Four.permRows
namespace Four
def approve (get:Nat→List Fee) (xs:List Quad):Bool :=
  loses xs || appraise (row (form xs)) 2 4 3 (live 5) (live 5) (live 5) (get (signature xs))
def candidates (next : List Quad → List Quad → Bool) : List Quad → List Quad → Bool
 | [],_=>true
 | q::qs,xs=>next (q::qs) (q::xs) && candidates next qs xs

def visit (get: Nat → List Fee) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> approve get xs
 | n+1,ys,xs=> candidates (visit get n) ys xs
theorem visitStep (f:Nat→List Fee) (n:Nat) (q:Quad) (ys xs:List Quad):
    visit f (n+1) (q::ys) xs=(visit f n (q::ys) (q::xs) && visit f (n+1) ys xs) := by
  rw [visit,candidates,visit]

variable {xs ys zs : List Quad} {f:Nat→List Fee} {p q:Quad} {n:Nat}
theorem peel (a:visit f n (q::ys) (q::xs)=true) (b:visit f (n+1) ys xs=true) :
    visit f (n+1) (q::ys) xs=true := by rw [visitStep,a,b];rfl

theorem walk (v:visit f n ys xs=true) (s:zs⊆ys) (l:zs.length=n) :
    ∃ ws:List Quad, (zs++xs).Perm ws ∧ approve f ws=true := by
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

def Live (xs:List Quad) := xs.length=5 ∧ xs⊆palette ∧ Risk (form xs) 2 4 3
theorem adapt (h:proper xs) (l:xs.length=5) (b:Risk (form xs) 2 4 3) : Live (xs.map paint) := by
  obtain ⟨m,f,I,p⟩:=convert h
  rw [l] at I
  exact ⟨by simpa using l,m,by rw [←p];exact b.image I⟩
theorem rearrange (h:Live xs) (p:xs.Perm ys) : Live ys := by
  obtain ⟨l,m,b⟩:=h
  obtain ⟨f,I,q⟩:=permute p (paletteOK m)
  rw [l] at I
  exact ⟨p.length_eq.symm.trans l,fun _ e=>m (p.mem_iff.mpr e),by rw [←q];exact b.image I⟩
theorem descend (live:Live xs) (t:approve f xs=true) : ∃ ys,Live ys ∧ fee ys<fee xs := by
  obtain ⟨l,m,b⟩:=live
  rw [approve,Bool.or_eq_true] at t
  rcases t with t|t
  · obtain ⟨j,d⟩:=orient m l t
    obtain ⟨p,q⟩:=permRows j (paletteOK m) b
    exact ⟨_,adapt p (by rw [List.length_map,l]) q,d⟩
  · obtain ⟨M,U,Z,g,j,k,B⟩:=b
    apply False.elim;apply close B (ts:=f (signature xs))
    rwa [g,j,k]
theorem noLive (v:visit f 5 palette []=true) (h:Live xs) : False := by
  generalize p:fee xs=t
  induction t using Nat.strongRecOn generalizing xs with
  | ind t ih =>
    obtain ⟨w,q,c⟩:=walk v h.2.1 h.1
    rw [List.append_nil] at q
    obtain ⟨y,r,e⟩:=descend (rearrange h q) c
    have eq:fee xs=fee w:=total_perm q _
    exact ih (fee y) (by omega) r rfl
theorem solved (v:visit f 5 palette []=true) (b:Risk q 2 4 3) : False := by
  obtain ⟨xs,l,p,e⟩:=pack (small b)
  exact noLive v (adapt p l (by rwa [e]))


theorem E643 (v:visit f 5 palette []=true)
    (B:Thirteen.Loose H M U) (h:Enough 5 (H++M++U))
    (l:H.length=6) (r:M.length=4) (t:U.length=3) : False := by
  obtain ⟨a,w,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  obtain ⟨b,x,rfl⟩:=OldTwelve.pickHead (xs:=w) (by simp only [List.length_cons] at l;omega)
  obtain ⟨c,y,rfl⟩:=OldTwelve.pickHead (xs:=x) (by simp only [List.length_cons] at l;omega)
  obtain ⟨d,z,rfl⟩:=OldTwelve.pickHead (xs:=y) (by simp only [List.length_cons] at l;omega)
  apply solved (q:=⟨a,b,c,d⟩) v
  exact ⟨z,M,U,by simp only [List.length_cons] at l;omega,r,t,B,h⟩
#print axioms E643
end Four
end K3.Fair
