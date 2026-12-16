import SuffixFees
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Back
set_option maxHeartbeats 60000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
structure PairPrice where
  forward : Nat
  reverse : Nat
  cap : Nat
def support (D H:List Nat) (s:Nat):=s==0 || backed D H s
theorem supportOK (h:support D H s=true):backed D H s=true:=by
  rw [support,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|h
  · rw [backed,List.all_eq_true]
    intro y _
    simp [cost,cell]
  · exact h
def checks (D H:List Nat) (u:Nat) : Nat → List PairPrice→Bool
  | _,[]=>false
  | a,p::ps=>
    let k:=spreadPrice p.forward
    let s:=spreadPrice p.reverse
    let tab:=node k s
    let need:=bill 5 k+bill 5 s*64
    let paid:=locked D H k s
    ((k &&& panel (5^5) 255)==k) && ((s &&& panel (5^5) 31)==s) &&
      support D H s && test a tab p.cap &&
      (decide (paid+u*p.cap<need) ||
      checks D H u (keep a tab need (paid+(u-1)*p.cap)) ps)
theorem stay {n a b c d e:Nat} (h:n≤a+b) (g:b=c+d) (v:d≤e) : min half (n-(a+e)) ≤ c := by omega
theorem prices {ps:List PairPrice} (B:Fit D H U) (A:Allowed 5 a U)
    (v:checks D H U.length a ps=true): False:=by
  induction ps generalizing a with
  | nil=>cases v
  | cons p ps ih=>
    simp only [checks,Bool.and_eq_true,beq_iff_eq,test,decide_eq_true_eq,Bool.or_eq_true] at v
    obtain ⟨⟨⟨⟨x,y⟩,s⟩,t,mask⟩,stop⟩:=v
    have hk:=clean (n:=5^5) (p:=255) x (by decide)
    have hs:=clean (n:=5^5) (p:=31) y (by decide)
    have eq:=payment B (weight hk (by decide)) (weight hs (by decide)) (supportOK s)
    have val:Valid 5:=.inl rfl
    obtain ⟨cap,pay⟩:=representation hk hs
    have upper (ls:List Nat) (w:ls⊆U):total ls (reward (spreadPrice p.forward) (spreadPrice p.reverse) 1)≤ls.length*p.cap:=by
      rw [←total_const];apply total_le;intro z m
      rw [←pay]
      exact OldCut.quota (A z (w m)) cap (val.key (B.low _ (w m))) t mask
    rcases stop with g|g
    · have r:=upper _ (List.Subset.refl U);omega
    apply ih _ g
    intro z m
    apply OldCut.shared (A z m)
    rw [OldCut.atLeast cap (val.key (B.low _ m)) (Nat.min_le_left _ _),pay]
    have w:=upper (U.erase z) (fun _ h=>List.mem_of_mem_erase h)
    rw [List.length_erase_of_mem m] at w
    have e:=total_perm (List.perm_cons_erase m) (reward (spreadPrice p.forward) (spreadPrice p.reverse) 1)
    rw [total_cons] at e;exact stay eq e w
theorem cleared {ps:List PairPrice} (B:Fit D H U)
    (v:checks D H U.length (live 5) ps=true) : False:=
  prices B (beginSet (.inl rfl) B.low) v
#print axioms cleared
namespace Four
variable {v:Quad} {xs ys zs : List Quad} {m u z:Nat}
def Risk (v:Quad) := ∃ U,U.length=10 ∧ Fit [] (row v) U
theorem small (b:Risk v) : GoodQ (3^5) v := by
  obtain ⟨U,_,c⟩:=b
  exact ⟨c.medium v.a (by simp [row]),c.medium v.b (by simp [row]),
    c.medium v.c (by simp [row]),c.medium v.d (by simp [row])⟩
theorem Risk.image (b:Risk v) (I:Iso 5 f) : Risk (v.app f) := by
  obtain ⟨U,a,c⟩:=b
  exact ⟨U.map f,by rwa [List.length_map],c.image I⟩
theorem Risk.turn (b:Risk v) (j:Nat) : Risk (move j v) := by
  obtain ⟨U,a,c⟩:=b
  exact ⟨U,a,c.reorder (moveRow j v)⟩
theorem permRows (l:List Nat) (ok:proper xs) (h:Risk (form xs)) :
    proper (xs.map (perm l)) ∧ Risk (form (xs.map (perm l))) := by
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
def approve (get:Nat→List PairPrice) (xs:List Quad):Bool :=
  loses xs || checks [] (row (form xs)) 10 (live 5) (get (signature xs))
def candidates (next : List Quad → List Quad → Bool) : List Quad → List Quad → Bool
 | [],_=>true
 | q::qs,xs=>next (q::qs) (q::xs) && candidates next qs xs

def visit (get: Nat → List PairPrice) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> approve get xs
 | n+1,ys,xs=> candidates (visit get n) ys xs
theorem visitStep (f:Nat→List PairPrice) (n:Nat) (q:Quad) (ys xs:List Quad):
    visit f (n+1) (q::ys) xs=(visit f n (q::ys) (q::xs) && visit f (n+1) ys xs) := by
  rw [visit,candidates,visit]

variable {xs ys zs : List Quad} {f:Nat→List PairPrice} {p q:Quad} {n:Nat}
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

def Live (xs:List Quad) := xs.length=5 ∧ xs⊆palette ∧ Risk (form xs)
theorem adapt (h:proper xs) (l:xs.length=5) (b:Risk (form xs)) : Live (xs.map paint) := by
  obtain ⟨m,f,I,p⟩:=convert h
  rw [l] at I
  exact ⟨by simpa using l,m,by rw [←p];exact b.image I⟩
theorem rearrange (h:Live xs) (p:xs.Perm ys) : Live ys := by
  obtain ⟨l,m,b⟩:=h
  obtain ⟨f,I,q⟩:=permute p (paletteOK m)
  rw [l] at I
  exact ⟨p.length_eq.symm.trans l,fun _ e=>m (p.mem_iff.mpr e),by rw [←q];exact b.image I⟩
theorem descend (live:Live xs) (t:approve f xs=true) : ∃ ys,Live ys ∧ OldSheet.fee ys<OldSheet.fee xs := by
  obtain ⟨l,m,b⟩:=live
  rw [approve,Bool.or_eq_true] at t
  rcases t with t|t
  · obtain ⟨j,d⟩:=orient m l t
    obtain ⟨p,q⟩:=permRows j (paletteOK m) b
    exact ⟨_,adapt p (by rw [List.length_map,l]) q,d⟩
  · obtain ⟨U,g,B⟩:=b
    apply False.elim;apply cleared B (ps:=f (signature xs))
    rwa [g]
theorem noLive (v:visit f 5 palette []=true) (h:Live xs) : False := by
  generalize p:OldSheet.fee xs=t
  induction t using Nat.strongRecOn generalizing xs with
  | ind t ih =>
    obtain ⟨w,q,c⟩:=walk v h.2.1 h.1
    rw [List.append_nil] at q
    obtain ⟨y,r,e⟩:=descend (rearrange h q) c
    have eq:OldSheet.fee xs=OldSheet.fee w:=total_perm q _
    exact ih (OldSheet.fee y) (by omega) r rfl
theorem solved (v:visit f 5 palette []=true) (b:Risk q) : False := by
  obtain ⟨xs,l,p,e⟩:=pack (small b)
  exact noLive v (adapt p l (by rwa [e]))


theorem four (v:visit f 5 palette []=true) (B:Fit [] H U) (h:H.length=4) (u:U.length=10): False := by
  obtain ⟨a,w,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  obtain ⟨b,x,rfl⟩:=OldTwelve.pickHead (xs:=w) (by simp only [List.length_cons] at h;omega)
  obtain ⟨c,y,rfl⟩:=OldTwelve.pickHead (xs:=x) (by simp only [List.length_cons] at h;omega)
  obtain ⟨d,rfl⟩:=List.length_eq_one_iff.mp (show y.length=1 by simp only [List.length_cons] at h;omega)
  apply solved (q:=⟨a,b,c,d⟩) v
  exact ⟨U,u,B⟩
#print axioms four
end Four
namespace OneHigh
structure Risk (q:Quad) : Prop where
  same : q.a=q.c ∧ q.a=q.d
  alive : ∃ U,U.length=12 ∧ Fit [q.a] [q.b] U
variable {v:Quad}
theorem Risk.good (B:Risk v):GoodQ (3^5) v:=by
  obtain ⟨U,_,r⟩:=B.alive
  have a:=r.upper v.a (by simp)
  exact ⟨a,r.medium _ (by simp),by rwa [←B.same.1],by rwa [←B.same.2]⟩
theorem Risk.image (B:Risk v) (F:Iso 5 f) : Risk (v.app f) := by
  obtain ⟨U,r,w⟩:=B.alive
  exact ⟨⟨congrArg f B.same.1,congrArg f B.same.2⟩,U.map f,by rwa [List.length_map],w.image F⟩
def sample (f:Nat→List PairPrice) (v:Quad) :=
  if v.a=v.c then checks [v.a] [v.b] 12 (live 5) (f v.b) else true
variable {table:Nat→List PairPrice}
theorem exclude (B:Risk v) (t:OldSixBill.visit (sample table) 5 OldSixBill.colors []=true):False:=by
  obtain ⟨xs,len,ok,p⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [p] at j
  have b:=B.image I
  rw [j] at b
  have s:=OldSixBill.thin h b.same.2
  have l:(xs.map paint).length=5:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.same.1] at r
  obtain ⟨U,u,d⟩:=live.alive
  exact cleared d (ps:=table (form ys).b) (by rwa [u])
theorem one (t:OldSixBill.visit (sample table) 5 OldSixBill.colors []=true)
    (B:Fit D H U) (h:D.length=1) (e:H.length=1) (w:U.length=12):False:=by
  obtain ⟨x,rfl⟩:=List.length_eq_one_iff.mp h
  obtain ⟨y,rfl⟩:=List.length_eq_one_iff.mp e
  exact exclude (v:=⟨x,y,x,x⟩) ⟨⟨rfl,rfl⟩,U,w,B⟩ t
#print axioms one
end OneHigh
end K3.Fair.Back
