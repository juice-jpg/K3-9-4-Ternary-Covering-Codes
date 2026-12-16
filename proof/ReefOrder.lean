import ReefBill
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
namespace Order
def tariff (p:Quad) :=
  let t:=no p
  if t=0 then 637968 else
  if t=1 then 477721 else
  if t=2 then 383352 else
  if t=3 then 202340 else
  if t=4 then 230872 else
  if t=5 then 30730 else
  if t=6 then 56430 else
  if t=7 then 12396 else
  if t=8 then 131450 else
  if t=9 then 609952 else
  if t=10 then 487061 else
  if t=11 then 684566 else
  if t=12 then 377720 else
  454977
def label (p:Quad) : Nat :=
  let t:=no p
  if t=0 then 0x09bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc1009bc10 else
  if t=1 then 0x094ea0094ea0094ea0094ea0094ea0094ea000780a00780a05d978074a1905d978074a1900780a00780a05d978074a1905d978074a1900780a00780a05d978074a1905d978074a19 else
  if t=2 then 0x00780a00780a05d978074a1905d978074a19094ea0094ea0094ea0094ea0094ea0094ea005d978074a1900780a00780a074a1905d97805d978074a1900780a00780a074a1905d978 else
  if t=3 then 0x03166403166400dc6e02017a00dc6e02017a03166403166400dc6e02017a00dc6e02017a02017a00dc6e02017a00dc6e03166403166402017a00dc6e02017a00dc6e031664031664 else
  if t=4 then 0x06f14106f14105c378076e9505c378076e9506f14106f14105c378076e9505c378076e950a721600306c0a721600306c0385d80385d80a721600306c0a721600306c0385d80385d8 else
  if t=5 then 0x05d978074a1900780a00780a074a1905d97805d978074a1900780a00780a074a1905d978094ea0094ea0094ea0094ea0094ea0094ea0074a1905d978074a1905d97800780a00780a else
  if t=6 then 0x00dc6e02017a03166403166402017a00dc6e02017a00dc6e02017a00dc6e03166403166403166403166400dc6e02017a00dc6e02017a00dc6e02017a03166403166402017a00dc6e else
  if t=7 then 0x05c378076e9506f14106f141076e9505c3780a721600306c0a721600306c0385d80385d806f14106f14105c378076e9505c378076e9500306c0a72160385d80385d80a721600306c else
  if t=8 then 0x02017a00dc6e02017a00dc6e03166403166400dc6e02017a03166403166402017a00dc6e00dc6e02017a03166403166402017a00dc6e03166403166400dc6e02017a00dc6e02017a else
  if t=9 then 0x074a1905d978074a1905d97800780a00780a074a1905d978074a1905d97800780a00780a074a1905d978074a1905d97800780a00780a094ea0094ea0094ea0094ea0094ea0094ea0 else
  if t=10 then 0x076e9505c378076e9505c37806f14106f14100306c0a72160385d80385d80a721600306c00306c0a72160385d80385d80a721600306c06f14106f14105c378076e9505c378076e95 else
  if t=11 then 0x0a721600306c0a721600306c0385d80385d805c378076e9506f14106f141076e9505c37805c378076e9506f14106f141076e9505c3780385d80385d800306c0a721600306c0a7216 else
  if t=12 then 0x00306c0a72160385d80385d80a721600306c076e9505c378076e9505c37806f14106f1410385d80385d800306c0a721600306c0a721605c378076e9506f14106f141076e9505c378 else
  0x0385d80385d800306c0a721600306c0a72160385d80385d800306c0a721600306c0a7216076e9505c378076e9505c37806f14106f141076e9505c378076e9505c37806f14106f141
def vote (xs:List Quad) := total xs label
def fee (xs:List Quad) := total xs tariff
def loses (xs:List Quad) :=
 let v:=vote xs
 decide (cell v (ballot v)<cell v 0)

theorem labels {p:Quad} (m:p∈palette) :
   (label p &&& panel 24 (2^21-1))=label p := by
  have x:palette.all (fun t => (label t &&& panel 24 (2^21-1))==label t)=true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp x p m)
theorem labelBound {p:Quad} (m:p∈palette) : bounded (label p) 2097151 := by
  exact clean (labels m) (by decide)
theorem rates {p:Quad} (m:p∈palette) :
    cell (label p) 0=tariff p ∧
    ∀ j:Fin 24,cell (label p) j.val=tariff (paint (perm (path j.val) p)) := by
  have data : palette.all (fun p=> decide (cell (label p) 0=tariff p ∧
      ∀ j:Fin 24,cell (label p) j.val=tariff (paint (perm (path j.val) p))))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp data _ m)
theorem rollVote {xs:List Quad} (ok:xs⊆palette) (len:xs.length≤7) :
    bounded (vote xs) (xs.length*2097151) ∧
      ∀ i,cell (vote xs) i=total xs (fun t=>cell (label t) i) := by
  induction xs with
  | nil =>
    rw [vote,total_nil];exact ⟨fun i=>by simp [cell],fun _=>by simp [cell]⟩
  | cons a l ih =>
    rw [List.length_cons] at len
    obtain ⟨p,b⟩:=List.cons_subset.mp ok
    obtain ⟨g,e⟩:=ih b (by omega)
    obtain ⟨q,r⟩:=OldPacket.block (labelBound p) g (by unfold base;omega)
    rw [show vote (a::l)=label a+vote l from total_cons _ _ _]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
    exact ⟨q,fun i=>by rw [r,e,total_cons]⟩
theorem orient {xs:List Quad} (h:xs⊆palette) (l:xs.length=7) (cut:loses xs=true) :
    ∃ j,fee ((xs.map (perm j)).map paint)<fee xs := by
  let b:=ballot (vote xs)
  have c:b<24:=Nat.mod_lt _ (by decide)
  have v:cell (vote xs) b<cell (vote xs) 0 := of_decide_eq_true cut
  have e:=(rollVote h (by omega)).2
  rw [e,e] at v
  refine ⟨path b,?_⟩
  have a:total xs (fun t=>cell (label t) 0)=fee xs:=total_eq _ _ _ (fun _ m=>(rates (h m)).1)
  have t:total xs (fun t=>cell (label t) b)=fee ((xs.map (perm (path b))).map paint) := by
    rw [fee,show total ((xs.map (perm (path b))).map paint) tariff=
        total xs (fun t=>tariff (paint (perm (path b) t))) by simp [total,Function.comp_def]]
    exact total_eq _ _ _ (fun _ m=>(rates (h m)).2 ⟨b,c⟩)
  rwa [a,t] at v

end Order

variable {P₀:Quad→Prop}
theorem Risk.good (r:Risk v) : GoodQ (3^7) v:=by
  obtain ⟨M,L,g⟩:=r
  exact ⟨g.mid _ (by simp [row]),g.mid _ (by simp [row]),g.mid _ (by simp [row]),g.mid _ (by simp [row])⟩
theorem Risk.map (r:Risk v) (I:Iso 7 f) : Risk (v.app f):=by
  obtain ⟨M,L,g⟩:=r
  exact ⟨M.map f,L.map f,by simpa only [row,Quad.app,List.map_append,List.map_cons,List.map_nil] using g.image I⟩
theorem Risk.shift (r:Risk v)(j:Nat):Risk (move j v):=by
  obtain ⟨M,L,g⟩:=r
  exact ⟨M,L,g.rearrange ((moveRow j v).append_right M)⟩
structure Stable (A:Quad→Prop) : Prop where
 image:∀ {v:Quad} {f:Nat→Nat},Risk v→A v→Iso 7 f→A (v.app f)
 shift:∀ {v:Quad},Risk v→A v→∀j:Nat,A (move j v)
def Together (A:Quad→Prop) (q:Quad):=Risk q ∧ A q
theorem Together.image (h:Together P₀ v) (s:Stable P₀) (I:Iso 7 f) :
    Together P₀ (v.app f) := ⟨h.1.map I,s.image h.1 h.2 I⟩
theorem Together.turn (h:Together P₀ v) (s:Stable P₀) (j:Nat) :
    Together P₀ (move j v) := ⟨h.1.shift j,s.shift h.1 h.2 j⟩
namespace Order
def approve (f:Catalogue)(xs:List Quad) := loses xs || shows (form xs) f
def candidates (next : List Quad → List Quad → Bool) : List Quad → List Quad → Bool
 | [],_=>true
 | q::qs,xs=>next (q::qs) (q::xs) && candidates next qs xs

def visit (get: Catalogue) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> approve get xs
 | n+1,ys,xs=> candidates (visit get n) ys xs
theorem visitStep (ledger:Catalogue) (n:Nat) (q:Quad) (ys xs:List Quad):
    visit ledger (n+1) (q::ys) xs=(visit ledger n (q::ys) (q::xs) && visit ledger (n+1) ys xs) := by
  rw [visit,candidates,visit]

variable {xs ys zs : List Quad} {ledger:Catalogue} {p q:Quad} {n:Nat}
theorem peel (a:visit ledger n (q::ys) (q::xs)=true) (b:visit ledger (n+1) ys xs=true) :
    visit ledger (n+1) (q::ys) xs=true := by rw [visitStep,a,b];rfl

theorem walk (v:visit ledger n ys xs=true) (s:zs⊆ys) (l:zs.length=n) :
    ∃ ws:List Quad, (zs++xs).Perm ws ∧ approve ledger ws=true := by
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


theorem permRows (l:List Nat) (ok:proper xs) (s:Stable P₀)(h:Together P₀ (form xs)) :
    proper (xs.map (perm l)) ∧ Together P₀ (form (xs.map (perm l))) := by
  induction l with
  | nil =>
    rw [show perm []=id from rfl,List.map_id];exact ⟨ok,h⟩
  | cons j js ih =>
    rw [show perm (j::js)=move j ∘ perm js from rfl,←List.map_map,moveForm]
    refine ⟨?_,ih.2.turn s j⟩
    intro p hp
    obtain ⟨z,m,rfl⟩:=List.mem_map.mp hp
    exact moveSmall j (ih.1 z m)
def Round (A:Quad→Prop)(xs:List Quad) := xs.length=7 ∧ xs⊆palette ∧ Together A (form xs)
theorem adapt (s:Stable P₀)(h:proper xs) (l:xs.length=7) (b:Together P₀ (form xs)) :
    Round P₀ (xs.map paint) := by
  obtain ⟨m,f,I,p⟩:=convert h
  rw [l] at I
  exact ⟨by simpa using l,m,by rw [←p];exact b.image s I⟩
theorem rearrange (s:Stable P₀)(h:Round P₀ xs) (p:xs.Perm ys) : Round P₀ ys := by
  obtain ⟨l,m,b⟩:=h
  obtain ⟨f,I,q⟩:=permute p (paletteOK m)
  rw [l] at I
  exact ⟨p.length_eq.symm.trans l,fun _ e=>m (p.mem_iff.mpr e),by rw [←q];exact b.image s I⟩
theorem find (s:Stable P₀) (v:visit ledger 7 palette []=true) (h:Round P₀ xs) :
    ∃u:Quad,Together P₀ u ∧ shows u ledger=true := by
  generalize p:fee xs=t
  induction t using Nat.strongRecOn generalizing xs with
  | ind t ih =>
    obtain ⟨w,q,c⟩:=walk v h.2.1 h.1
    rw [List.append_nil] at q
    obtain ⟨l,m,b⟩:=rearrange s h q
    rw [approve,Bool.or_eq_true] at c
    rcases c with c|c
    · obtain ⟨j,d⟩:=orient m l c
      obtain ⟨a,r⟩:=permRows j (paletteOK m) s b
      have g:=adapt s a (by rw [List.length_map,l]) r
      have eq:fee xs=fee w:=total_perm q _
      exact ih _ (by rw [←p,eq];exact d) g rfl
    exact ⟨_,b,c⟩
theorem reduce (s:Stable P₀)(passed:visit ledger 7 palette []=true) (g:Risk v) (p:P₀ v) :
    ∃u:Quad,Risk u ∧ P₀ u ∧ shows u ledger=true:=by
  obtain ⟨xs,l,a,t⟩:=pack (n:=7) g.good
  obtain ⟨u,⟨r,w⟩,k⟩:=find s passed (adapt s a l (by rw [t];exact ⟨g,p⟩))
  exact ⟨u,r,w,k⟩
#print axioms reduce
end Order
end K3.Fair.Reef
