import ReefSieve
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
open K3.Fair.Lagoon (diff band bandHit marked correct within panel7 Price di)
def score (v:Quad) := dist 7 v.a v.b+dist 7 v.a v.c+dist 7 v.b v.c+
 dist 7 v.a v.d+dist 7 v.b v.d+dist 7 v.c v.d
def First (v:Quad):Prop:=∀{u:Quad},Risk u→score v≤score u
theorem least :Stable First:=by
  constructor
  · intro v f h g i u r
    obtain ⟨a,b,c,d⟩:=h.good
    simpa only [score,Quad.app,i.dists _ _ a b,i.dists _ _ a c,i.dists _ _ b c,
        i.dists _ _ a d,i.dists _ _ b d,i.dists _ _ c d] using g r
  intro v _ h j u r
  have k:=h r
  match j with
  | 0 =>simp only [score,move,flipDist _ v.b v.a] at k ⊢;omega
  | 1 =>simp only [score,move,flipDist _ v.c v.b] at k ⊢;omega
  | _+2 =>simp only [score,move,flipDist _ v.d v.c] at k ⊢;omega
theorem winner (v:Quad) (g:Risk v):∃u,Risk u ∧ First u:=by
  generalize e:score v=n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih=>
    by_cases z:∃u,Risk u ∧ score u<score v
    · obtain ⟨q,r,d⟩:=z;exact ih (score q) (by omega) q r rfl
    exact ⟨v,g,fun {u} r=>Nat.le_of_not_lt fun t=>z ⟨_,r,t⟩⟩
theorem champion {t:Catalogue}(stage:Stage t)(v:Quad)(h:Risk v):
    ∃u, Risk u ∧ First u ∧ shows u t=true:=by
  obtain ⟨u,a,b⟩:=winner v h
  exact stage least a b

def distanceCap (p q r:Nat)(d:Nat) :=
 OldCut.signed (OldTide.invoice p 7+OldTide.invoice q 7+OldTide.invoice r 7) d
theorem legal (ha:a<3^7)(hb:b<3^7)(hc:c<3^7)(hw:w<3^7)
    (pa:diff p a=true)(pb:diff q b=true)(pc:diff r c=true)
    (g:d≤dist 7 a w+dist 7 b w+dist 7 c w):flag (distanceCap p q r d) w:=by
  have A:=mult 7 p (by decide);have B:=mult 7 q (by decide);have C:=mult 7 r (by decide)
  have e:=OldPacket.block A.1.lim B.1.lim (by decide)
  have f:=OldPacket.block e.1 C.1.lim (by decide)
  have a₁:=Ridge.hits ha hw;have a₂:=Ridge.hits hb hw;have a₃:=Ridge.hits hc hw
  have D:d≤half:=by unfold half;omega
  apply (OldCut.atLeast (weight f.1 (by decide)) (show w<5^6 by omega) D).mpr
  rw [f.2,e.2,di ha hw pa,di hb hw pb,di hc hw pc];exact g
def optimum (v t:Quad):=
 distanceCap t.a t.b t.c (dist 7 v.a v.d+dist 7 v.b v.d+dist 7 v.c v.d) &&&
 distanceCap t.a t.b t.d (dist 7 v.a v.c+dist 7 v.b v.c+dist 7 v.d v.c) &&&
 distanceCap t.a t.c t.d (dist 7 v.a v.b+dist 7 v.c v.b+dist 7 v.d v.b) &&&
 distanceCap t.b t.c t.d (dist 7 v.b v.a+dist 7 v.c v.a+dist 7 v.d v.a)
theorem quota {t:Quad} (h:First v)(B:Live (row v++M) L) (e:correct v t=true) (m:w∈M):
    flag (optimum v t) w:=by
  simp only [correct,Bool.and_eq_true] at e
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=e
  have P:=B.rearrange ((List.Perm.refl (row v)).append (List.perm_cons_erase m))
  let C:=M.erase w
  change Live (v.a::v.b::v.c::v.d::w::C) L at P
  have i:=P.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have j:=P.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have k:=j.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have l:=P.rearrange (.cons _ (.swap _ _ _))
  have g:=l.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have n:=g.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have z:=P.rearrange (.swap _ _ _)
  have t₁:=z.rearrange (.cons _ (.swap _ _ _))
  have t₂:=t₁.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have t₃:=t₂.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))

  have ra:=h (u:=⟨v.a,v.b,v.c,w⟩) ⟨v.d::C,L,i⟩
  have rb:=h (u:=⟨v.a,v.b,v.d,w⟩) ⟨v.c::C,L,k⟩
  have rc:=h (u:=⟨v.a,v.c,v.d,w⟩) ⟨v.b::C,L,n⟩
  have rd:=h (u:=⟨v.b,v.c,v.d,w⟩) ⟨v.a::C,L,t₃⟩
  have hw:=middle B _ m
  obtain ⟨ha,hb,hc,hd⟩:=Risk.good (v:=v) ⟨M,L,B⟩
  simp only [score] at ra rb rc rd
  refine OldCut.shared (OldCut.shared (OldCut.shared (legal ha hb hc hw a b c ?_)
    (legal ha hb hd hw a b d ?_)) (legal ha hc hd hw a c d ?_)) (legal hb hc hd hw b c d ?_)
  · omega
  · rw [flipDist _ v.d v.c];omega
  · rw [flipDist _ v.c v.b,flipDist _ v.d v.b];omega
  rw [flipDist _ v.b v.a,flipDist _ v.c v.a,flipDist _ v.d v.a];omega
def Banned (v:Quad):Prop:=First v→Empty v
theorem disallow {g:Catalogue} (stage:Stage g)(h:Verified Banned g):∀ {q:Quad},Empty q:=by
  intro q e
  obtain ⟨u,r,f,k⟩:=champion stage q e
  exact h _ k f r
theorem tested (t:Quad) (d:Price)
    (e:(correct v t && ready (row v) (optimum v t) d)=true):Banned v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro z ⟨M,L,B⟩
  exact paid B d (fun _ m=>quota z B u m) ok
theorem combined (t:Quad) (d:Price)
    (e:(correct v t && ready (row v) (footprint s v t &&& optimum v t) d)=true) (h:Layer s):Banned v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro z ⟨M,L,B⟩
  exact paid B d (fun _ m=>OldCut.shared (shield h B u m) (quota z B u m)) ok
#print axioms combined
def allOf (P:Quad→Bool) : Catalogue→Bool
 | .leaf b c d=>P ⟨0,b,c,d⟩
 | .cut _ l r=>allOf P l && allOf P r
theorem audit {P:Quad→Bool} {t:Catalogue} (v:allOf P t=true):Verified (fun q=>P q=true) t:=by
  induction t with
  | leaf b c d=>exact Verified.leaf v
  | cut z l r ih jh=>
    rw [allOf,Bool.and_eq_true] at v
    exact Verified.cut (ih v.1) (jh v.2)
theorem showMarks {s:Nat}{t:Catalogue} (v:allOf (badge s) t=true) : Verified (Marked s) t:= audit v
abbrev DistinctFour (v:Quad):Prop:=
  0<dist 7 v.a v.b ∧ 0<dist 7 v.a v.c ∧ 0<dist 7 v.b v.c ∧
  0<dist 7 v.a v.d ∧ 0<dist 7 v.b v.d ∧ 0<dist 7 v.c v.d
def quick (v:Quad) := decide (0<dist 7 v.a v.b ∧ 0<dist 7 v.a v.c ∧ 0<dist 7 v.b v.c ∧
  0<dist 7 v.a v.d ∧ 0<dist 7 v.b v.d ∧ 0<dist 7 v.c v.d)
theorem showFour {t:Catalogue} (p:allOf quick t=true):Verified DistinctFour t:=by
  exact (audit p).change fun _ h=>of_decide_eq_true h
theorem different :Stable (fun q=>¬DistinctFour q):=by
  constructor
  · intro v f h g i
    obtain ⟨a,b,c,d⟩:=h.good
    simpa only [DistinctFour,Quad.app,i.dists _ _ a b,i.dists _ _ a c,i.dists _ _ b c,
        i.dists _ _ a d,i.dists _ _ b d,i.dists _ _ c d] using g
  intro v _ h j
  match j with
  | 0 =>simp only [DistinctFour,move,flipDist _ v.b v.a] at h ⊢;omega
  | 1 =>simp only [DistinctFour,move,flipDist _ v.c v.b] at h ⊢;omega
  | _+2 =>simp only [DistinctFour,move,flipDist _ v.d v.c] at h ⊢;omega
theorem Stage.separated {t:Catalogue}(h:Stage t)(p:Verified DistinctFour t){v:Quad}(r:Risk v):DistinctFour v:=by
  apply Classical.byContradiction
  intro n
  obtain ⟨u,_,e,g⟩:=h different r n
  exact e (p _ g)
theorem showScore {t:Catalogue} (g:allOf (fun v=>decide (d≤score v)) t=true) :
    Verified (fun v=> d≤score v) t:=by
  exact (audit g).change fun _ h=>of_decide_eq_true h
theorem Stage.depth {t:Catalogue} (h:Stage t)(p:Verified (fun v=>d≤score v) t) {v:Quad}(r:Risk v):d≤score v:=by
  obtain ⟨u,_,e,g⟩:=champion h _ r
  exact Nat.le_trans (p _ g) (e r)
#print axioms Stage.depth
end K3.Fair.Reef
