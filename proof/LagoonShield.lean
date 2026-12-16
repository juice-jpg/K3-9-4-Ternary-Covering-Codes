import LagoonCases
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Lagoon
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
def diff (p x:Nat) := (List.range 7).all (fun i=>(List.range 3).all (fun a=>
 T p i a == if byPlace x i=a then 0 else 1))
theorem di (hx:x<3^7) (hw:w<3^7) (hp:diff p x=true) :
    cell (OldTide.invoice p 7) w=dist 7 x w:=by
  rw [(mult 7 p (by decide)).2 _ hw,dutyForm _ _ _ hw]
  have m:=Ridge.hits hx hw
  have e:total (List.range 7) (fun i=>T p i (byPlace w i))+
      total (List.range 7) (fun i=>Fan.tag (byPlace x i=byPlace w i))=7:=by
    rw [←total_add,total_eq _ _ (fun _=>1) (by
      intro i hi
      have l:=beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hp i hi)
        (byPlace w i) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      rw [l];split
      · rename_i h;rw [Fan.goodTag h]
      rename_i h;rw [Fan.badTag h]),total_const,List.length_range]
  omega

def band (p k:Nat) :=
  panel7 &&& (OldCut.signed (OldTide.invoice p 7) k ^^^ OldCut.signed (OldTide.invoice p 7) (k+1))
theorem bandHit (hx:x<3^7)(hw:w<3^7)(hp:diff p x=true):
    flag (band p (dist 7 x w)) w:=by
  have e:=di hx hw hp
  have t:=Ridge.hits hx hw
  have b:bounded (OldTide.invoice p 7) (half-1):=weight (mult 7 p (by decide)).1.lim (by decide)
  have i:w<5^6:=by omega
  have f:=OldCut.atLeast b i (show dist 7 x w ≤half by unfold half;omega)
  have g:=OldCut.atLeast b i (show dist 7 x w+1≤half by unfold half;omega)
  have r:=f.mpr (by omega)
  have l:¬flag (OldCut.signed (OldTide.invoice p 7) (dist 7 x w+1)) w :=fun u=>by
    have a:=g.mp u;omega
  apply OldCut.shared (within hw)
  unfold flag at *
  rw [Nat.testBit_xor,r,Bool.eq_false_iff.mpr l];rfl

theorem marked {α:Type} {l:List α} {a:α} {f:α→Nat} (m:a∈l) (t:flag (f a) w) :
    flag (l.foldr (fun i v=> f i ||| v) 0) w:=by
  induction l with
  | nil=>cases m
  | cons i l ih=>
    rw [List.foldr_cons,flag,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl t
    exact .inr (ih m)
theorem leftFlag {a b:Nat}(h:flag a w):flag (a ||| b) w:=by
  rw [flag,Nat.testBit_or,Bool.or_eq_true];exact .inl h
theorem rightFlag {a b:Nat}(h:flag b w):flag (a ||| b) w:=by
  rw [flag,Nat.testBit_or,Bool.or_eq_true];exact .inr h
abbrev Tri:=Nat×Nat×Nat
def turns (s:Tri):List Tri:=
 let a:=s.1
 let b:=s.2.1
 let c:=s.2.2
 [(a,b,c),(b,a,c),(a,c,b),(c,a,b),(b,c,a),(c,b,a)]
theorem untwist (a b c:Nat):(a,b,c)∈turns (sort3 a b c):=by
  have h : a≤b ∧ b≤c ∨ a≤c ∧ c≤b ∨ b≤a ∧ a≤c ∨ b≤c ∧ c≤a ∨ c≤a ∧ a≤b ∨ c≤b ∧ b≤a:=by omega
  have sorted {u v t:Nat}(h₁:u≤v)(h₂:v≤t) : sort3 u v t=(u,v,t):=by
    unfold sort3
    rw [Nat.min_eq_left h₂,Nat.min_eq_left h₁,Nat.max_eq_right h₂,Nat.max_eq_right (Nat.le_trans h₁ h₂)]
    exact Prod.ext rfl (Prod.ext (by dsimp;omega) rfl)
  have swap (a b c:Nat): sort3 a b c=sort3 b a c:=by
    rw [sort3,sort3,early,late,Nat.add_comm a b]
  have flip (a b c:Nat):sort3 a b c=sort3 a c b:=by
    rw [sort3,sort3,Nat.min_comm b c,Nat.max_comm b c,Nat.add_right_comm a b c]
  rcases h with h|h|h|h|h|h
  · rw [sorted h.1 h.2];simp [turns]
  · rw [flip,sorted h.1 h.2];simp [turns]
  · rw [swap,sorted h.1 h.2];simp [turns]
  · rw [swap,flip,sorted h.1 h.2];simp [turns]
  · rw [flip,swap,sorted h.1 h.2];simp [turns]
  rw [flip,swap,flip,sorted h.1 h.2];simp [turns]
variable {qs qs':List Quad}
def piece (a b e p q r:Nat)(t:Tri):Nat:=
 let u:=t.1
 let v:=t.2.1
 let w:=t.2.2
 if 8*a≤u ∧ u<8*a+8 ∧ 8*b≤v ∧ v<8*b+8 ∧ e≤w ∧ (w-e)%8=0 ∧ (w-e)/8≤7 then
   band p (7-(w-e)/8) &&& band q (v-8*b) &&& band r (u-8*a)
 else 0
def openLane (a b p h:Nat):=if enough a b (7-h) then 0 else band p h
def side (qs:List Quad)(x b c p q r:Nat):=
 let a:=zed x b
 let u:=zed x c
 let e:=dist 7 b c
 ((List.range 8).foldr (fun h v=>openLane a u p h ||| v) 0) |||
 ((qs.flatMap (fun y=>turns (stamp y))).foldr (fun t v=>piece a u e p q r t ||| v) 0)
theorem layerSide (h:Layer qs)(B:Live x (b::c::w::M) L)
   (hp:diff p x=true)(hq:diff q b=true)(hr:diff r c=true):
    flag (side qs x b c p q r) w:=by
  have hx:=B.high
  have hb:=B.mid b (by simp)
  have hc:=B.mid c (by simp)
  have hw:=B.mid w (by simp)
  have dw:=Ridge.hits hx hw
  have db:=Ridge.hits hb hw
  have dc:=Ridge.hits hc hw
  by_cases ok:qualify ⟨x,b,c,w⟩
  · obtain ⟨y,m,_,t⟩:=h _ ⟨M,L,B⟩ ok
    let a:=8*zed x b+dist 7 c w
    let u:=8*zed x c+dist 7 b w
    let k:=8*zed x w+dist 7 b c
    have atSite:(a,u,k)∈qs.flatMap (fun y=>turns (stamp y)):=by
      apply List.mem_flatMap.mpr;refine ⟨_,m,?_⟩;rw [t];exact untwist _ _ _
    apply rightFlag
    apply marked atSite
    have e:k-dist 7 b c=8*zed x w:=by unfold k;omega
    have z:(8*zed x w)/8=zed x w:=by omega
    have j:8*zed x b≤a ∧ a<8*zed x b+8 ∧ 8*zed x c≤u ∧ u<8*zed x c+8 ∧
        dist 7 b c≤k ∧ (k-dist 7 b c)%8=0 ∧ (k-dist 7 b c)/8≤7:=by
      unfold k u a zed;omega
    dsimp only [piece]
    rw [if_pos j,e,z,show 7-zed x w=dist 7 x w from by unfold zed;omega,
      show u-8*zed x c=dist 7 b w by unfold u;omega,
      show a-8*zed x b=dist 7 c w by unfold a;omega]
    exact OldCut.shared (OldCut.shared (bandHit hx hw hp) (bandHit hb hw hq)) (bandHit hc hw hr)
  apply leftFlag
  apply marked (List.mem_range.mpr (show dist 7 x w<8 by omega))
  change ¬enough (zed x b) (zed x c) (7-dist 7 x w) at ok
  rw [openLane,if_neg ok]
  exact bandHit hx hw hp
def correct (v t:Quad):=
 diff t.a v.a && diff t.b v.b && diff t.c v.c && diff t.d v.d
def footprint (qs:List Quad) (v t:Quad):=
 side qs v.a v.b v.c t.a t.b t.c &&&
 side qs v.a v.b v.d t.a t.b t.d &&&
 side qs v.a v.c v.d t.a t.c t.d
theorem footprintHit {t:Quad} (h:Layer qs)(B:Live v.a (small v++M) L)(e:correct v t=true)(m:w∈M):
    flag (footprint qs v t) w:=by
  simp only [correct,Bool.and_eq_true] at e
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=e
  have p:=B.rearrange ((List.perm_cons_erase m).append_left (small v))
  let r:=M.erase w
  change Live v.a (v.b::v.c::v.d::w::r) L at p
  have i:=p.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have j:=p.rearrange (.cons _ (.swap _ _ _))
  have k:=j.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have l:=p.rearrange (.swap _ _ _)
  have q:=l.rearrange (.cons _ (.swap _ _ _))
  have n:=q.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  exact OldCut.shared (OldCut.shared (layerSide h i a b c) (layerSide h k a b d)) (layerSide h n a c d)
theorem layerPay (t:Quad) (d:Price)
    (e:(correct v t && ready v.a (small v) (footprint qs v t) d)=true) (h:Layer qs):¬Possible v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>footprintHit h B u m) ok
theorem step (h:Layer qs)(p:∀v∈qs,Possible v→v∈qs'):Layer qs':=by
  intro v B q
  obtain ⟨w,t,m,e⟩:=h v B q;exact ⟨w,p _ t m,m,e⟩
#print axioms layerPay
def lights (ws:List Nat) := ws.foldr (fun t v=>2^(24*t+23) ||| v) 0
theorem lit {ws:List Nat}(t:flag (lights ws) w):w∈ws:=by
  induction ws with
  | nil=>simp [flag,lights] at t
  | cons a ws ih=>
    rw [lights,List.foldr_cons,flag,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at t
    rcases t with e|e
    · exact List.mem_cons.mpr (.inl (by omega))
    exact List.mem_cons.mpr (.inr (ih e))

def Locked (v:Quad)(w:Nat):=∀{M L}, Live v.a ((small v++[w])++M) L→False
theorem lock (d:Price)(ok:ready v.a (small v++[w]) panel7 d=true) :
    Locked v w:=by
  intro M L B;exact paid B d (fun _ m=>within (middle B _ m)) ok
theorem done {ws:List Nat} {t:Quad} (h:Layer qs)
    (e:(correct v t && (footprint qs v t == lights ws))=true)
    (k:∀w∈ws,Locked v w):¬Possible v:=by
  obtain ⟨q,z⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  have l:=B.m
  rw [List.length_append] at l
  have m:(small v).length=3:=rfl
  obtain ⟨w,xs,rfl,_⟩:=cons (show M.length=1+1 by omega)
  have g:=footprintHit h B q (List.mem_cons_self)
  rw [beq_iff_eq.mp z] at g
  exact k _ (lit g) (M:=xs) (L:=L) (by rw [List.append_assoc];exact B)
#print axioms done
end K3.Fair.Lagoon
