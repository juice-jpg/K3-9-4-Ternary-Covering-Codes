import ReefRank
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
def Fork (T U:Catalogue):Prop:=
 ∀{P:Quad→Prop} {v:Quad},Stable P→Risk v→P v→∃u:Quad,Risk u ∧ P u ∧ (Alive T u ∨ Alive U u)
variable {T U W:Catalogue}
def banks (T U:Catalogue)(v:Quad) := shows v T || shows v U
theorem Stage.fork (b:Stage T)(e:Verified (fun v=>banks U W v=true) T):Fork U W:=by
  intro P q h g r
  obtain ⟨v,a,l,z⟩:=b h g r
  exact ⟨v,a,l,Bool.or_eq_true _ _ |>.mp (e _ z)⟩
theorem Fork.shrink (b:Fork T U)(e:Verified (Admits (Alive W)) U):Fork T W:=by
  intro P q h g r
  obtain ⟨v,a,l,z⟩:=b h g r
  exact ⟨v,a,l,z.imp_right (fun k=>e v k a)⟩
theorem Fork.end (b:Fork T U) (e:Verified Empty U):Stage T:=by
  intro P q h g r
  obtain ⟨v,a,l,z⟩:=b h g r
  exact ⟨v,a,l,z.resolve_right (fun w=>e v w a)⟩
theorem Marked.widen (h:Marked s v)(f:∀i,s.testBit i=true→t.testBit i=true):Marked t v:=by
  simp only [Marked,badge,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1), f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.2⟩, f _ h.1.1.1.1.2⟩, f _ h.1.1.1.2⟩, f _ h.1.1.2⟩, f _ h.1.2⟩, f _ h.2⟩
theorem Fork.mark (b:Fork T U)(e:Verified (Marked s) T)(c:Verified (Marked t) U)
    (z:s ||| t=r): Layer r:=by
  subst r
  intro v g
  apply Classical.byContradiction;intro y
  obtain ⟨q,_,a,k⟩:=b (missing (s ||| t)) g y
  rcases k with w|w
  · exact a ((e _ w).widen fun i l=>by rw [Nat.testBit_or,l,Bool.true_or])
  exact a ((c _ w).widen fun i l=>by rw [Nat.testBit_or,l,Bool.or_true])
open K3.Fair.Lagoon (correct)
theorem noPort (t:Quad)(e:(correct v t && footprint s v t == 0)=true)(h:Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  have size:=B.m
  rw [List.length_append] at size
  have vlen:(row v).length=4:=rfl
  cases M with
  | nil=>simp only [List.length_nil] at size;omega
  | cons y ys=>
    have q:=shield h B u (List.mem_cons_self (a:=y) (l:=ys))
    rw [beq_iff_eq.mp ok] at q
    simp [flag] at q
#print axioms Fork.mark
#print axioms noPort
def spread (n p t:Nat):=gather (fun i=>if n≤i then t <<< (i*p) else 0)
def area (n:Nat):=spread n 32768 (spread n 4096 (spread n 512 (spread n 64
     (spread n 8 (spread n 1 1)))))
theorem gatherBit {f:Nat→Nat}(hi:i<8)(e:(f i).testBit j=true):(gather f).testBit j=true:=by
  have u:∀l:List Nat,i∈l→(l.foldr (fun a b=>f a ||| b) 0).testBit j=true:=by
    intro l
    induction l with
    | nil=>simp
    | cons a l h=>
      intro z
      rw [List.foldr_cons,Nat.testBit_or]
      rcases List.mem_cons.mp z with rfl|g
      · simp [e]
      simp [h g]
  exact u _ (List.mem_range.mpr hi)
theorem shiftSlot (p:Nat)(h:n≤i ∧ i<8)(b:t.testBit j=true):
    (spread n p t).testBit (i*p+j)=true:=by
  unfold spread
  apply gatherBit h.2
  rw [if_pos h.1,Nat.testBit_shiftLeft]
  simp [show i*p+j-i*p=j by omega,b]
def valid (k a b:Nat):Prop:=k≤dist 7 a b ∧ dist 7 a b<8
theorem signedArea (r:valid n a b)(s:valid n a c)(t:valid n b c)(u:valid n a d)
   (v:valid n b d)(w:valid n c d): (area n).testBit (code ⟨a,b,c,d⟩)=true:=by
  have q:=shiftSlot 32768 r (shiftSlot 4096 s (shiftSlot 512 t (shiftSlot 64 u
                 (shiftSlot 8 v (shiftSlot 1 w Nat.testBit_one_zero)))))
  have eq:code ⟨a,b,c,d⟩=dist 7 a b*32768+(dist 7 a c*4096+(dist 7 b c*512+
         (dist 7 a d*64+(dist 7 b d*8+(dist 7 c d*1+0))))) :=by
    simp only [code,sign];omega
  rw [eq];exact q
def Wide (n:Nat) (v:Quad):=n≤dist 7 v.a v.b ∧ n≤dist 7 v.a v.c ∧ n≤dist 7 v.a v.d ∧
    n≤dist 7 v.b v.c ∧ n≤dist 7 v.b v.d ∧ n≤dist 7 v.c v.d
def broad (n:Nat) (v:Quad):=decide (n≤dist 7 v.a v.b ∧ n≤dist 7 v.a v.c ∧ n≤dist 7 v.a v.d ∧
    n≤dist 7 v.b v.c ∧ n≤dist 7 v.b v.d ∧ n≤dist 7 v.c v.d)
theorem showWide {t:Catalogue} (h:allOf (broad n) t=true):Verified (Wide n) t:=
 (audit h).change fun _ b=>by unfold Wide;exact of_decide_eq_true b
theorem fitting (ha:a<3^7)(hb:b<3^7)(e:n≤dist 7 a b):valid n a b:=
 ⟨e,by have k:=Ridge.hits ha hb;omega⟩
theorem valid.sw (r:valid n a b):valid n b a:=by
  unfold valid;rw [flipDist];exact r

theorem Wide.inArea (p:Wide n v) (h:Risk v):Marked (area n) v:=by
  obtain ⟨a,b,c,d⟩:=h.good
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=p
  have dab:=fitting a b ab;have dac:=fitting a c ac;have dad:=fitting a d ad
  have dbc:=fitting b c bc;have dbd:=fitting b d bd;have dcd:=fitting c d cd
  simp only [Marked,badge,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(signedArea dab dac dbc dad dbd dcd),
   (signedArea dab dad dbd dac dbc dcd.sw)⟩,
   (signedArea dac dab dbc.sw dad dcd dbd)⟩,
   (signedArea dac dad dcd dab dbc.sw dbd.sw)⟩,
   (signedArea dad dab dbd.sw dac dcd.sw dbc)⟩,
   (signedArea dad dac dcd.sw dab dbd.sw dbc.sw)⟩,
   (signedArea dab.sw dbc dac dbd dad dcd)⟩,
   (signedArea dab.sw dbd dad dbc dac dcd.sw)⟩,
   (signedArea dbc dab.sw dac.sw dbd dcd dad)⟩,
   (signedArea dbc dbd dcd dab.sw dac.sw dad.sw)⟩,
   (signedArea dbd dab.sw dad.sw dbc dcd.sw dac)⟩,
   (signedArea dbd dbc dcd.sw dab.sw dad.sw dac.sw)⟩,
   (signedArea dac.sw dbc.sw dab dcd dad dbd)⟩,
   (signedArea dac.sw dcd dad dbc.sw dab dbd.sw)⟩,
   (signedArea dbc.sw dac.sw dab.sw dcd dbd dad)⟩,
   (signedArea dbc.sw dcd dbd dac.sw dab.sw dad.sw)⟩,
   (signedArea dcd dac.sw dad.sw dbc.sw dbd.sw dab)⟩,
   (signedArea dcd dbc.sw dbd.sw dac.sw dad.sw dab.sw)⟩,
   (signedArea dad.sw dbd.sw dab dcd.sw dac dbc)⟩,
   (signedArea dad.sw dcd.sw dac dbd.sw dab dbc.sw)⟩,
   (signedArea dbd.sw dad.sw dab.sw dcd.sw dbc dac)⟩,
   (signedArea dbd.sw dcd.sw dbc dad.sw dab.sw dac.sw)⟩,
   (signedArea dcd.sw dad.sw dac.sw dbd.sw dbc.sw dab)⟩,
   (signedArea dcd.sw dbd.sw dbc.sw dad.sw dac.sw dab.sw)⟩
theorem Marked.both (u:Marked s v)(h:Marked t v):Marked (s &&& t) v:=by
  simp only [Marked,badge,Nat.testBit_and,Bool.and_eq_true] at u h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.1.2,h.1.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.1.2,h.1.1.1.1.1.2⟩⟩,⟨u.1.1.1.1.2,h.1.1.1.1.2⟩⟩,⟨u.1.1.1.2,h.1.1.1.2⟩⟩,⟨u.1.1.2,h.1.1.2⟩⟩,⟨u.1.2,h.1.2⟩⟩,⟨u.2,h.2⟩⟩
theorem Fork.paint (b:Fork T U) (k:Layer s) (e:Verified (Wide n) T) (c:Verified (Marked t) U)
    (z:(s &&& area n) ||| t=r): Layer r:=by
  subst r
  intro v g
  apply Classical.byContradiction;intro y
  obtain ⟨q,o,a,f⟩:=b (missing ((s &&& area n) ||| t)) g y
  rcases f with w|w
  · exact a (((k o).both ((e _ w).inArea o)).widen fun i l=>by rw [Nat.testBit_or,l,Bool.true_or])
  exact a ((c _ w).widen fun i l=>by rw [Nat.testBit_or,l,Bool.or_true])
theorem shiftBroad (n:Nat):Stable (fun q=>¬Wide n q):=by
  constructor
  · intro v f g z I
    obtain ⟨a,b,c,d⟩:=g.good
    simpa only [Wide,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ a d,I.dists _ _ b c,
       I.dists _ _ b d,I.dists _ _ c d] using z
  intro v _ e j h
  apply e
  match j with
  | 0=>simp only [Wide,move,flipDist _ v.b v.a] at h ⊢;exact ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩
  | 1=>simp only [Wide,move,flipDist _ v.c v.b] at h ⊢;exact ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩
  | _+2=>simp only [Wide,move,flipDist _ v.d v.c] at h ⊢;exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
theorem Stage.spread (b:Stage T) (p:Verified (Wide n) T) (h:Risk v):Wide n v:=by
  apply Classical.byContradiction;intro y
  obtain ⟨_,_,f,w⟩:=b (shiftBroad n) h y
  exact f (p _ w)
#print axioms Fork.paint
#print axioms Stage.spread
end K3.Fair.Reef
