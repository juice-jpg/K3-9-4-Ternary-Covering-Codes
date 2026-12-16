import MosaicCode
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
namespace Marks
open K3.Fair.Lagoon (within marked leftFlag rightFlag Price)
def bits (xs:List Nat):Nat:=xs.foldr (fun x v=>(2^x) ||| v) 0
theorem bit_mem (p:Nat.testBit (bits C) i=true): i∈C:=by
  induction C with
  | nil=>simp [bits] at p
  | cons a C h=>
    change Nat.testBit ((2^a) ||| bits C) i=true at p
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at p
    exact List.mem_cons.mpr (Or.imp Eq.symm h p)
def pocket (s h:Nat):=(s >>> (room h*2048)) &&& (2^2048-1)
def contains (s h:Nat) (xs:List Nat):Bool:=pocket s h &&& bits xs == pocket s h
theorem allowed (m:s.testBit (room h*2048+j)=true) (e:contains s h C = true) (b:j<2048):
   j∈C:=by
  have w:(pocket s h).testBit j=true:=by
    rw [pocket,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    simp [m,b]
  apply bit_mem;have a:pocket s h &&& bits C=pocket s h:=beq_iff_eq.mp e
  rw [←a,Nat.testBit_and,Bool.and_eq_true] at w;exact w.2
def honest (p h a b c:Nat):Bool:=
 (List.range 7).all (fun i=>(List.range 3).all (fun t=>T p i t==fee h a b c i t))
theorem earns (hw:w<3^7)(hp:honest p h a b c=true):
    cell (OldTide.invoice p 7) w= label h a b c w:=by
  rw [(mult 7 p (by decide)).2 _ hw,dutyForm _ _ _ hw]
  apply total_eq
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hp i hi)
    (byPlace w i) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
def stripe (p:Nat) (xs:List Nat):=
 OldCut.signed (OldTide.invoice p 7) 2048 ||| xs.foldr (fun i a=>Lagoon.band p i ||| a) 0
theorem earnBand (hw:w<3^7) (t:cell (OldTide.invoice p 7) w=j) (b:j<2048):
    flag (Lagoon.band p j) w:=by
  have lim:bounded (OldTide.invoice p 7) (half-1):=weight (mult 7 p (by decide)).1.lim (by decide)
  have i:w<5^6:=by omega
  have r:flag (OldCut.signed (OldTide.invoice p 7) j) w:=
    (OldCut.atLeast lim i (by unfold half;omega)).mpr (by omega)
  have u:¬flag (OldCut.signed (OldTide.invoice p 7) (j+1)) w:=fun z=>by
    have q:=(OldCut.atLeast lim i (show j+1≤half by unfold half;omega)).mp z
    omega
  apply OldCut.shared (within hw)
  unfold flag at *
  rw [Nat.testBit_xor,r,Bool.eq_false_iff.mpr u];rfl
structure Line where
  p:Nat
  xs:List Nat
def assay (s a b c:Nat)(l:Line):Bool:=
 let h:=forms a b c
 honest l.p h a b c && contains s h l.xs
def groupMask (l:Line):=stripe l.p l.xs
set_option maxHeartbeats 1800000
theorem admitColumn {l:Line}(r:Layer s)(v:Risk ⟨a,b,c,w⟩) (hp:assay s a b c l=true):
   flag (groupMask l) w:=by
  have hw:w<3^7:=v.good.2.2.2
  let h:=forms a b c
  let j:=label h a b c w
  have c₁:honest l.p h a b c=true ∧ contains s h l.xs=true:= Bool.and_eq_true _ _ |>.mp hp
  have g:cell (OldTide.invoice l.p 7) w=j:=earns (a:=a) (b:=b) (c:=c) (p:=l.p) (h:=h) hw c₁.1
  have tagHit:s.testBit (room h*2048+j)=true:=head (s:=s) (v:=⟨a,b,c,w⟩) (r v)
  unfold groupMask stripe
  by_cases k:j<2048
  · have z:j∈l.xs:=allowed (s:=s) (j:=j) (h:=h) (C:=l.xs) tagHit c₁.2 k
    have e:flag (Lagoon.band l.p j) w:=earnBand (p:=l.p) hw g k
    exact rightFlag (marked (f:=Lagoon.band l.p) z e)
  have lim:bounded (OldTide.invoice l.p 7) (half-1):=weight (mult 7 l.p (by decide)).1.lim (by decide)
  have b:2048≤cell (OldTide.invoice l.p 7) w:=g.symm ▸ (Nat.le_of_not_lt k)
  exact leftFlag ((OldCut.atLeast lim (show w<5^6 by omega) (show 2048≤half by decide)).mpr b)
#print axioms admitColumn
end Marks
namespace Marks
open K3.Fair.Lagoon (Price within panel7)
structure Plan where
  abc:Line
  abd:Line
  acd:Line
  bcd:Line
def ordered (s:Nat) (v:Quad) (t:Plan):=
 assay s v.a v.b v.c t.abc && assay s v.a v.b v.d t.abd &&
 assay s v.a v.c v.d t.acd && assay s v.b v.c v.d t.bcd
def paper (t:Plan) := groupMask t.abc &&& groupMask t.abd &&& groupMask t.acd &&& groupMask t.bcd
theorem shield {t:Plan} (h:Layer s)(B:Live (row v++M) L) (e:ordered s v t=true) (m:w∈M):
    flag (paper t) w:=by
  simp only [ordered,Bool.and_eq_true] at e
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
  exact OldCut.shared (OldCut.shared (OldCut.shared
    (admitColumn h ⟨v.d::C,L,i⟩ a)
    (admitColumn h ⟨v.c::C,L,k⟩ b))
    (admitColumn h ⟨v.b::C,L,n⟩ c))
    (admitColumn h ⟨v.a::C,L,t₃⟩ d)

theorem prune (t:Plan) (d:Price)
    (e:(ordered s v t && ready (row v) (paper t) d)=true) (h:Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>shield h B u m) ok
theorem blocked (t:Plan)(e:(ordered s v t && paper t == 0)=true)(h:Layer s):Empty v:=by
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
#print axioms prune
end Marks
namespace Marks
open K3.Fair.Lagoon (Price within panel7)
def Ruled (v:Quad)(x:Nat):Prop:=∀M L:List Nat, ¬Live ((row v++[x])++M) L
theorem fifth (p:Price) (t:ready (row v++[x]) panel7 p=true) : Ruled v x:=by
  intro M L B
  exact paid B p (fun _ m=>within (middle B _ m)) t
theorem gone (r:Ruled v x) (B:Live (row v++M) L) (e:w∈M):w≠x:=by
  intro z;subst x
  have a:=B.rearrange ((List.Perm.refl (row v)).append (List.perm_cons_erase e))
  exact r (M.erase w) L (by simpa only [List.append_assoc,List.singleton_append] using a)
def eraseTwo (t x y:Nat) := (t ^^^ 2^(24*x+23)) ^^^ 2^(24*y+23)
theorem kept (h:flag t w)(a:w≠x)(b:w≠y): flag (eraseTwo t x y) w:=by
  unfold flag at *
  rw [eraseTwo,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_two_pow,
      h,decide_eq_false (by omega),decide_eq_false (by omega)]
  rfl
theorem blockers (t:Plan) (d:Price) (u:Ruled v x) (q:Ruled v y)
    (e:(ordered s v t && ready (row v) (eraseTwo (paper t) x y) d)=true) (h:Layer s):Empty v:=by
  obtain ⟨p,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>kept (shield h B p m) (gone u B m) (gone q B m)) ok
#print axioms blockers
end Marks
namespace Marks
def among (v:Quad)(gs:List Catalogue):Bool :=
  gs.any (shows v)
def Chain (gs:List Catalogue) : Prop :=
 ∀{P:Quad→Prop} {v:Quad},Stable P→Risk v→P v→∃u:Quad,Risk u ∧ P u ∧ among u gs=true
def Listed (s:Nat)(gs:List Catalogue):Prop:=∀u:Quad,among u gs=true→Marked s u
variable {gs:List Catalogue} {book:Catalogue}
theorem enter (b:Stage book) (f:Verified (fun v=>among v gs=true) book):Chain gs:=by
  intro p v h g q
  obtain ⟨u,x,z,e⟩:=b h g q
  exact ⟨u,x,z,f _ e⟩
theorem leave (b:Chain (book::gs)) (f:Verified Empty book):Chain gs:=by
  intro p v h g q
  obtain ⟨u,x,z,e⟩:=b h g q
  simp only [among,List.any_cons,Bool.or_eq_true] at e
  exact ⟨u,x,z,e.resolve_left (fun k=>f _ k x)⟩
theorem alone (b:Chain [book]):Stage book:=by
  intro p v h g q
  obtain ⟨u,x,z,e⟩:=b h g q
  exact ⟨u,x,z,by simpa [among] using e⟩
theorem line (b:Chain gs) (f:Listed s gs):Layer s:=by
  intro u g
  apply Classical.byContradiction;intro n
  obtain ⟨v,_,h,t⟩:=b (missing s) g n
  exact h (f v t)
theorem Marked.widen (h:Marked s v)(f:∀i,s.testBit i=true→t.testBit i=true):Marked t v:=by
  simp only [Marked,badge,Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1), f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.1.2⟩, f _ h.1.1.1.1.1.2⟩, f _ h.1.1.1.1.2⟩, f _ h.1.1.1.2⟩, f _ h.1.1.2⟩, f _ h.1.2⟩, f _ h.2⟩

theorem cover (f:Verified (Marked s) book) (k:Listed t gs) (a:s ||| t=r): Listed r (book::gs):=by
  subst r
  intro v g
  simp only [among,List.any_cons,Bool.or_eq_true] at g
  rcases g with u|u
  · exact (f v u).widen fun i l=>by rw [Nat.testBit_or,l,Bool.true_or]
  exact (k v u).widen fun i l=>by rw [Nat.testBit_or,l,Bool.or_true]
theorem ends (f:Verified (Marked s) book) (e:s=t): Listed t [book]:=by
  subst t
  intro v g
  exact f v (by simpa [among] using g)
#print axioms cover
#print axioms line
end Marks
end K3.Fair.Reef
