import IceOrbit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
variable {A:Family}
open K3.Cut (flag)
def space (x a b t:Nat):Nat:=if 4<dist 7 x t ∧ 3<dist 7 a t ∧ 3<dist 7 b t then 1 else 0
def margin (x a b y:Nat):Nat:=
 total (List.range (3^7)) (fun t=>if dist 7 y t≤3 then space x a b t else 0)

theorem balance (x a b y:Nat):loss ⟨x,a,b,y⟩+margin x a b y =
    total (List.range (3^7)) (space x a b):=by
  rw [loss,margin,←total_add];apply total_eq;intro t _
  simp only [left,space]
  split <;> split <;> split <;> omega

theorem Best.limit (B:Best A ⟨x,a,b,c⟩)(h:A.ok x (a::b::c::M) L)(m:y∈M):
    margin x a b y ≤ margin x a b c:=by
  have p:=List.perm_cons_erase m
  have s: M.Perm (y::M.erase y):=p
  have q := A.rear h ((s.cons c).cons b |>.cons a)
  have k:A.ok x (a::b::y::c::M.erase y) L:=A.rear q (((List.Perm.swap y c _).cons b).cons a)
  have ge:=B.2 ⟨x,a,b,y⟩ ⟨c::M.erase y,L,k⟩
  have i:=balance x a b c
  have j:=balance x a b y
  omega

theorem Best.limit3 (B:Best A v)(h:A.ok v.a (chosen v++M) L)(m:y∈M):
    margin v.a v.b v.c y≤margin v.a v.b v.c v.d ∧
    margin v.a v.c v.d y≤margin v.a v.c v.d v.b ∧
    margin v.a v.d v.b y≤margin v.a v.d v.b v.c:=by
  rcases v with ⟨x,a,b,c⟩
  have p:=turned .rot ⟨x,a,b,c⟩
  have q:=turned .rev ⟨x,a,b,c⟩
  exact ⟨B.limit h m,(B.perm (v':=⟨x,b,c,a⟩) rfl p).limit (A.rear h (p.append_right M)) m,
    (B.perm (v':=⟨x,c,a,b⟩) rfl q).limit (A.rear h (q.append_right M)) m⟩

theorem pulse (y i:Nat): cell (pp y) i=if i=y then 1 else 0:=by
  by_cases h:i=y
  · rw [if_pos h,h]
    simpa only [Nat.one_mul,Nat.zero_add] using (dshift 1 y 0)
  rw [if_neg h]
  by_cases lt:i<y
  · simpa only [Nat.one_mul] using (belowShift 1 lt)
  apply tail_zero (n:=y+1) _ (by omega)
  rw [pp_add,show pp 1=base from rfl]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<base by decide) (pp_pos y)

theorem pulseBound (y:Nat):bounded (pp y) 511:=by
  intro i;rw [pulse];split <;> omega

theorem gainCell (y:Nat)(hy:y<3^7) (r:Nat) (hx:x<3^7):
    cell (wave 7 (pp y) 7 r) x=if dist 7 y x≤r then 1 else 0:=by
  rw [shore (pulseBound y) (by decide) hx, Twelve.Rich.symm 7 y x]
  let g:=fun i=>if dist 7 x i≤r then cell (pp y) i else 0
  have e:g y=(if dist 7 x y≤r then 1 else 0):=by simp [g,pulse]
  rw [←e];apply Nat.le_antisymm
  · apply spike _ List.nodup_range
    intro i _ ne;simp [g,pulse,ne]
  exact term_le_total (List.mem_range.mpr hy) g

theorem cAnd (v w i:Nat) : cell (v &&& w) i = cell v i &&& cell w i:=by
  unfold cell;rw [Nat.shiftRight_and_distrib];exact Nat.and_mod_two_pow (n:=24)
theorem cXor (v w i:Nat) : cell (v ^^^ w) i = cell v i ^^^ cell w i:=by
  unfold cell;rw [Nat.shiftRight_xor_distrib];exact Nat.xor_mod_two_pow (n:=24)
def ones:=panel 2187 1
def blank (x a b:Nat) :=
  (((v7x4 (pp x)) ^^^ ones) &&& ((v7x3 (pp a)) ^^^ ones) &&& ((v7x3 (pp b)) ^^^ ones)) &&& ones

theorem blankBound (x a b:Nat):bounded (blank x a b) 511:=by
  intro i;apply Nat.le_trans (dmask _ _ _);rw [ones,dpanel _ _ _ (by decide)];split <;> omega

theorem blankAt (hx:x<3^7)(ha:a<3^7)(hb:b<3^7)(ht:t<3^7) :
    cell (blank x a b) t=space x a b t:=by
  have e:cell ones t=1:=by rw [ones,dpanel _ _ _ (by decide),if_pos ht]
  simp only [blank,cAnd,cXor,e,v7x4_spec,v7x3_spec,gainCell _ hx _ ht,gainCell _ ha _ ht,
    gainCell _ hb _ ht,space]
  split <;> split <;> split <;> split <;> (first | rfl | omega)

def gains (x a b:Nat):=v7x3 (blank x a b)
theorem gainsAt (hx:x<3^7)(ha:a<3^7)(hb:b<3^7)(ht:t<3^7):
    cell (gains x a b) t=margin x a b t:=by
  rw [gains,v7x3_spec,shore (blankBound _ _ _) (by decide) ht,margin]
  apply total_eq;intro j m
  rw [blankAt hx ha hb (List.mem_range.mp m)]

#print axioms Best.limit3
#print axioms gainsAt

def poles:=panel 2187 half
def liftMask (d t:Nat):=d+panel 2187 (half-t)
def below (d m:Nat):=poles ^^^ (poles &&& liftMask d (m+1))
theorem inside (hi:i<3^7):flag poles i:=by
  rw [poles,Cut.limb,dpanel _ _ _ (by decide),if_pos hi]
  exact Nat.le_refl _

theorem liftAt (hd:bounded d (half-1)) (hi:i<3^7) (ht:t≤half):
    flag (liftMask d t) i ↔ t≤cell d i :=by
  have l:half-t<base:=by unfold half base;omega
  have p:bounded (panel 2187 (half-t)) half:=by
    intro j;rw [dpanel _ _ _ l];split <;> omega
  rw [Cut.limb,liftMask,(Packet.block hd p (by decide)).2,dpanel _ _ _ l,if_pos hi];omega

theorem under (h:flag p i)(hd:bounded d (half-1)) (hi:i<3^7)
    (hm:m<half)(cut:p &&& liftMask d (m+1)=0) : cell d i≤m:=by
  by_cases e:cell d i≤m
  · exact e
  have z:=Cut.shared h ((liftAt hd hi hm).mpr (by omega))
  rw [cut,Cut.limb] at z
  simp [half,cell] at z

theorem hasSlot (hi:i<3^7)(hd:bounded d (half-1))(hm:cell d i≤m)(small:m<half):
    flag (below d m) i:=by
  have q:¬flag (liftMask d (m+1)) i:=by rw [liftAt hd hi small];omega
  have g:=inside hi
  unfold flag at q g
  have z:(liftMask d (m+1)).testBit (24*i+23)=false:=by
    exact Bool.eq_false_iff.mpr q
  simp only [flag,below,Nat.testBit_xor,Nat.testBit_and,g,z]
  rfl

theorem sumsSmall {p:Nat}(ok:bounded p 511)(r:Nat):bounded (wave 7 p 7 r) (half-1):=
  weight (waveBound ok (by decide:7≤8) _ _) (by decide)
def lane (x a b c:Nat):=let d:=gains x a b;below d (cell d c)
theorem laneAt (hx:x<3^7)(ha:a<3^7)(hb:b<3^7)(hc:c<3^7)(hy:y<3^7)
    (u:margin x a b y≤margin x a b c):flag (lane x a b c) y:=by
  have sd:bounded (gains x a b) (half-1):=by
    rw [gains,v7x3_spec];exact sumsSmall (blankBound _ _ _) _
  apply hasSlot hy sd
  · rwa [gainsAt hx ha hb hy,gainsAt hx ha hb hc]
  have e:=sd c
  unfold half at e ⊢;omega
def fields (v:Quad):=lane v.a v.b v.c v.d &&& lane v.a v.c v.d v.b &&& lane v.a v.d v.b v.c
theorem Best.mask (B:Best A v)(h:A.ok v.a (chosen v++M) L)(m:y∈M):
    flag (fields v) y:=by
  obtain ⟨a,b,c,d⟩:=B.1.good
  have k:= (A.words h).2.1 _ (List.mem_append.mpr (.inr m))
  obtain ⟨r,s,w⟩:=B.limit3 h m
  exact Cut.shared (Cut.shared (laneAt a b c d k r) (laneAt a c d b k s)) (laneAt a d b c k w)

#print axioms Best.mask

end K3.IceCap
