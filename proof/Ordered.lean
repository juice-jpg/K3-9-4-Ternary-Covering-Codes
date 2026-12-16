import TenBounds
import CrossExtension
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.Ordered
variable {cs : List Nat} {i j k l : Col} {a b c d : Nat}
def second (i j : Col) := exch 8 i j
def more (i j k : Col) := exch 7 (second i j) (exch 8 i k)
def last (i j k l : Col) := exch 6 (more i j k) (more i j l)
def turn (i j k : Col) (x : Nat) :=
  rename (exch 6 (more i j k)) (rename (exch 7 (second i j)) (rename (exch 8 i) x))
def turn4 (i j k l : Col) (x : Nat) := rename (exch 5 (last i j k l)) (turn i j k x)

theorem exch_inj (s t : Col) {x y : Col} (h : exch s t x = exch s t y) : x=y := by
  have e := congrArg (exch s t) h
  rw [exchTwice,exchTwice] at e; exact e
theorem exch_first (x y : Col) : exch x y x=y := by simp [exch]
theorem exch_second (x y : Col) : exch x y y=x := by
  have e := exchTwice x y x; rwa [exch_first] at e
theorem fixed {x y z : Col} (hx : z≠x) (hy : z≠y) : exch x y z=z := by simp [exch,hx,hy]
theorem moved_second (ij : i≠j) : second i j≠8 := by
  intro eq; exact ij (exch_inj 8 i ((exch_second 8 i).trans eq.symm))
theorem moved_more (i : Col) (ki : k≠i) (kj : k≠j) (ij : i≠j) :
    more i j k≠8 ∧ more i j k≠7 := by
  unfold more
  have a := moved_second (Ne.symm ki)
  constructor
  · intro e
    exact a (exch_inj 7 (second i j) (e.trans (fixed (by decide) (Ne.symm (moved_second ij))).symm))
  · intro e
    exact kj (exch_inj 8 i (exch_inj 7 (second i j) (e.trans (exch_second 7 (second i j)).symm)))
theorem moved_last (ij : i≠j) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (lk : l≠k) :
    last i j k l≠8 ∧ last i j k l≠7 ∧ last i j k l≠6 := by
  have a := moved_more i ki kj ij
  have b := moved_more i li lj ij
  unfold last
  refine ⟨fun e => b.1 (exch_inj 6 (more i j k) (e.trans (fixed (by decide) (Ne.symm a.1)).symm)),
    fun e => b.2 (exch_inj 6 (more i j k) (e.trans (fixed (by decide) (Ne.symm a.2)).symm)),?_⟩
  intro e
  have u := exch_inj 6 (more i j k) (e.trans (exch_second 6 (more i j k)).symm)
  exact lk (exch_inj 8 i (exch_inj 7 (second i j) u))
theorem turn_ids (ij : i≠j) (ki : k≠i) (kj : k≠j) (x : Nat) :
    digit (turn i j k x) 8=digit x i ∧ digit (turn i j k x) 7=digit x j ∧
    digit (turn i j k x) 6=digit x k := by
  have s := moved_second ij
  have m := moved_more i ki kj ij
  have a : exch 6 (more i j k) 8=8 := fixed (by decide) (Ne.symm m.1)
  have b : exch 6 (more i j k) 7=7 := fixed (by decide) (Ne.symm m.2)
  have c : exch 7 (second i j) 8=8 := fixed (by decide) (Ne.symm s)
  simp only [turn,digit_rename,a,b,c,exch_first]
  simp only [more,second,exchTwice,and_self]
theorem turn4_ids (ij : i≠j) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (lk : l≠k) (x : Nat) :
    digit (turn4 i j k l x) 8=digit x i ∧ digit (turn4 i j k l x) 7=digit x j ∧
    digit (turn4 i j k l x) 6=digit x k ∧ digit (turn4 i j k l x) 5=digit x l := by
  have e := moved_last ij ki kj li lj lk
  have t := turn_ids ij ki kj x
  have f : exch 5 (last i j k l) 8=8 := fixed (by decide) (Ne.symm e.1)
  have g : exch 5 (last i j k l) 7=7 := fixed (by decide) (Ne.symm e.2.1)
  have h : exch 5 (last i j k l) 6=6 := fixed (by decide) (Ne.symm e.2.2)
  simp only [turn4,digit_rename,f,g,h,exch_first,t.1,t.2.1,t.2.2,true_and]
  simp only [turn,digit_rename,last,more,exchTwice]
theorem turn_good (i j k : Col) (cs : List Nat) : Good 9 (cs.map (turn i j k)) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx;exact renamed_bound _ _
theorem turn_cover (good : Good 9 cs) (cov : Covers 9 4 cs) (i j k : Col) :
    Covers 9 4 (cs.map (turn i j k)) := by
  have after {ls : List Nat} (a b : Col) : Good 9 (ls.map (rename (exch a b))) := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact renamed_bound _ _
  have u := cover_swap good cov 8 i
  have v := cover_swap (after _ _) u 7 (second i j)
  have w := cover_swap (after _ _) v 6 (more i j k)
  simpa only [List.map_map,Function.comp_def,turn] using w
theorem turn4_cover (good : Good 9 cs) (cov : Covers 9 4 cs) (i j k l : Col) :
    Covers 9 4 (cs.map (turn4 i j k l)) := by
  have h := cover_swap (turn_good i j k cs) (turn_cover good cov i j k) 5 (last i j k l)
  simpa only [List.map_map,Function.comp_def,turn4] using h

theorem eight_digit (b : Good 9 cs) (c : Nat) (mem : c ∈ cs) : c/3^8=digit c 8 := by
  have bound : c/3^8 < 3 := Nat.div_lt_of_lt_mul (b c mem)
  exact (Nat.mod_eq_of_lt bound).symm

def aux6 (cs : List Nat) (a b c : Nat) := trim 6 c (trim 7 b (trim 8 a (uniform 5 cs)))
def aux5 (cs : List Nat) (a b c d : Nat) := trim 5 d (aux6 cs a b c)
def pairCnt (cs : List Nat) (a b : Nat) (k : Col) (c : Nat) :=
  overlap cs 8 k a c + overlap cs 7 k b c
theorem aux6repr (B : Good 9 cs) (a b c : Nat) :
    aux6 cs a b c = cs.map (fun x =>
        (x%3^6,2+on x 8 a+on x 7 b+on x 6 c)) := by
  unfold aux6 trim uniform
  simp only [List.map_map,Function.comp_def]
  apply List.map_inj_left.mpr
  intro x mx
  have hi := eight_digit B x mx
  have m7 : x%3^8/3^7 = digit x 7 := Nat.mod_mul_right_div_self x (3^7) 3
  have m6 : x%3^7/3^6 = digit x 6 := Nat.mod_mul_right_div_self x (3^6) 3
  rw [Nat.mod_mod_of_dvd x (show 3^7 ∣ 3^8 by decide),
      Nat.mod_mod_of_dvd x (show 3^6 ∣ 3^7 by decide),hi,m7,m6]
  unfold on
  split <;> split <;> split <;> rfl

theorem aux5repr (B : Good 9 cs) (a b c d : Nat) :
    aux5 cs a b c d = cs.map (fun x =>
        (x%3^5,1+on x 8 a+on x 7 b+on x 6 c+on x 5 d)) := by
  unfold aux5 trim
  rw [aux6repr B,List.map_map]
  apply List.map_inj_left.mpr
  intro x _
  dsimp only [Function.comp_def]
  have m5 : x%3^6/3^5 = digit x 5 := Nat.mod_mul_right_div_self x (3^5) 3
  rw [Nat.mod_mod_of_dvd x (show 3^5 ∣ 3^6 by decide),m5]
  apply congrArg (Prod.mk _)
  unfold on
  split <;> split <;> split <;> split <;> decide


open CrossBridge
def tail6 (i j k : Col) (x : Nat) := turn i j k x % 3^6
def tail5 (i j k l : Col) (x : Nat) := turn4 i j k l x % 3^5
def take3 (cs : List Nat) (i j k : Col) (a b c : Nat) :=
  cs.map (fun x => (tail6 i j k x,2+tally i j k a b c x))
def take4 (cs : List Nat) (i j k l : Col) (a b c d : Nat) :=
  cs.map (fun x => (tail5 i j k l x,1+increment (tally i j k a b c) l d x))

theorem project3 (good : Good 9 cs) (cov : Covers 9 4 cs)
    (ij : i≠j) (ki : k≠i) (kj : k≠j) (ha : a<3) (hb : b<3) (hc : c<3) :
    mixedCover 6 (take3 cs i j k a b c) := by
  have q : mixedCover 6 (aux6 (cs.map (turn i j k)) a b c) :=
    cover_trim (cover_trim (cover_trim (cover_uniform (turn_cover good cov i j k)) a ha) b hb) c hc
  have e : take3 cs i j k a b c=aux6 (cs.map (turn i j k)) a b c := by
    rw [aux6repr (turn_good _ _ _ _),List.map_map]
    apply List.map_inj_left.mpr
    intro x _
    have u := turn_ids ij ki kj x
    simp only [Function.comp_def,tail6,tally,on,u.1,u.2.1,u.2.2,Nat.add_assoc]
  rwa [e]

theorem project4 (good : Good 9 cs) (cov : Covers 9 4 cs)
    (ij : i≠j) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (lk : l≠k)
    (ha : a<3) (hb : b<3) (hc : c<3) (hd : d<3) :
    mixedCover 5 (take4 cs i j k l a b c d) := by
  have q : mixedCover 5 (aux5 (cs.map (turn4 i j k l)) a b c d) :=
    cover_trim (cover_trim (cover_trim (cover_trim
      (cover_uniform (turn4_cover good cov i j k l)) a ha) b hb) c hc) d hd
  have hg : Good 9 (cs.map (turn4 i j k l)) := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx;exact renamed_bound _ _
  have e : take4 cs i j k l a b c d=aux5 (cs.map (turn4 i j k l)) a b c d := by
    rw [aux5repr hg,List.map_map]
    apply List.map_inj_left.mpr
    intro x _
    have u := turn4_ids ij ki kj li lj lk x
    simp only [Function.comp_def,tail5,tally,increment,on,u.1,u.2.1,u.2.2.1,u.2.2.2,Nat.add_assoc]
  rwa [e]

theorem proper3 : Proper 6 (take3 cs i j k a b c) := by
  intro t mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ (by decide : 0 < 3^6)
theorem proper4 : Proper 5 (take4 cs i j k l a b c d) := by
  intro t mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ (by decide : 0 < 3^5)

theorem atMostOne (good : Good 9 cs) (cov : Covers 9 4 cs)
    (ij : i≠j) (ki : k≠i) (kj : k≠j) (ha : a<3) (hb : b<3) (hc : c<3)
    (one : ∀ x ∈ cs, tally i j k a b c x ≤ 1) :
    Covers 6 2 (cs.map (tail6 i j k)) := by
  intro x hx
  obtain ⟨p,hp,dist⟩ := project3 good cov ij ki kj ha hb hc x hx
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp hp
  have t := one _ m
  dsimp only at dist
  exact ⟨_,List.mem_map_of_mem m,by omega⟩

theorem r50_consequence (lower16 : LowerBound 6 2 16) (good : Good 9 cs) (cov : Covers 9 4 cs)
    (len : cs.length ≤ 15) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3) : 0 < twice cs i j k a b c := by
  by_cases p : 0 < twice cs i j k a b c
  · exact p
  have no : ∀ x ∈ cs, tally i j k a b c x ≤ 1 := by
    intro x m
    unfold twice at p
    have u := disjoint_imp (show overlap cs i j a b=0 by omega) x m
    have v := disjoint_imp (show overlap cs i k a c=0 by omega) x m
    have w := disjoint_imp (show overlap cs j k b c=0 by omega) x m
    unfold tally on
    split <;> split <;> split <;> omega
  have g : Good 6 (cs.map (tail6 i j k)) := by
    intro x m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.mod_lt _ (by decide : 0 < 3^6)
  have u := lower16 _ g (atMostOne good cov ij ki kj ha hb hc no)
  rw [List.length_map] at u
  omega
#print axioms project3
#print axioms project4
#print axioms r50_consequence
end K3.Ordered
