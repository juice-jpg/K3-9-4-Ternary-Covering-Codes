import TwelveFamily
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve.Family
variable (A : Family) {i j k : Col}

theorem upper (i : Col) : (A.hi i).length≤4 := by
  let js := A.hi i
  obtain ⟨m,M⟩ := choices js (fun j x => x∈A.g i ∧ x∉A.g j)
    (fun _ mj => A.apart (A.big.mp mj).1)
  obtain ⟨e,E⟩ := choices js (fun j x => x∈A.g j ∧ x∈A.t i)
    (fun j mj => A.into j i (A.big.mp mj).1.symm)
  have outside (j : Col) (mj : j∈js) (x : Nat) (mx : x∈A.g j) (ni : x∉A.g i) :
      x=e j := by
    obtain ⟨j1,j2⟩ := E j mj
    exact uniqueGap (Nat.le_of_eq (A.len j)) (A.big.mp mj).2.flip mx ni j1 (fun h => A.dis i _ h j2)
  have missing (j : Col) (mj : j∈js) (x : Nat) (mx : x∈A.g i) (nj : x∉A.g j) :
      x=m j := uniqueGap (Nat.le_of_eq (A.len i)) (A.big.mp mj).2 mx nj (M j mj).1 (M j mj).2
  have localEq (j : Col) (mj : j∈js) (k : Col) (mk : k∈js) :
      m j=m k ∨ e j=e k := by
    by_cases jk : j=k
    · rw [jk];exact .inl rfl
    by_cases h : e j=e k
    · exact .inr h
    have sub (x : Nat) (xj : x∈A.g j) (xk : x∈A.g k) : x∈A.g i := by
      apply Classical.byContradiction;intro ni
      exact h ((outside j mj x xj ni).symm.trans (outside k mk x xk ni))
    have tiny (r : Col) (mr : r∈js) : ¬Two (A.g r) (A.t i) := by
      rintro ⟨x,y,xr,xt,yr,yt,ne⟩
      have ex := outside r mr x xr (fun u => A.dis i x u xt)
      have ey := outside r mr y yr (fun u => A.dis i y u yt)
      exact ne (ex.trans ey.symm)
    have two : Two (A.g j) (A.g k) := by
      rcases A.sid j k i jk (A.big.mp mj).1 (A.big.mp mk).1 with ⟨x,xj,xk,xt⟩|z|z|z
      · exact False.elim (A.dis i x (sub x xj xk) xt)
      · exact z
      · exact False.elim (tiny j mj z)
      · exact False.elim (tiny k mk z)
    exact .inl (Classical.byContradiction (fun ne => noTwoGaps (Nat.le_of_eq (A.len i)) two
      (M j mj).1 (M k mk).1 ne (M j mj).2 (M k mk).2 sub))
  have both (j : Col) (mj : j∈js) (k : Col) (mk : k∈js)
      (em : m j=m k) (ee : e j=e k) : j=k := by
    apply A.unique
    intro x xj
    by_cases xi : x∈A.g i
    · apply Classical.byContradiction;intro xk
      have w := (missing k mk x xi xk).trans em.symm
      exact (M j mj).2 (w ▸ xj)
    · rw [outside j mj x xj xi,ee];exact (E k mk).1
  rcases axes m e localEq with u|u
  · exact Nat.le_trans (inject e (A.hiN i) (vs:=A.t i) (fun j h => (E j h).2)
      (fun j mj k mk eq => both j mj k mk (u j mj k mk) eq)) (A.cap i)
  · have n := inject m (A.hiN i) (vs:=A.g i) (fun j h => (M j h).1)
      (fun j mj k mk eq => both j mj k mk eq (u j mj k mk))
    rw [A.len i] at n;omega

theorem lower (i : Col) : 4≤(A.lo i).length := by
  have x:=A.upper i;have y:=A.degree i;omega
#print axioms lower
end K3.OldTwelve.Family

namespace K3.OldTwelve.Family
variable (A : Family) {i j k : Col}

theorem quota (i : Col) : ∃ p, p∈A.g i ∧ ∀ j∈A.lo i, p∈A.g j := by
  let js := A.lo i
  obtain ⟨p,P⟩ := choices js (fun j x => x∈A.g i ∧ x∈A.g j)
    (fun j m => A.meets i j (A.small.mp m).1)
  let out : Col → Nat → Prop := fun j x => x∈A.g j ∧ x∉A.g i
  have hit (j : Col) (mj : j∈js) (x : Nat) (xi : x∈A.g i) (xj : x∈A.g j) : x=p j :=
    uniqueHit (A.small.mp mj).2 xi xj (P j mj).1 (P j mj).2
  have same (j : Col) (mj : j∈js) (k : Col)
      (two : Two (A.g j) (A.g k)) (ind : ∀ x∈A.g j, x∈A.g k → x∉A.g i) :
      ∀ x, out j x → out k x := by
    have t : Two ((A.g j).erase (p j)) (A.g k) := by
      obtain ⟨a,b,aj,ak,bj,bk,n⟩ := two
      have ax : a≠p j := fun e => ind a aj ak (e.symm ▸ (P j mj).1)
      have bx : b≠p j := fun e => ind b bj bk (e.symm ▸ (P j mj).1)
      exact ⟨a,b,(List.mem_erase_of_ne ax).mpr aj,ak,(List.mem_erase_of_ne bx).mpr bj,bk,n⟩
    intro x h
    have ne : x≠p j := fun e => h.2 (e.symm ▸ (P j mj).1)
    refine ⟨twoFill t ?_ ((List.mem_erase_of_ne ne).mpr h.1),h.2⟩
    rw [List.length_erase_of_mem (P j mj).2,A.len j];decide
  have axesLocal (j : Col) (mj : j∈js) (k : Col) (mk : k∈js) :
      p j=p k ∨ out j=out k := by
    by_cases eq : p j=p k
    · exact .inl eq
    have jk : j≠k := by intro h;subst k;contradiction
    obtain ⟨ij,sj⟩ := A.small.mp mj
    obtain ⟨ik,sk⟩ := A.small.mp mk
    have ind (x : Nat) (xj : x∈A.g j) (xk : x∈A.g k) (xi : x∈A.g i) : False :=
      eq ((hit j mj x xi xj).symm.trans (hit k mk x xi xk))
    have h : Two (A.g j) (A.g k) := by
      rcases A.tri i j k ij ik.symm jk.symm with ⟨x,xi,xj,xk⟩|u|u|u
      · exact False.elim (ind x xj xk xi)
      · exact False.elim (sj u)
      · exact False.elim (sk u)
      · exact u
    exact .inr (funext fun x => propext ⟨same j mj k h ind x,
        same k mk j h.flip (fun y a b => ind y b a) x⟩)
  rcases axes p out axesLocal with h|h
  · obtain ⟨j,mj⟩ := someMem (xs:=js) (Nat.lt_of_lt_of_le (by decide) (A.lower i))
    exact ⟨p j,(P j mj).1,fun k mk => (h j mj k mk).symm ▸ (P k mk).2⟩
  · have inj (j : Col) (mj : j∈js) (k : Col) (mk : k∈js) (e : p j=p k) : j=k := by
      apply A.unique
      intro x xj
      by_cases xi : x∈A.g i
      · rw [hit j mj x xi xj,e];exact (P k mk).2
      · have u : out j x := ⟨xj,xi⟩
        rw [h j mj k mk] at u
        exact u.1
    have n := inject (vs:=A.g i) p (A.loN i) (fun j m => (P j m).1) inj
    rw [A.len i] at n
    have low := A.lower i;omega

theorem joinDistinct {u v : List Col} (h : u.Nodup) (b : v.Nodup)
    (dis : ∀ x∈u, x∉v) : (u++v).Nodup := by
  induction u with
  | nil => exact b
  | cons x xs ih =>
    obtain ⟨mx,d⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun m => (List.mem_append.mp m).elim mx (dis x List.mem_cons_self),
      ih d (fun y m => dis y (List.mem_cons_of_mem _ m))⟩

theorem intersect (ij : i≠j) (bad : j∉A.lo i) :
    ∃ k, k∈A.lo i ∧ k∈A.lo j := by
  apply Classical.byContradiction;intro none
  have disj : ∀ x∈A.lo i, x∉A.lo j := fun x m n => none ⟨x,m,n⟩
  have nd : (A.lo i++A.lo j).Nodup := by
    exact joinDistinct (A.loN i) (A.loN j) disj
  have mi : i∉A.lo j := fun p => bad (A.dual p)
  have small : ∀ x∈A.lo i ++ A.lo j, x∈(cols.erase i).erase j := by
    intro x h
    have z : i≠x ∧ j≠x := by
      rcases List.mem_append.mp h with u|u
      · exact ⟨(A.small.mp u).1,fun e => bad (e.symm ▸ u)⟩
      · exact ⟨fun e => mi (e.symm ▸ u),(A.small.mp u).1⟩
    exact (List.mem_erase_of_ne z.2.symm).mpr (outsideMem.mpr z.1)
  have n := inject (vs:=(cols.erase i).erase j) id nd small (fun _ _ _ _ e => e)
  rw [List.length_append,List.length_erase_of_mem (outsideMem.mpr ij),outsideL i] at n
  have a := A.lower i;have b := A.lower j;omega

theorem common : ∃ p, ∀ i, p∈A.g i := by
  obtain ⟨p,P⟩ := functions (fun i x => x∈A.g i ∧ ∀ j∈A.lo i, x∈A.g j) A.quota
  have adjacent (i j : Col) (m : j∈A.lo i) : p i=p j :=
    uniqueHit (A.small.mp m).2 (P i).1 ((P i).2 j m) ((P j).2 i (A.dual m)) (P j).1
  have all (i j : Col) : p i=p j := by
    by_cases e : i=j
    · rw [e]
    by_cases m : j∈A.lo i
    · exact adjacent i j m
    obtain ⟨k,u,w⟩ := A.intersect e m
    exact (adjacent i k u).trans (adjacent j k w).symm
  exact ⟨p 0,fun i => (all 0 i).symm ▸ (P i).1⟩
#print axioms common
end K3.OldTwelve.Family

namespace K3.OldTwelve.Family
variable (A : Family) {i j k : Col}

theorem anyDouble (p : Nat) (P : ∀ i,p∈A.g i) :
    ∃ i j, i≠j ∧ Two (A.g i) (A.g j) := by
  let js := cols.erase (0 : Col)
  obtain ⟨f,F⟩ := choices js (fun j x => x∈A.g j ∧ x∈A.t 0)
    (fun j mj => A.into j 0 (outsideMem.mp mj).symm)
  apply Classical.byContradiction
  intro none
  have inj (i : Col) (mi : i∈js) (j : Col) (mj : j∈js) (e : f i=f j) : i=j := by
    apply Classical.byContradiction;intro ne
    have ep : p≠f i := fun r => A.dis 0 p (P 0) (r.symm ▸ (F i mi).2)
    exact none ⟨i,j,ne,p,f i,P i,P j,(F i mi).1,e.symm ▸ (F j mj).1,ep⟩
  have n := inject (vs:=A.t 0) f (outsideN 0) (fun i m => (F i m).2) inj
  rw [outsideL] at n
  have u := A.cap 0;omega

include A in
theorem impossible : False := by
  obtain ⟨p,P⟩ := A.common
  obtain ⟨i,j,ij,h⟩ := A.anyDouble p P
  obtain ⟨f,fj,ft⟩ := A.into j i ij.symm
  have uniq (x : Nat) (xj : x∈A.g j) (xt : x∈A.t i) : x=f :=
    uniqueGap (Nat.le_of_eq (A.len j)) h.flip xj (fun m => A.dis i x m xt)
      fj (fun m => A.dis i f m ft)
  have nt : ¬Two (A.g j) (A.t i) := by
    rintro ⟨x,y,xj,xt,yj,yt,ne⟩
    exact ne ((uniq x xj xt).trans (uniq y yj yt).symm)
  let s := (A.t i).erase f
  have sl : s.length≤3 := by
    have n := A.cap i
    unfold s;rw [List.length_erase_of_mem ft];omega
  let js := A.lo j
  have noF (k : Col) (mk : k∈js) : f∉A.g k := by
    intro fk
    have e:=uniqueHit (A.small.mp mk).2 fj fk (P j) (P k)
    exact A.dis i p (P i) (e ▸ ft)
  have twiceS (k : Col) (mk : k∈js) : Two s (A.g k) := by
    apply twoErase _ (noF k mk)
    apply Two.flip
    obtain ⟨jk,tiny⟩ := A.small.mp mk
    have ik : i≠k := by intro e;subst k;exact tiny h.flip
    rcases A.sid j k i jk ij ik with ⟨x,xj,xk,xt⟩|n|n|n
    · exact False.elim (noF k mk (uniq x xj xt ▸ xk))
    · exact False.elim (tiny n)
    · exact False.elim (nt n)
    · exact n
  have outside (k r : Col) (mk : k∈js) (kr : k≠r) :
      ∃ x∈s, x∈A.g k ∧ x∉A.g r := by
    obtain ⟨x,m,n⟩ := A.apart kr
    have xp : x≠p := fun e => n (e.symm ▸ P r)
    have ps : p∉s := fun u => A.dis i p (P i) (List.mem_of_mem_erase u)
    have t := twoErase (twiceS k mk).flip ps
    have u : ((A.g k).erase p).length≤2 := by rw [List.length_erase_of_mem (P k),A.len];decide
    exact ⟨x,twoFill t u ((List.mem_erase_of_ne xp).mpr m),m,n⟩
  have missing (k : Col) (mk : k∈js) : ∃ x, x∈s ∧ x∉A.g k := by
    obtain ⟨r,mr⟩ := someMem (xs:=js.erase k) (by
      have l:=A.lower j
      rw [List.length_erase_of_mem mk];unfold js;omega)
    have rk : r≠k := by intro e;subst r;exact (A.loN j).not_mem_erase mr
    obtain ⟨x,ms,_,nk⟩ := outside r k (List.mem_of_mem_erase mr) rk
    exact ⟨x,ms,nk⟩
  obtain ⟨m,M⟩ := choices js (fun k x => x∈s ∧ x∉A.g k) missing
  have inj (k : Col) (mk : k∈js) (r : Col) (mr : r∈js) (eq : m k=m r) : k=r := by
    apply Classical.byContradiction;intro kr
    obtain ⟨x,ms,xk,nr⟩ := outside k r mk kr
    have same := uniqueGap sl (twiceS r mr) ms nr (M r mr).1 (M r mr).2
    exact (M k mk).2 ((same.trans eq.symm) ▸ xk)
  have upper := inject (vs:=s) m (A.loN j) (fun k mk => (M k mk).1) inj
  have lower := A.lower j
  omega
#print axioms impossible
end K3.OldTwelve.Family

namespace K3
theorem OldTwelve.noTwelve {cs : List Nat} (B : OldTwelve.Context cs) : False := by
  obtain ⟨fam⟩ := OldTwelve.getFamily B
  exact fam.impossible

theorem lower13 : LowerBound 9 4 13 := by
  apply lower_of_exact (m:=12) (by decide)
  intro cs good nd len cover
  exact OldTwelve.noTwelve ⟨good,cover,len,nd⟩
#print axioms OldTwelve.noTwelve
#print axioms lower13
end K3
#check K3.lower13
