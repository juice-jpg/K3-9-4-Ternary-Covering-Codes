import TwelveMoment
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
open K3.Double
variable {cs : List Nat} {i j k : Col} {a b c x y : Nat}

structure Sparse (cs : List Nat) (i : Col) (a : Nat) : Prop where
  range : a<3
  size : group cs i a=3
theorem Sparse.bad (s : Sparse cs i a) : ¬Regular cs i := by
  intro r;have h:=r a s.range;rw [s.size] at h;omega

structure MixedRows (cs : List Nat) extends Context cs where
  regular : ∃ k, Regular cs k
theorem meet (B : Context cs) (U : Sparse cs i a) (V : Sparse cs j b) (ij : i≠j) :
    overlap cs i j a b=1 ∨ overlap cs i j a b=2 := by
  have q := eight B i j a b ij U.range V.range
  rw [U.size,V.size] at q
  have r := diff B ij U.range V.range U.size;omega

theorem pair2 (B : MixedRows cs) (U : Sparse cs i a) (V : Sparse cs j b) (ij : i≠j) :
    overlap cs i j a b=2 := by
  rcases meet B.toContext U V ij with h|h
  · obtain ⟨k,r⟩ := B.regular
    have ki : k≠i := by intro e;exact U.bad (e ▸ r)
    have kj : k≠j := by intro e;exact V.bad (e ▸ r)
    obtain ⟨p,_,only⟩ := oneCell h
    have f : ∃ c<3, digit p k≠c := by
      by_cases e : digit p k=0
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨0,by decide,e⟩
    obtain ⟨c,hc,ne⟩ := f
    have none : NoTriple cs i j k a b c := by
      intro z m
      by_cases u : digit z i=a
      · by_cases v : digit z j=b
        · rw [only z m u v];exact .inr (.inr ne)
        · exact .inr (.inl v)
      · exact .inl u
    have three : twice cs i j k a b c=3 := by
      rw [twice,h,cross3 B.toContext r ki.symm U.range hc U.size,
          cross3 B.toContext r kj.symm V.range hc V.size]
    have q := triple B.toContext ij ki kj U.range V.range hc none (by omega)
    rw [three,U.size,V.size,r c hc] at q
    change 11≤10 at q
    omega
  · exact h

theorem oneOutside (B : MixedRows cs) (U : Sparse cs i a) (V : Sparse cs j b) (ij : i≠j) :
    (avoid cs i j a b).length=1 := by
  have r:=avoidLen cs i j a b
  rw [pair2 B U V ij,U.size] at r;omega

theorem insideUnique (B : MixedRows cs) (U : Sparse cs i a) (r : Regular cs k)
    (mx : x∈cs) (my : y∈cs) (ux : digit x i=a) (uy : digit y i=a)
    (e : digit x k=digit y k) : x=y := by
  have ne : i≠k := by intro h;exact U.bad (h.symm ▸ r)
  have h := cross3 B.toContext r ne U.range (b:=digit y k) (Nat.mod_lt _ (by decide)) U.size
  obtain ⟨p,_,only⟩ := oneCell h
  exact (only x mx ux e).trans (only y my uy rfl).symm

theorem exchange (B : MixedRows cs) (U : Sparse cs i a) (V : Sparse cs j b) (ij : i≠j)
    (mx : x∈avoid cs i j a b) (my : y∈avoid cs j i b a) (r : Regular cs k) :
    digit x k=digit y k := by
  obtain ⟨hx,ix,jx⟩ := inA.mp mx
  obtain ⟨hy,jy,iy⟩ := inA.mp my
  have ne : j≠k := by intro h;exact V.bad (h.symm ▸ r)
  obtain ⟨p,⟨m,mp,h⟩,_⟩ := oneCell
    (cross3 B.toContext r ne V.range (b:=digit x k) (Nat.mod_lt _ (by decide)) V.size)
  have no : digit p i≠a := by
    intro t
    have q := insideUnique B U r m hx t ix h
    rw [q] at mp;exact jx mp
  obtain ⟨z,_,only⟩ := oneItem (oneOutside B V U ij.symm)
  have eq := (only p (inA.mpr ⟨m,mp,no⟩)).trans (only y my).symm
  rw [eq] at h;exact h.symm

theorem outsideAll (B : MixedRows cs) (U : Sparse cs i a) (V : Sparse cs j b)
    (W : Sparse cs k c) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (mx : x∈avoid cs i j a b) : digit x k≠c := by
  obtain ⟨y,ym,_⟩ := oneItem (oneOutside B V U ij.symm)
  obtain ⟨r,reg⟩ := B.regular
  have same := exchange B U V ij mx ym reg
  obtain ⟨hx,ix,jx⟩ := inA.mp mx
  obtain ⟨hy,jy,iy⟩ := inA.mp ym
  intro xk
  have yk : digit y k≠c := by
    intro t
    have e := insideUnique B W reg hx hy xk t same
    rw [e] at jx;exact jx jy
  obtain ⟨z,zm,_⟩ := oneItem (oneOutside B U W ik)
  obtain ⟨hz,iz,kz⟩ := inA.mp zm
  by_cases zj : digit z j=b
  · obtain ⟨p,_,one⟩ := oneItem (oneOutside B V W jk)
    have e := (one z (inA.mpr ⟨hz,zj,kz⟩)).trans (one y (inA.mpr ⟨hy,jy,yk⟩)).symm
    rw [e] at iz;exact iy iz
  · obtain ⟨p,_,one⟩ := oneItem (oneOutside B U V ij)
    have e := (one z (inA.mpr ⟨hz,iz,zj⟩)).trans (one x mx).symm
    rw [e] at kz;exact kz xk
#print axioms outsideAll
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Double
variable {cs : List Nat}

noncomputable def shortCols (cs : List Nat) : List Col := by
  classical
  exact cols.filter (fun i => decide (¬Regular cs i))
noncomputable def longCols (cs : List Nat) : List Col := by
  classical
  exact cols.filter (fun i => !(decide (¬Regular cs i)))
theorem inS {i : Col} : i∈shortCols cs ↔ ¬Regular cs i := by
  classical
  simp [shortCols,allCols]
theorem inR {i : Col} : i∈longCols cs ↔ Regular cs i := by
  classical
  simp [longCols,allCols]
theorem shortN (cs : List Nat) : (shortCols cs).Nodup :=
  colsUnique.sublist List.filter_sublist
theorem longN (cs : List Nat) : (longCols cs).Nodup :=
  colsUnique.sublist List.filter_sublist
theorem partition (cs : List Nat) : (shortCols cs).length+(longCols cs).length=9 := by
  classical
  exact (split (fun i => decide (¬Regular cs i)) cols).trans cSize

theorem functions {α : Type} (p : α → Nat → Prop) (existsAll : ∀ i, ∃x,p i x) :
    ∃ f : α → Nat, ∀ i, p i (f i) :=
  ⟨fun i => Classical.choose (existsAll i),fun i => Classical.choose_spec (existsAll i)⟩

theorem shortChoice (B : Context cs) :
    ∃ f : Col → Nat, ∀ i, i∈shortCols cs → Sparse cs i (f i) := by
  apply functions (fun i a => i∈shortCols cs → Sparse cs i a)
  intro i
  by_cases h : i∈shortCols cs
  · obtain ⟨a,ha,ga⟩ := irregular B (inS.mp h)
    exact ⟨a,fun _ => ⟨ha,ga⟩⟩
  · exact ⟨0,fun m => False.elim (h m)⟩

theorem selectPrivate (B : MixedRows cs) (f : Col → Nat)
    (S : ∀ i, i∈shortCols cs → Sparse cs i (f i)) :
    ∃ p : Col → Nat, ∀ i, i∈shortCols cs → p i∈cs ∧ digit (p i) i=f i ∧
      ∀ j∈shortCols cs, i≠j → digit (p i) j≠f j := by
  obtain ⟨u,v,uv,h,g⟩ := twoShort B.toContext
  apply functions (fun i x => i∈shortCols cs → x∈cs ∧ digit x i=f i ∧
      ∀ j∈shortCols cs, i≠j → digit x j≠f j)
  intro i
  by_cases hi : i∈shortCols cs
  · have any : ∃ j∈shortCols cs, i≠j := by
      by_cases e : i=u
      · exact ⟨v,inS.mpr g,e.symm ▸ uv⟩
      · exact ⟨u,inS.mpr h,e⟩
    obtain ⟨j,hj,ij⟩ := any
    obtain ⟨x,m,_⟩ := oneItem (oneOutside B (S i hi) (S j hj) ij)
    obtain ⟨xcs,xi,xj⟩ := inA.mp m
    refine ⟨x,fun _ => ⟨xcs,xi,?_⟩⟩
    intro k hk ik
    by_cases e : j=k
    · subst k;exact xj
    exact outsideAll B (S i hi) (S j hj) (S k hk) ij ik e m
  · exact ⟨0,fun m => False.elim (hi m)⟩

theorem someMem {α : Type} {xs : List α} (pos : 0<xs.length) : ∃ x, x∈xs := by
  cases xs with
  | nil => simp at pos
  | cons x xs => exact ⟨x,List.mem_cons_self⟩

theorem onlyOne {α : Type} {xs : List α} (nd : xs.Nodup) (g : α → Nat)
    (le : ∀ i∈xs,g i≤1)
    (single : ∀ i∈xs, ∀ j∈xs,0<g i → 0<g j → i=j) : total xs g≤1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    have ui := le i List.mem_cons_self
    have tail := ih d (fun j m => le j (List.mem_cons_of_mem _ m))
      (fun j m k n => single j (List.mem_cons_of_mem _ m) k (List.mem_cons_of_mem _ n))
    change g i + total xs g≤1
    by_cases h : 0<g i
    · have t : total xs g=0 := by
        rw [total_eq xs _ (fun _ => 0) (by
          intro j m
          by_cases l : 0<g j
          · have r := single i List.mem_cons_self j (List.mem_cons_of_mem _ m) h l
            exact False.elim (no (r.symm ▸ m))
          change g j=0;omega),total_const,Nat.mul_zero]
      omega
    · omega
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Double
variable {cs : List Nat} {x y z : Nat}

theorem noThree {xs : List Nat} (cap : xs.length≤2)
    (mx : x∈xs) (my : y∈xs) (mz : z∈xs) (xy : x≠y) (xz : x≠z) (yz : y≠z) : False := by
  have t := size_of_sub (xs:=[x,y,z]) (ys:=xs) (by simp [xy,xz,yz]) (by
    intro w h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> assumption)
  change 3≤_ at t
  omega

theorem sameBound (B : Context cs) (mx : x∈cs) (my : y∈cs) (xy : x≠y)
    (same : ∀ i∈longCols cs, digit x i=digit y i) :
    (longCols cs).length≤5 := by
  let ls := longCols cs
  let n := ls.length
  have nz : 0<n ∨ n=0 := by omega
  rcases nz with pos|z0
  case inr => change n≤5;omega
  have mass : total cs (fun z => agreements ls x z) = n*4 := by
    simp only [agreements]
    rw [total_swap cs ls (fun z i => on z i (digit x i))]
    rw [total_eq ls _ (fun _ => 4) (by
      intro i mi;exact inR.mp mi (digit x i) (Nat.mod_lt _ (by decide))),total_const]
  have cap1 (z : Nat) (mz : z∈cs) (xz : x≠z) (yz : y≠z) : agreements ls x z≤1 := by
    apply onlyOne (longN cs)
    · intro i _; simp only [on];split <;> decide
    intro i mi j mj zi zj
    by_cases ij : i=j
    · exact ij
    have a : digit z i=digit x i := by unfold on at zi; split at zi <;> omega
    have b : digit z j=digit x j := by unfold on at zj; split at zj <;> omega
    have s : (fiber (fiber cs i (digit x i)) j (digit x j)).length≤2 := by
      rw [fiber_group,fiber_pair]
      exact regCap B (inR.mp mi) (inR.mp mj) ij (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    exact False.elim (noThree s (shared.mpr ⟨mx,rfl,rfl⟩)
      (shared.mpr ⟨my,(same i mi).symm,(same j mj).symm⟩) (shared.mpr ⟨mz,a,b⟩) xy xz yz)
  have s : total cs (fun z => agreements ls x z) ≤
      total cs (fun z => 1+(if x=z then n-1 else 0)+(if y=z then n-1 else 0)) := by
    apply total_le;intro z mz
    have r : agreements ls x z≤n := by
      have h := total_le ls (fun i => on z i (digit x i)) (fun _ => 1) (by
        intro i _; simp only [on];split <;> decide)
      rw [total_const,Nat.mul_one] at h;exact h
    by_cases e : x=z
    · rw [if_pos e];omega
    by_cases f : y=z
    · rw [if_pos f];omega
    have b := cap1 z mz e f;omega
  rw [mass,total_add,total_add,total_const,B.len,Rich.atOne cs B.unique mx,
    Rich.atOne cs B.unique my] at s
  change n≤5;omega

theorem notMixed (B : MixedRows cs) : False := by
  obtain ⟨f,S⟩ := shortChoice B.toContext
  obtain ⟨p,M⟩ := selectPrivate B f S
  obtain ⟨i,j,ij,si,sj⟩ := twoShort B.toContext
  have mi := inS.mpr si
  have mj := inS.mpr sj
  have inj : ∀ i∈shortCols cs, ∀ j∈shortCols cs,p i=p j →i=j := by
    intro r mr t mt e
    by_cases d : r=t
    · exact d
    have w := (M r mr).2.2 t mt d
    rw [e] at w
    exact False.elim (w (M t mt).2.1)
  have same (r : Col) (mr : r∈shortCols cs) (k : Col) (reg : Regular cs k) :
      digit (p r) k=digit (p i) k := by
    by_cases ri : r=i
    · rw [ri]
    obtain ⟨er,ar,br⟩ := M r mr
    obtain ⟨ei,ai,bi⟩ := M i mi
    exact exchange B (S r mr) (S i mi) ri (inA.mpr ⟨er,ar,br i mi ri⟩)
      (inA.mpr ⟨ei,ai,bi r mr (Ne.symm ri)⟩) reg
  obtain ⟨k,reg⟩ := B.regular
  have n := inject (vs:=fiber cs k (digit (p i) k)) p (shortN cs)
    (fun r mr => inF.mpr ⟨(M r mr).1,same r mr k reg⟩) inj
  rw [fiber_group,reg (digit (p i) k) (Nat.mod_lt _ (by decide))] at n
  have q := partition cs
  have low : (longCols cs).length≤5 := sameBound B.toContext (M j mj).1 (M i mi).1
      (fun e => ij (inj j mj i mi e).symm) (fun t mt => same j mj t (inR.mp mt))
  obtain ⟨l,ml⟩ := someMem (xs:=(longCols cs).erase k) (by
    rw [List.length_erase_of_mem (inR.mpr reg)];omega)
  have kl : k≠l := by intro e; subst l; exact (longN cs).not_mem_erase ml
  have regl := inR.mp (List.mem_of_mem_erase ml)
  have h := inject (vs:=fiber (fiber cs k (digit (p i) k)) l (digit (p i) l)) p (shortN cs)
    (fun r mr => shared.mpr ⟨(M r mr).1,same r mr k reg,same r mr l regl⟩) inj
  rw [fiber_group,fiber_pair] at h
  have h2 := regCap B.toContext reg regl kl (a:=digit (p i) k) (b:=digit (p i) l)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  omega
#print axioms notMixed
end K3.OldTwelve
