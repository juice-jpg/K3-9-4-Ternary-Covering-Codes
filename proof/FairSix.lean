import FairEight
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
namespace Six
open One (upper same other drop)
theorem flipbook (g:Good 6 M) (d:Nat) :
    (same M d).length=total M (qty 5 d) ∧
    (same M d).length+(other M d).length=M.length:=by
  obtain ⟨l,r⟩:=One.hitOk M d
  refine ⟨l.trans ?_,r⟩
  apply total_eq;intro x m
  have b:x/3^5<3:=Nat.div_lt_of_lt_mul (show x<3^5*3 from g _ m)
  rw [qty,byPlace,Nat.mod_eq_of_lt b];rfl
theorem head (ha:a<3^6) : byPlace a 5=upper a:=by
  rw [byPlace,Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show a<3^5*3 from ha))];rfl
theorem edge (B:OldCut.Can [a,b] M U) (z:Zone 6 a b M U) (m:M.length=8) (u:U.length=3)
    (hd:d<3) (e:upper a≠d) (f:upper b≠d) (w:∃y∈U, upper y=d):
    (same M d).length=4 ∧ (other M d).length=4 ∧ (same U d).length=1 ∧ (other U d).length=2:=by
  have av:=B.high a (by simp);have bv:=B.high b (by simp)
  have ea:byPlace a 5≠d:=by rwa [head av]
  have eb:byPlace b 5≠d:=by rwa [head bv]
  obtain ⟨l,p⟩:=z.extra 5 (by decide) d hd ea eb
  obtain ⟨v,r⟩:=flipbook B.mid d
  obtain ⟨q,t⟩:=flipbook B.low d
  obtain ⟨y,yu,yv⟩:=w
  have h:=term_le_total yu (qty 5 d)
  rw [qty,head (B.low _ yu),if_pos yv] at h
  have g:=One.append (One.append B.high B.mid) B.low
  have s:=One.bins g
  have X (i:Nat) (hi:i<3):4≤One.amount ([a,b]++M++U) i:=by
    rw [One.amount,←(One.hitOk _ i).1,(flipbook g _).1];exact z.full _ (by decide) _ hi
  have Y:=X 0 (by decide);have L:=X 1 (by decide);have R:=X 2 (by decide)
  have g5:One.amount ([a,b]++M++U) d≤5 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at s
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega)with e|e|e <;>rw [e]<;>omega
  rw [One.amount,←(One.hitOk _ d).1,(flipbook g _).1,total_append,total_append] at g5
  omega

theorem file (M:List Nat) (hi:i<5) (d j:Nat):
    total (same M d) (qty i j)+total (other M d) (qty i j)=total M (qty i j):=by
  induction M with
  | nil =>rfl
  | cons x M ih=>
    have p:qty i j (drop x)=qty i j x:=by
      unfold qty;rw [show drop x=x%3^5 from rfl,One.lowPlace x hi]
    by_cases r:upper x=d <;> simp only [same,other] at * <;>
      simp [r,total_cons,p] <;> omega

theorem reduced (z:Zone 6 a b M U) (d:Nat):
    Zone 5 (drop a) (drop b) (same M d ++ (other M d++same U d)) (other U d):=by
  have p (x i:Nat) (hi:i<5):byPlace (drop x) i=byPlace x i:=One.lowPlace x hi
  constructor
  · intro i hi j hj
    have g:=z.full i (by omega) j hj
    have h (x:Nat):qty i j (drop x)=qty i j x:=by unfold qty;rw [p _ _ hi]
    simp only [total_append,total_cons,h] at g ⊢
    have y:=file M hi d j;have x:=file U hi d j;omega
  · intro i hi;rw [p _ _ hi,p _ _ hi];exact z.diff _ (by omega)
  intro i hi j hj ka kb
  rw [p _ _ hi] at ka kb
  have g:=z.extra i (by omega) j hj ka kb
  simp only [total_append] at g ⊢
  have y:=file M hi d j;have x:=file U hi d j;omega
end Six
namespace Six
open One (upper same other drop)
theorem chosen (v:x∈M) (h:upper x=d) : drop x∈same M d :=
 List.mem_map_of_mem (List.mem_filter.mpr ⟨v,by simp [h]⟩)
theorem missed (v:x∈M) (h:upper x≠d) : drop x∈other M d :=
 List.mem_map_of_mem (List.mem_filter.mpr ⟨v,by simp [h]⟩)
theorem smaller (B:OldCut.Can [a,b] M U) (hd:d<3) (l:upper a≠d) (r:upper b≠d):
    Thirteen.Loose ([drop a,drop b]++same M d) (other M d++same U d) (other U d):=by
  refine ⟨One.append ?_ (One.projected _ _), One.append (One.projected _ _) (One.projected _ _),One.projected _ _,?_⟩
  · intro x m;simp at m;rcases m with rfl|rfl <;>exact One.suffix _
  intro t ht
  have e (v:Nat):dist 6 v (dig 5 d t)=dist 5 (drop v) t+(if upper v=d then 0 else 1) := by
    rw [show 6=5+1 from rfl,dist,(dig_parts d ht).1,(dig_parts d ht).2];rfl
  rcases B.cover _ (dbnd (n:=5) hd ht) with ⟨y,m,g⟩|⟨x,m,g⟩|⟨x,m,g⟩
  · simp at m;rcases m with rfl|rfl
    · rw [e,if_neg l] at g;exact .inl ⟨_,List.mem_cons_self,by omega⟩
    · rw [e,if_neg r] at g;exact .inl ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by omega⟩
  · rw [e] at g;by_cases h:upper x=d
    · rw [if_pos h,Nat.add_zero] at g
      exact .inl ⟨_,List.mem_append.mpr (.inr (chosen m h)),g⟩
    · rw [if_neg h] at g
      exact .inr (.inl ⟨_,List.mem_append.mpr (.inl (missed m h)),by omega⟩)
  · rw [e] at g;by_cases h:upper x=d
    · rw [if_pos h,Nat.add_zero] at g
      exact .inr (.inl ⟨_,List.mem_append.mpr (.inr (chosen m h)),g⟩)
    · rw [if_neg h] at g
      exact .inr (.inr ⟨_,missed m h,by omega⟩)
theorem risk (B:OldCut.Can [a,b] M U) (z:Zone 6 a b M U) (m:M.length=8) (u:U.length=3)
    (hd:d<3) (e:upper a≠d) (f:upper b≠d) (w:∃y∈U, upper y=d): ∃v,Two.Risk v := by
  obtain ⟨g,h,j,k⟩:=edge B z m u hd e f w
  have s:=smaller B hd e f
  have t:=reduced z d
  obtain ⟨x,xs,p⟩:=OldTwelve.pickHead (xs:=same M d) (by omega)
  rw [p,List.length_cons] at g
  obtain ⟨y,ys,q⟩:=OldTwelve.pickHead (xs:=xs) (by omega)
  rw [q,List.length_cons] at g
  rw [p,q] at s t
  refine ⟨⟨drop a,drop b,x,y⟩,ys,other M d++same U d,other U d,by omega,by rw [List.length_append,h,j],k,s,?_⟩
  exact t
end Six
namespace Six
theorem sheltered (a0:a<3^6) (b0:b<3^6) (x0:x<3^6) (t0:t<3^6) (g:dist 6 x t≤1)
    (p:∀i<6,byPlace a i=byPlace x i ∨ byPlace b i=byPlace x i) :
    dist 6 a t≤3 ∨ dist 6 b t≤3:=by
  have h:dist 6 a t+dist 6 b t≤6+dist 6 x t:=by
    rw [One.metric _ _ a0 t0,One.metric _ _ b0 t0,One.metric _ _ x0 t0]
    change total (List.range 6) _ + total (List.range 6) _ ≤ total (List.range 6) (fun _=>1) + total (List.range 6) _
    rw [←total_add,←total_add]
    apply total_le;intro j m
    have e:=p _ (List.mem_range.mp m)
    unfold One.delta;split <;> split <;> split <;> omega
  omega
theorem outside (B:OldCut.Can [a,b] M U) (z:Zone 6 a b M U) (m:M.length=8) (u:U.length=3)
    (safe:¬∃v,Two.Risk v) (x0:x∈U) (hi:i<6):
    byPlace a i=byPlace x i ∨ byPlace b i=byPlace x i:=by
  obtain ⟨f,F,l⟩:=One.liftPlace (n:=5) (show i≤5 by omega)
  have a0:=B.high a (by simp)
  have b0:=B.high b (by simp)
  have g:=z.shift a0 b0 B.mid B.low F
  apply Classical.byContradiction;intro ne
  apply safe;apply risk (a:=f a) (b:=f b) (M:=M.map f) (U:=U.map f) (B.image F) g (by rwa [List.length_map]) (by rwa [List.length_map])
    (d:=byPlace x i) (Nat.mod_lt _ (by decide))
  · rw [One.upper,show f a/243=byPlace a i from l a a0]
    exact fun q=>ne (.inl q)
  · rw [One.upper,show f b/243=byPlace b i from l b b0]
    exact fun q=>ne (.inr q)
  exact ⟨f x,List.mem_map_of_mem x0,l x (B.low _ x0)⟩
theorem trim (B:OldCut.Can [a,b] M U) (z:Zone 6 a b M U) (m:M.length=8) (u:U.length=3)
    (safe:¬∃v,Two.Risk v):OldCut.Can [a,b] M []:=by
  refine ⟨B.high,B.mid,(fun _ e=>by cases e),?_⟩
  intro t ht
  rcases B.cover _ ht with l|r|⟨x,x0,g⟩
  · exact .inl l
  · exact .inr (.inl r)
  rcases sheltered (B.high a (by simp)) (B.high b (by simp)) (B.low _ x0) ht g
      (fun _ h=>outside B z m u safe x0 h) with p|p
  · exact .inl ⟨a,by simp,p⟩
  · exact .inl ⟨b,by simp,p⟩
end Six
end K3.Fair
