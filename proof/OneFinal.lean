import OneQuota
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.One
set_option maxHeartbeats 16000000
open K3.OldPacket K3.OldSheet K3.OldSixBill
variable {h u x y a i n r s k : Nat} {M : List Nat} {f:Nat→Nat} {q:Quad}
def each (g:Nat→Nat→Nat) (x:Nat) := total (List.range 6) (fun i=>g i (byPlace x i))
def due (g:Nat→Nat→Nat) := total (List.range 6) (fun i=>g i 0+g i 1+g i 2)
theorem earned (B:Unit h u M) (hi:i<6) (g:Nat→Nat) :
   total (seats h u M) (fun x=>g (byPlace x i)) = 5*(g 0+g 1+g 2) := by
  let tax:=fun j x=> (if byPlace x i=j then 1 else 0)*g j
  have pay (j:Nat) (hj:j<3) : total (seats h u M) (tax j)=5*g j := by
    rw [←quota B hi hj];exact total_mul _ _ _
  rw [Nat.mul_add,Nat.mul_add,←pay _ (by decide:0<3),←pay _ (by decide:1<3),←pay _ (by decide:2<3),
      ←total_add,←total_add]
  apply total_eq;intro x _
  have j:byPlace x i<3:=Nat.mod_lt _ (by decide)
  rcases (show byPlace x i=0 ∨ byPlace x i=1 ∨ byPlace x i=2 by omega) with p|p|p <;> simp [tax,p]
theorem aggregate (B:Unit h u M) (g:Nat→Nat→Nat) :
    total (seats h u M) (each g)=5*due g := by
  unfold each due
  rw [total_swap _ _ (fun x i=>g i (byPlace x i)),←total_lmul]
  apply total_eq;intro i m
  exact earned B (List.mem_range.mp m) _
theorem budget (B:Unit h u M) (s:Nat) :
    3*duty s 6 h + duty s 6 u + total M (duty s 6)=5*load s 6 := by
  have e : total (seats h u M) (duty s 6)=5*load s 6 := by
    rw [show load s 6=due (T s) from rfl,←aggregate B]
    exact total_eq _ _ _ (fun x m=>dutyForm _ _ _ (B.all x m))
  simp only [seats,total_cons] at e;omega
def delta (h i j:Nat) := if byPlace h i=j then 0 else 1
theorem metric (h x:Nat) (hh:h<3^n) (hx:x<3^n) :
    dist n h x=total (List.range n) (fun j=>delta h j (byPlace x j)) := by
  induction n generalizing x h with
  | zero=>rfl
  | succ n ih=>
    have hi:h/3^n<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hh)
    have xi:x/3^n<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    rw [dist,ih _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (Nat.pow_pos (by decide))),
        List.range_succ,total_append,total_cons,total_nil,Nat.add_zero]
    congr 1
    · apply total_eq;intro j m;have g:=List.mem_range.mp m
      rw [delta,delta,lowPlace _ g,lowPlace _ g]
    · unfold delta byPlace;rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt xi]
theorem clock (B:Unit h u M) :
    dist 6 h u + total M (dist 6 h)=60 := by
  have b:due (delta h)=12:=by
    unfold due
    have g:total (List.range 6) (fun _=>2)=12:=by decide
    rw [←g];apply total_eq
    intro i _
    have w:byPlace h i<3:=Nat.mod_lt _ (by decide)
    rcases (show byPlace h i=0 ∨ byPlace h i=1 ∨ byPlace h i=2 by omega) with p|p|p <;> simp [delta,p]
  have g:total (seats h u M) (dist 6 h)=5*due (delta h):=by
    rw [←aggregate B];exact total_eq _ _ _ (fun x m=>metric _ _ B.high (B.all x m))
  rw [b] at g;simp only [seats,total_cons,OldTwelve.Rich.same,Nat.zero_add] at g
  exact g
theorem near (B:Unit h u M) (e:dist 6 h u=6) : ∃ y∈M, dist 6 h y≤4 := by
  apply Classical.byContradiction;intro ne
  have v:total M (fun _=>5)≤total M (dist 6 h) := by
    apply total_le;intro y my
    have t:¬dist 6 h y≤4:=fun w=>ne ⟨y,my,w⟩
    omega
  have c:=clock B;rw [total_const,B.len] at v;omega


theorem billable (B:Unit h u M) (hk:bounded k 511) :
    bill 6 k ≤ income 6 k 0 h 3 + income 6 k 0 u 1 + total M (fun x=>income 6 k 0 x 2) := by
  let gain:=fun r x t=>if dist 6 x t≤r then cost 6 k 0 t else 0
  unfold income
  rw [←OldPacket.budget hk (by decide:6≤6),total_swap M _ (gain 2),←total_add,←total_add]
  apply total_le;intro t mt
  rcases B.cover t (List.mem_range.mp mt) with d|d|⟨y,m,d⟩
  · rw [if_pos d];omega
  · rw [if_pos d];omega
  · have e:=term_le_total m (fun y=>gain 2 y t)
    rw [show gain 2 y t=cost 6 k 0 t from if_pos d] at e;omega

def chosen (q:Quad) (M:List Nat) : List Nat :=
  if dist 6 q.a q.b=6 then q.c::M else M
structure Risk (q:Quad) : Prop where
  shape:eligible q
  good: GoodQ (3^6) q
  shell:∃ M,Unit q.a q.b (chosen q M)

theorem savings (B:Risk q) (receipt:pay q k s=true) : False := by
  obtain ⟨M,F⟩:=B.shell
  simp only [pay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at receipt
  obtain ⟨⟨w,l⟩,gap⟩:=receipt
  have hk:=clean (n:=5^6) (p:=511) w (by decide)
  have u:=budget F s
  have v:=billable F hk
  have a:=reach hk (by decide:6≤6) F.high 3
  have b:=reach hk (by decide:6≤6) F.low 1
  have c:=reach hk (by decide:6≤6) B.good.2.2.1 2
  have g:Good 6 M:=by
    intro x m;apply F.good;unfold chosen
    split
    · exact List.mem_cons_of_mem _ m
    · exact m
  have t:total M (fun y=>income 6 k 0 y 2)≤total M (duty s 6):=
    total_le _ _ _ (fun _ m=>coverTax hk (by decide:6≤6) l (g _ m))
  by_cases e:dist 6 q.a q.b=6
  · simp only [chosen,extra,e,↓reduceIte,total_cons] at u v gap;omega
  · simp only [chosen,extra,e,↓reduceIte] at u v gap;omega

theorem Risk.image (B:Risk q) (I:Iso 6 f) : Risk (q.app f) := by
  obtain ⟨ha,hb,hc,hd⟩:=B.good
  obtain ⟨e,d⟩:=B.shape
  obtain ⟨M,F⟩:=B.shell
  have b:=I.dists _ _ ha hb;have c:=I.dists _ _ ha hc
  refine ⟨⟨congrArg f e,?_⟩,⟨I.valid _ ha,I.valid _ hb,I.valid _ hc,I.valid _ hd⟩,M.map f,?_⟩
  · simp only [Quad.app,b,c]
    rcases d with ⟨l,g⟩|r
    · exact .inl ⟨l,congrArg f g⟩
    · exact .inr r
  have v:=F.map I
  simp only [Quad.app,chosen,b] at v ⊢
  split at v <;> rename_i g <;> simpa only [g,↓reduceIte,List.map_cons] using v

theorem detect (B:Unit h u M) : ∃ q, Risk q := by
  have h1:=B.high;have h2:=B.low
  by_cases e:dist 6 h u=6
  · obtain ⟨z,m,d⟩:=near B e
    refine ⟨⟨h,u,z,h⟩,⟨rfl,Or.inr ⟨e,d⟩⟩,⟨h1,h2,B.good _ m,h1⟩,M.erase z,?_⟩
    have p:=List.perm_cons_erase m
    simp only [chosen,e,↓reduceIte]
    refine ⟨h1,h2,fun _ g=>B.good _ (p.mem_iff.mpr g),p.length_eq.symm.trans B.len,?_⟩
    intro t ht
    rcases B.cover _ ht with l|l|⟨x,m,d⟩
    · exact .inl l
    · exact .inr (.inl l)
    · exact .inr (.inr ⟨x,p.mem_iff.mp m,d⟩)
  · have d:=OldEleven.bound 6 h u
    refine ⟨⟨h,u,h,h⟩,⟨rfl,Or.inl ⟨by change dist 6 h u<6;omega,rfl⟩⟩,⟨h1,h2,h1,h1⟩,M,?_⟩
    simpa only [chosen,e,↓reduceIte] using B

theorem excluded (B:Risk q) : False := by
  obtain ⟨xs,len,ok,p⟩:=pack B.good
  obtain ⟨m,f,I,t⟩:=convert ok
  rw [len] at I
  rw [p] at t
  have b:=B.image I
  rw [t] at b
  have s:=OldSixBill.thin m b.shape.1
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk OldSixBill.audit s l
  rw [List.append_nil] at g
  obtain ⟨j,J,w⟩:=permute g (paletteOK m)
  rw [l] at J
  have live:=b.image J;rw [w] at live
  rw [OldSixBill.run,if_pos live.shape] at r
  exact savings live r

theorem Q1 (B:Unit h u M) : False := by
  obtain ⟨q,b⟩:=detect B
  exact excluded b
#print axioms Q1
#check Q1

end K3.One
