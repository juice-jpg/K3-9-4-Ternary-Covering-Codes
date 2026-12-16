import OysterOrder
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def mass : Nat→Nat→Nat
 | 0,_=>0
 | k+1,x=>x%2+mass k (x/2)
theorem there (s:Col→Nat)(x:Nat)(A:List Col):
    mass A.length (mask s A x)=total A (fun i=>on x i (s i)):=by
  induction A with
  | nil=>rfl
  | cons i tail ih=>
    have g:=single s x i
    rw [mask,List.length_cons,mass,total_cons,
      show (on x i (s i)+2*mask s tail x)%2 = on x i (s i) by omega,
      show (on x i (s i)+2*mask s tail x)/2=mask s tail x by omega,ih]
def pos (z i:Nat):Nat:=if z.testBit i then 1 else 0
theorem read (s:Col→Nat)(x:Nat)(h:A[i]?=some I):pos (mask s A x) i=on x I (s I):=by
  induction A generalizing i with
  | nil=>simp at h
  | cons j A ih=>
    have g:=single s x j
    cases i with
    | zero=>
      change some j=some I at h
      have e:=Option.some.inj h;subst j
      rw [pos,mask,Nat.testBit_zero,show (on x I (s I)+2*mask s A x)%2=on x I (s I) by omega]
      unfold on;split <;> rfl
    | succ i=>
      change A[i]?=some I at h
      rw [pos,mask,Nat.testBit_succ,
        show (on x j (s j)+2*mask s A x)/2=mask s A x by omega]
      exact ih h
theorem occupancy (s:Col→Nat)(x:Nat)(a:A.Perm cols):mass 9 (mask s A x)=degree s x:=by
  have e:=there s x A
  rw [exact9 a,total_perm a] at e;exact e
theorem everywhere (A:List Col)(a:A.Perm cols)(i:Nat)(h:i<9):∃I,A[i]?=some I:=by
  have u:i<A.length:=by rwa [exact9 a]
  exact ⟨A[i],List.getElem?_eq_getElem u⟩
def Climb (i:Nat):List Nat→Prop
 | []=>True
 | x::vs=>pos x i≤pos x (i+1) ∧ (pos x i=pos x (i+1)→Climb i vs)
theorem frame (h:A[i]?=some I)(g:A[i+1]?=some J):∃P R,A=P++I::J::R:=by
  induction A generalizing i with
  | nil=>simp at h
  | cons j A ih=>
    cases i with
    | zero=>
      change some j=some I at h
      have r:=Option.some.inj h;subst j
      cases A with
      | nil=>simp at g
      | cons k A=>
        change some k=some J at g
        have r:=Option.some.inj g;subst k
        exact ⟨[],A,rfl⟩
    | succ i=>
      change A[i]?=some I at h
      change A[i+1]?=some J at g
      obtain ⟨P,R,r⟩:=ih h g
      exact ⟨j::P,R,by rw [r,List.cons_append]⟩
theorem run (s:Col→Nat)(u:A[i]?=some I)(v:A[i+1]?=some J)(g:Asc s I J cs):
    Climb i (cs.map (mask s A)):=by
  induction cs with
  | nil=>trivial
  | cons x cs ih=>
    rw [Asc] at g
    rw [List.map_cons,Climb,read _ _ u,read _ _ v]
    exact ⟨g.1,fun h=>ih (g.2 h)⟩
theorem allOne (s:Col→Nat)(h:9≤degree s x)(i:Col):digit x i=s i:=by
  let f:=fun j=>if digit x j=s j then 0 else 1
  have q:degree s x+total cols f=9:=by
    unfold degree
    rw [←total_add,total_eq _ _ (fun _=>1) (by intro j _;unfold on f;split <;> rfl),total_const]
    rfl
  have get (l:List Col)(g:i∈l):f i≤total l f:=by
    induction l with
    | nil=>simp at g
    | cons j t ih=>
      rw [total_cons]
      rcases List.mem_cons.mp g with rfl|e
      · omega
      have b:=ih e;omega
  have e:=get cols (List.mem_reverse.mp (allCols i))
  unfold f at e
  split at e
  · assumption
  · unfold f at q;omega
theorem full_eq (s:Col→Nat)(a:x<3^9)(b:y<3^9)(h:9≤degree s x)(j:9≤degree s y):x=y:=by
  have t:digit x=digit y:=funext fun i=>(allOne s h i).trans (allOne s j i).symm
  have d:decode 9 x=decode 9 y:=by rw [decode9 _ a,decode9 _ b,t]
  have k:=congrArg encode d;rw [encode_decode _ _ a,encode_decode _ _ b] at k;exact k
def key (x:Nat):=512*mass 9 x + x
structure Plot (vs:List Nat):Prop where
 len:vs.length=14
 fit:∀x∈vs,x<512
 sort:vs.Pairwise (fun x y=>key y≤key x)
 sum:total vs (mass 9)=36
 top:∃x∈vs,6≤mass 9 x
 tail:∀x∈vs.tail,mass 9 x≤8
 col:∀i<9,total vs (fun x=>pos x i)=4
 joint:∀i<9,∀j<9,2≤total vs (fun x=>pos x i * pos x j)
 climb:∀i<8,Climb i vs
theorem reuse (cs:List Nat)(f:Nat→Nat)(g:Nat→Nat)(r:Nat→Nat)(e:∀x,g (f x)=r x):
    total (cs.map f) g=total cs r:=by
  induction cs with
  | nil=>rfl
  | cons x cs ih=>rw [List.map_cons,total_cons,e,total_cons,ih]
theorem rankOrder (s:Col→Nat)(a:A.Perm cols)(r:cs.Pairwise (fun x y=>rank s A y≤rank s A x)):
    (cs.map (mask s A)).Pairwise (fun x y=>key y≤key x):=by
  induction cs with
  | nil=>exact .nil
  | cons x cs ih=>
    rw [List.pairwise_cons] at r
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih r.2⟩
    intro y m;obtain ⟨u,g,rfl⟩:=List.mem_map.mp m
    simp only [key,occupancy _ _ a]
    exact r.1 _ g
theorem plot (sh:Shape14 cs)(q:Four cs s)(l:Linked cs s)(a:A.Perm cols)(t:Top s A cs):
    Plot (cs.map (mask s A)):=by
  have b:=sorted a (fun ds h=>t A ds (.refl _) h)
  refine ⟨by rw [List.length_map,sh.2.2],?_,rankOrder s a b,?_,?_,?_,?_,?_,?_⟩
  · intro y m;obtain ⟨x,_,rfl⟩:=List.mem_map.mp m
    have e:=fits s A x;rw [exact9 a] at e;exact e
  · rw [reuse _ _ _ (degree s) (fun x=>occupancy s x a)]
    exact sum_degrees q
  · obtain ⟨x,m,h,_⟩:=high_row q l
    exact ⟨_,List.mem_map_of_mem m,by rwa [occupancy s _ a]⟩
  · cases cs with
    | nil=>simp
    | cons x xs=>
      intro y m
      rw [List.map_cons,List.tail_cons] at m
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp m
      rw [occupancy s w a]
      apply Classical.byContradiction;intro h
      have g:=(List.pairwise_cons.mp b).1 w hw
      unfold rank at g
      have r:=fits s A x;rw [exact9 a] at r
      have d:9≤degree s x:=by omega
      have p:=full_eq s (sh.1 _ List.mem_cons_self) (sh.1 _ (List.mem_cons_of_mem _ hw)) d (by omega)
      exact (List.nodup_cons.mp sh.2.1).1 (p.symm ▸ hw)
  · intro i hi;obtain ⟨I,h⟩:=everywhere _ a i hi
    rw [reuse _ _ _ (fun x=>on x I (s I)) (fun x=>read _ _ h)]
    exact (q I).2
  · intro i hi j hj
    obtain ⟨I,u⟩:=everywhere _ a i hi;obtain ⟨J,v⟩:=everywhere _ a j hj
    rw [reuse _ _ _ (fun x=>on x I (s I)*on x J (s J)) (by intro x;rw [read _ _ u,read _ _ v])]
    change 2≤overlap cs I J (s I) (s J)
    by_cases y:I=J
    · subst J;rw [overlap_self,(q I).2];omega
    exact l I J y
  intro i hi
  obtain ⟨I,u⟩:=everywhere _ a i (by omega)
  obtain ⟨J,v⟩:=everywhere _ a (i+1) (by omega)
  obtain ⟨P,R,c⟩:=frame u v
  exact run s u v (t.columns a c)
#print axioms full_eq
#print axioms plot
end K3.Oyster
