import FairQuad
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
open K3.Tangent (Context Wheel)
variable {i j k l:Col}
def light (cs:List Nat) (i:Col) (a:Nat) := a<3 ∧ group cs i a=4
def heavy (cs:List Nat) (i:Col) (a:Nat) := a<3 ∧ group cs i a=5
theorem column (B:Context cs) (i:Col) :
    ∃a b c, Wheel a b c ∧ light cs i a ∧ light cs i b ∧ heavy cs i c := by
  have u:=Tangent.balanced B i 0 (by decide)
  have v:=Tangent.balanced B i 1 (by decide)
  have w:=Tangent.balanced B i 2 (by decide)
  have e:=sum_groups cs i;rw [B.len] at e
  have z:Wheel 0 1 2:=⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  by_cases x:group cs i 2=5
  · exact ⟨0,1,2,z,⟨z.first,by omega⟩,⟨z.second,by omega⟩,z.third,x⟩
  by_cases y:group cs i 1=5
  · exact ⟨0,2,1,z.swap,⟨z.first,by omega⟩,⟨z.third,by omega⟩,z.second,y⟩
  exact ⟨1,2,0,z.roll,⟨z.second,by omega⟩,⟨z.third,by omega⟩,z.first,by omega⟩

structure Triple (cs:List Nat) where
  i:Col
  j:Col
  k:Col
  a:Nat
  b:Nat
  c:Nat
  ij:i≠j
  ki:k≠i
  kj:k≠j
  A:light cs i a
  B:light cs j b
  C:light cs k c
  cap:NoTriple cs i j k a b c
namespace Triple
variable {T:Triple cs}
def digits (T:Triple cs):=CrossBridge.tally T.i T.j T.k T.a T.b T.c
def level (T:Triple cs):=twice cs T.i T.j T.k T.a T.b T.c
def out (T:Triple cs) (l:Col):= l≠T.i ∧ l≠T.j ∧ l≠T.k
def hit (T:Triple cs) (l:Col) (d:Nat) :=
  total cs (fun x=>T.digits x * on x l d)
def doubles (T:Triple cs) := cs.filter (fun x=>T.digits x==2)
def alone (T:Triple cs) := cs.filter (fun x=>T.digits x==1)
def miss (T:Triple cs) := cs.filter (fun x=>T.digits x==0)
theorem counts (T:Triple cs) : T.doubles.length=T.level ∧ T.alone.length+2*T.level=12 := by
  have t(k:Nat): (cs.filter (fun x=>T.digits x==k)).length=CrossBridge.number cs T.digits k := by
    generalize T.digits=f
    clear T
    induction cs with
    | nil=>rfl
    | cons x xs ih=>by_cases u:f x=k <;> simp [List.filter_cons,CrossBridge.number,total_cons,u,ih,Nat.add_comm] at *
  obtain ⟨u,v⟩:=CrossBridge.classify T.cap
  rw [T.A.2,T.B.2,T.C.2,u] at v
  exact ⟨(t 2).trans u,by rw [alone,t];exact v⟩
theorem has {x:Nat} : x∈T.doubles ↔ x∈cs ∧ T.digits x=2 := by simp [doubles]
theorem sizes (T:Triple cs) : group cs T.i T.a+group cs T.j T.b+group cs T.k T.c=12:=by
  rw [T.A.2,T.B.2,T.C.2]
theorem four (B:Context cs) (o:T.out l) (hd:d<3)
    (none:∀x∈T.doubles, digit x l≠d) :
    gate4 (T.level+T.hit l d) (12+group cs l d) ∧ T.hit l d≤group cs l d := by
  have aux (x:Nat) (m:x∈cs) : T.digits x+on x l d≤2 ∧ T.digits x*on x l d≤on x l d:=by
    have r:T.digits x≤2:=CrossBridge.no3 T.cap _ m
    by_cases u:digit x l=d
    · have e:T.digits x≠2:=fun e=>none _ (has.mpr ⟨m,e⟩) u
      rw [on,if_pos u,Nat.mul_one];omega
    rw [on,if_neg u,Nat.mul_zero];omega
  have c:ceiling4 cs T.i T.j T.k l T.a T.b T.c d:=fun x m=>(aux x m).1
  have r:=fourCase B T.ij T.ki T.kj o.1 o.2.1 o.2.2 T.A.1 T.B.1 T.C.1 hd c
  rw [T.sizes,twice4,Nat.add_assoc,Nat.add_assoc] at r
  constructor
  · have e:T.hit l d=overlap cs T.i l T.a d+overlap cs T.j l T.b d+overlap cs T.k l T.c d:=by
      unfold hit digits CrossBridge.tally overlap
      rw [←total_add,←total_add];apply total_eq;intro x _;simp [Nat.add_mul]
    rw [e,Nat.add_assoc];exact r
  exact total_le _ _ _ (fun x m=>(aux x m).2)
end Triple
namespace Triple
variable {T:Triple cs}
theorem touch (B:Context cs) (o:T.out l) (t:T.level=2) (h:light cs l d) :
    ∃x∈T.doubles,digit x l=d := by
  apply Classical.byContradiction;intro ne
  obtain ⟨p,v⟩:=T.four B o h.1 (fun x m a=>ne ⟨x,m,a⟩)
  have e:=p.2.2 (by rw [h.2])
  rw [h.2] at v;omega

theorem opposite (B:Context cs) (o:T.out l) (t:T.level=2) {x y:Nat}
    (e:T.doubles=[x,y]) :
    light cs l (digit x l) ∧ light cs l (digit y l) ∧ digit x l≠digit y l := by
  obtain ⟨a,b,c,w,u,v,_⟩:=column B l
  obtain ⟨p,m,k⟩:=touch B o t u
  obtain ⟨q,n,j⟩:=touch B o t v
  rw [e] at m n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl
  all_goals try exact False.elim (w.ab (k.symm.trans j))
  all_goals rw [k,j]
  · exact ⟨u,v,w.ab⟩
  · exact ⟨v,u,w.ab.symm⟩
theorem quota (B:Context cs) (o:T.out l) (t:T.level=2) (hd:d<3)
    (none:∀x∈T.doubles, digit x l≠d) :
    group cs l d=5 ∧ 4≤T.hit l d := by
  have u:=Tangent.balanced B l d hd
  obtain ⟨v,w,r⟩:=Tangent.wheel hd
  have p:=Tangent.balanced B l v r.second
  have q:=Tangent.balanced B l w r.third
  have s:=r.sum B l
  obtain ⟨e,_⟩:=T.four B o hd none
  unfold gate4 at e;omega
end Triple
#print axioms Triple.opposite
#print axioms Triple.quota
end K3.Fair
