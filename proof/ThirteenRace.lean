import ThirteenEvents
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tangent
set_option maxHeartbeats 24000000
open K3.OldTwelve K3.Double
variable {cs:List Nat} {p q a b c d e x y z:Nat} {i j k l:Col}

variable {X:Col→List Nat} {s t u:List Nat} {js:List Col}
def Thin (js:List Col) (X:Col→List Nat) :=
  ∀ i∈js,∀ j∈js, i≠j → ¬Two (X i) (X j)
theorem byThree (nd:js.Nodup) (low:Thin js X) (cap:s.length≤3)
    (hits:∀ i∈js,Two s (X i)) : js.length≤3 := by
  have any (i:Col) (mi:i∈js):∃ x, x∈s ∧ (s⊆X i ∨ x∉X i):=by
    by_cases h:s⊆X i
    · obtain ⟨x,_,m,_⟩:=hits i mi;exact ⟨x,m,.inl h⟩
    · apply Classical.byContradiction;intro no
      exact h (by intro x m;exact Classical.byContradiction (fun n=>no ⟨x,m,.inr n⟩))
  obtain ⟨f,F⟩:=choices js _ any
  refine Nat.le_trans (inject f nd (fun i m=>(F i m).1) ?_) cap
  intro i mi j mj h
  apply Classical.byContradiction;intro ij
  apply low i mi j mj ij
  rcases (F i mi).2 with a|a
  · obtain ⟨x,y,m,n,r,t,d⟩:=hits j mj
    exact ⟨x,y,a m,n,a r,t,d⟩
  rcases (F j mj).2 with b|b
  · obtain ⟨x,y,m,n,r,t,d⟩:=hits i mi
    exact ⟨x,y,n,b m,t,b r,d⟩
  rw [←h] at b
  have n:(s.erase (f i)).length≤2:=by rw [List.length_erase_of_mem (F i mi).1];omega
  have sub:=twoFill (twoErase (hits j mj) b) n
  obtain ⟨x,y,m,t,r,z,d⟩:=twoErase (hits i mi) a
  exact ⟨x,y,t,sub m,z,sub r,d⟩
theorem linkage (cap:s.length≤3) (h:Two s t) (r:Two s u) :
    ∃x,x∈s ∧ x∈t ∧ x∈u := by
  obtain ⟨x,y,m,n,w,z,d⟩:=h
  by_cases a:x∈u
  · exact ⟨x,m,n,a⟩
  by_cases b:y∈u
  · exact ⟨y,w,z,b⟩
  exact False.elim (d (uniqueGap cap r m a w b))
theorem byTwo (nd:js.Nodup) (low:Thin js X) (cap:∀ i∈js,(X i).length≤3)
    (ct:t.length≤3) (h:¬Two t u) (hits:∀ i∈js,Two (X i) t)
    (hits2:∀ i∈js,Two (X i) u) : js.length≤2 := by
  by_cases o:0<js.length
  case neg => omega
  obtain ⟨j,mj⟩:=someMem o
  obtain ⟨z,_,zt,zu⟩:=linkage (cap j mj) (hits j mj) (hits2 j mj)
  have center (i:Col) (mi:i∈js) : z∈X i:=by
    obtain ⟨r,m,rt,ru⟩:=linkage (cap i mi) (hits i mi) (hits2 i mi)
    rw [uniqueHit h zt zu rt ru];exact m
  have any (i:Col) (mi:i∈js) : ∃ x, x∈X i ∧ x∈t ∧ x≠z:=by
    obtain ⟨x,y,m,n,r,w,v⟩:=hits i mi
    by_cases a:x=z
    · subst x;exact ⟨y,r,w,v.symm⟩
    exact ⟨x,m,n,a⟩
  obtain ⟨f,F⟩:=choices js _ any
  have n:(t.erase z).length≤2:=by rw [List.length_erase_of_mem zt];omega
  refine Nat.le_trans (inject f nd (fun i m=>(List.mem_erase_of_ne (F i m).2.2).mpr (F i m).2.1) ?_) n
  intro i mi k mk hk
  apply Classical.byContradiction;intro ik
  exact low i mi k mk ik ⟨f i,z,(F i mi).1,by rw [hk];exact (F k mk).1,center i mi,center k mk,(F i mi).2.2⟩
variable {f:Col→Nat}
def block (js:List Col) (f:Col→Nat) (p:Nat) := js.filter (fun i=>decide (f i=p))
theorem inBlock : i∈block js f p ↔ i∈js ∧ f i=p := by simp [block]
theorem blockN (nd:js.Nodup) (f:Col→Nat) (p:Nat) : (block js f p).Nodup :=
  nd.sublist List.filter_sublist
theorem blockSum (s:List Nat) (nd:s.Nodup) (g:∀ i∈js,f i∈s) :
    total s (fun p=>(block js f p).length)=js.length := by
  have eq (p:Nat) : (block js f p).length=total js (fun i=>if f i=p then 1 else 0):=by
    clear g
    induction js with
    | nil => rfl
    | cons i js ih =>
      rw [total_cons,←ih]
      unfold block
      by_cases a:f i=p
      · simp [a,Nat.add_comm]
      · simp [a]
  rw [total_eq s _ _ (fun p _=>eq p)]
  rw [←total_swap js s (fun i p=>if f i=p then 1 else 0)]
  rw [total_eq js _ (fun _=>1) (by intro i m;exact Rich.atOne s nd (g i m) 1),total_const,Nat.mul_one]
theorem twoCols (nd:js.Nodup) (len:2≤js.length) : ∃ i∈js,∃ j∈js,i≠j := by
  obtain ⟨i,m⟩:=someMem (xs:=js) (by omega)
  obtain ⟨j,n⟩:=someMem (xs:=js.erase i) (by rw [List.length_erase_of_mem m];omega)
  exact ⟨i,m,j,List.mem_of_mem_erase n,fun e=>nd.not_mem_erase (e.symm ▸ n : i∈js.erase i)⟩
structure Race (js:List Col) (f:Col→Nat) (X:Col→List Nat) : Prop where
  nd:js.Nodup
  cap:∀ i∈js,(X i).length≤3
  like:∀ i∈js,∀ j∈js,i≠j → f i=f j → ¬Two (X i) (X j)
  unlike:∀ i∈js,∀ j∈js,f i≠f j → Two (X i) (X j)
theorem Race.thin (H:Race js f X) (p:Nat) : Thin (block js f p) X := by
  intro i mi j mj ij
  obtain ⟨m,u⟩:=inBlock.mp mi
  obtain ⟨n,v⟩:=inBlock.mp mj
  exact H.like i m j n ij (u.trans v.symm)
theorem Race.rare (H:Race js f X) (h:3≤(block js f p).length) (ne:p≠q) :
    (block js f q).length≤1 := by
  apply Nat.le_of_not_gt;intro g
  obtain ⟨i,mi,j,mj,ij⟩:=twoCols (blockN H.nd f q) g
  have hit (k:Col) (n:k∈block js f q) (l:Col) (m:l∈block js f p) : Two (X l) (X k) := by
    obtain ⟨mk,e⟩:=inBlock.mp n
    obtain ⟨ml,d⟩:=inBlock.mp m
    exact H.unlike l ml k mk (by rw [e,d];exact ne)
  have r:=byTwo (blockN H.nd f p) (H.thin p) (fun l m=>H.cap l (inBlock.mp m).1)
    (H.cap i (inBlock.mp mi).1) (H.thin q i mi j mj ij) (hit i mi) (hit j mj)
  omega
theorem constant (H:Race js f X) (nd:s.Nodup) (sz:s.length=3) (g:∀ i∈js,f i∈s)
    (n:7≤js.length) : ∃ p∈s,∀i∈js,f i=p := by
  have count:=blockSum s nd g
  have rich:∃ p∈s,3≤(block js f p).length:=by
    apply Classical.byContradiction;intro h
    have c:=total_le s (fun p=>(block js f p).length) (fun _=>2) (by
      intro p m;apply Nat.le_of_not_gt;intro v;exact h ⟨p,m,v⟩)
    rw [count,total_const,sz] at c;omega
  obtain ⟨p,m,h⟩:=rich
  refine ⟨p,m,?_⟩
  intro i mi
  apply Classical.byContradiction;intro ne
  have r: (block js f p).length≤3 := by
    apply byThree (blockN H.nd f p) (H.thin p) (H.cap i mi)
    intro j mj
    obtain ⟨n1,z⟩:=inBlock.mp mj
    exact H.unlike i mi j n1 (by rw [z];exact ne)
  have q:=total_le s (fun x=>(block js f x).length) (fun x=>1+(if p=x then 2 else 0)) (by
    intro x _;dsimp only
    by_cases e:p=x
    · subst x;simp;exact r
    · rw [if_neg e,Nat.add_zero];exact H.rare h e)
  rw [count,total_add,total_const,sz,Rich.atOne s nd m 2] at q
  omega
#print axioms constant
end K3.Tangent
