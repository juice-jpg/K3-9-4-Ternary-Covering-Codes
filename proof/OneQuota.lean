import SixBillCheck
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.One
set_option maxHeartbeats 12000000
open K3.Thirteen K3.OldSheet
structure Unit (h u:Nat) (M:List Nat):Prop where
  high : h<729
  low : u<729
  good : Good 6 M
  len : M.length=11
  cover : ∀t<729,dist 6 h t≤3 ∨ dist 6 u t≤1 ∨ Hit 6 2 M t

variable {h u x y a b i j n : Nat} {M H L : List Nat} {f:Nat→Nat}

theorem Unit.map (B:Unit h u M) (F:Iso 6 f) : Unit (f h) (f u) (M.map f) where
 high:= F.valid _ B.high
 low:= F.valid _ B.low
 good:= by
  intro x hx;obtain ⟨y,m,rfl⟩:=List.mem_map.mp hx;exact F.valid _ (B.good _ m)
 len:=by rw [List.length_map,B.len]
 cover:=by
  intro t ht;obtain ⟨z,hz,rfl⟩:=F.onto _ ht
  rw [F.dists _ _ B.high hz,F.dists _ _ B.low hz]
  rcases B.cover _ hz with k|k|⟨p,m,r⟩
  · exact .inl k
  · exact .inr (.inl k)
  · exact .inr (.inr ⟨_,List.mem_map_of_mem m,by rwa [F.dists _ _ (B.good _ m) hz]⟩)

def upper (x:Nat):=x/243
def drop (x:Nat):=x%243
def same (M:List Nat) (a:Nat) := (M.filter (fun x=>upper x==a)).map drop
def other (M:List Nat) (a:Nat) := (M.filter (fun x=>!(upper x==a))).map drop
def only (u a:Nat) := if upper u=a then [drop u] else []
def alone (u a:Nat) := if upper u=a then [] else [drop u]
def hit (x a:Nat) := if upper x=a then 1 else 0

theorem hitOk (M:List Nat) (a:Nat) :
    (same M a).length=total M (fun x=>hit x a) ∧
    (same M a).length+(other M a).length=M.length := by
  induction M with
  | nil=>simp [same,other]
  | cons z l ih=>
    simp only [same,other,List.length_map] at *
    rw [total_cons];unfold hit
    by_cases e:upper z=a
    · simp [e];simp only [hit] at ih;omega
    · simp [e];simp only [hit] at ih;omega
theorem own (u a:Nat) :
    (only u a).length=hit u a ∧ (only u a).length+(alone u a).length=1 := by
  unfold only alone hit;split <;> simp

theorem suffix (x:Nat) : drop x<243:=Nat.mod_lt _ (by decide)
theorem projected (p:Nat→Bool) (M:List Nat) : Good 5 ((M.filter p).map drop) := by
  intro x hx;obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx;exact suffix _
theorem keepUnit (a u:Nat) : Good 5 (only u a) ∧ Good 5 (alone u a) := by
  have h:Good 5 [drop u]:=by intro x m;obtain rfl:=List.mem_singleton.mp m;exact suffix _
  have k:Good 5 []:=fun _ e=>by cases e
  unfold only alone;split
  · exact ⟨h,k⟩
  · exact ⟨k,h⟩
theorem append {n:Nat} (g:Good n M) (l:Good n L) : Good n (M++L) := by
  intro x m;rcases List.mem_append.mp m with a|a
  · exact g x a
  · exact l x a
theorem credit (B:Unit h u M) (ha:a<3) (t:Nat) (ht:t<243) :
    (dist 5 (drop h) t+(if upper h=a then 0 else 1)≤3) ∨
    Hit 5 2 (same M a) t ∨ Hit 5 1 (other M a++only u a) t ∨ Hit 5 0 (alone u a) t := by
  have e (v:Nat):dist 6 v (dig 5 a t)=dist 5 (drop v) t+(if upper v=a then 0 else 1) := by
    rw [show 6=5+1 from rfl,dist,(dig_parts a ht).1,(dig_parts a ht).2];rfl
  rcases B.cover _ (dbnd (n:=5) ha ht) with g|g|⟨x,m,g⟩
  · exact .inl (by rwa [e] at g)
  · rw [e] at g;by_cases h:upper u=a
    · simp only [h,↓reduceIte,Nat.add_zero] at g
      exact .inr (.inr (.inl ⟨_,List.mem_append.mpr (.inr (by simp [only,h])),g⟩))
    · rw [if_neg h] at g
      exact .inr (.inr (.inr ⟨drop u,by simp [alone,h],by omega⟩))
  · rw [e] at g;by_cases h:upper x=a
    · simp only [h,↓reduceIte,Nat.add_zero] at g
      exact .inr (.inl ⟨drop x,List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [h]⟩),g⟩)
    · rw [if_neg h] at g
      exact .inr (.inr (.inl ⟨drop x,List.mem_append.mpr (.inl
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [h]⟩))),by omega⟩))
theorem fill (B:Loose H M L) : Loose H (M++L) [] where
  good:=B.good
  mgood:=append B.mgood B.lgood
  lgood:=fun _ m=>by cases m
  cover:=by
    intro t ht
    rcases B.cover t ht with h|⟨x,m,d⟩|⟨x,m,d⟩
    · exact .inl h
    · exact .inr (.inl ⟨x,List.mem_append.mpr (.inl m),d⟩)
    · exact .inr (.inl ⟨x,List.mem_append.mpr (.inr m),by omega⟩)


def seats (h u:Nat) (M:List Nat) := h::h::h::u::M
def amount (X:List Nat) (a:Nat) := total X (fun x=>hit x a)
theorem floor (B:Unit h u M) (ha:a<3) : 5 ≤ amount (seats h u M) a := by
  obtain ⟨e,v⟩:=hitOk M a
  rw [B.len] at v
  obtain ⟨o,w⟩:=own u a
  simp only [amount,seats,total_cons,←e,←o]
  have g:Good 5 (same M a):=projected _ _
  have f:Good 5 (other M a++only u a):=append (projected _ _) (keepUnit a u).1
  have t:= (keepUnit a u).2
  by_cases k:upper h=a
  · have y: Big (drop h) (same M a) (other M a++only u a) (alone u a):=by
      refine ⟨suffix h,g,f,t,?_⟩
      intro j hj;simpa only [k,↓reduceIte,Nat.add_zero] using credit B ha j hj
    have price:=outer y
    rw [List.length_append] at price
    rw [show hit h a=1 by simp [hit,k]]
    omega
  · have y: Loose (drop h ::same M a) (other M a++only u a) (alone u a):=by
      refine ⟨?_,f,t,?_⟩
      · intro x m;rcases List.mem_cons.mp m with rfl|m
        · exact suffix _
        · exact g x m
      intro j hj
      rcases credit B ha j hj with h0|⟨x,m,d⟩|s
      · rw [if_neg k] at h0;exact .inl ⟨_,List.mem_cons_self,by omega⟩
      · exact .inl ⟨x,List.mem_cons_of_mem _ m,d⟩
      · exact .inr s
    rw [show hit h a=0 by simp [hit,k]]
    have u1: 4≤(same M a).length:=by
      apply Nat.le_of_not_gt;intro lt
      exact A (fill y) (by simp only [List.length_append,List.length_cons];omega)
        (by rw [List.length_cons];omega)
    by_cases ub:(alone u a).length=1
    · obtain ⟨z,e⟩:=List.length_eq_one_iff.mp ub
      rw [e] at y
      by_cases kk:(same M a).length=4
      · exact False.elim (Thirteen.B y (by simp [kk]) (by rw [List.length_append];omega))
      · omega
    · omega

theorem bins (g:Good 6 H) : amount H 0+amount H 1+amount H 2=H.length := by
  induction H with
  | nil=>rfl
  | cons x xs ih=>
    have small:upper x<3:=Nat.div_lt_of_lt_mul (show x<243*3 from g _ List.mem_cons_self)
    have one:hit x 0+hit x 1+hit x 2=1 := by
      rcases (show upper x=0 ∨ upper x=1 ∨ upper x=2 by omega) with q|q|q <;> simp [hit,q]
    have v:=ih (fun _ m=>g _ (List.mem_cons_of_mem _ m))
    simp only [amount,total_cons,List.length_cons] at v ⊢;omega

theorem Unit.all (B:Unit h u M) : Good 6 (seats h u M) := by
  intro x m;simp only [seats,List.mem_cons] at m
  rcases m with e|e|e|e|m
  · exact e.symm ▸ B.high
  · exact e.symm ▸ B.high
  · exact e.symm ▸ B.high
  · exact e.symm ▸ B.low
  · exact B.good _ m

theorem Unit.lead (B:Unit h u M) (ha:a<3) : amount (seats h u M) a=5 := by
  have v:=bins B.all
  rw [show (seats h u M).length=15 by simp [seats,B.len]] at v
  have p:=floor B (by decide:0<3)
  have q:=floor B (by decide:1<3)
  have r:=floor B (by decide:2<3)
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with e|e|e <;> rw [e] <;> omega

theorem lowPlace (x:Nat) (hi:i<n) : byPlace (x%3^n) i=byPlace x i := by
  have d:3^i*3∣3^n :=by rw [←Nat.pow_succ];exact Nat.pow_dvd_pow 3 hi
  unfold byPlace
  rw [←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd x d,Nat.mod_mul_right_div_self]
theorem liftPlace (hi:i≤n) : ∃g, Iso (n+1) g ∧ ∀ x<3^(n+1),g x/3^n=byPlace x i := by
  induction n with
  | zero=>
    refine ⟨id,idIso _,?_⟩
    intro x hx;rw [show i=0 by omega]
    simp only [byPlace,id_eq,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt (show x<3 from hx)]
  | succ n ih=>
    by_cases u:i=n+1
    · refine ⟨id,idIso _,?_⟩
      intro x hx
      have top:x/3^(n+1)<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
      rw [u,byPlace,Nat.mod_eq_of_lt top];rfl
    obtain ⟨g,F,d⟩:=ih (by omega)
    refine ⟨_,(Iso.lifted idUnit F).seq (switching n),?_⟩
    intro x hx
    have w:x%3^(n+1)<3^(n+1):=Nat.mod_lt _ (Nat.pow_pos (by decide))
    have z:=F.valid _ w
    have h:=dig_parts (id (x/3^(n+1))) z
    rw [Function.comp_apply,switch,lift,h.2,h.1]
    have bound:x/3^(n+1)<3 :=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    have bk:dig n (id (x/3^(n+1))) (g (x%3^(n+1))%3^n)<3^(n+1):=
      dbnd bound (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    rw [(dig_parts _ bk).1,d _ w,lowPlace _ (by omega)]

theorem quota (B:Unit h u M) (hi:i<6) (ha:a<3) :
    total (seats h u M) (fun z=>if byPlace z i=a then 1 else 0)=5 := by
  obtain ⟨f,g,q⟩:=liftPlace (n:=5) (show i≤5 by omega)
  have d:=(B.map g).lead ha
  have e : seats (f h) (f u) (M.map f)=(seats h u M).map f:=rfl
  rw [e] at d
  have join : amount ((seats h u M).map f) a=total (seats h u M) (fun x=>hit (f x) a) := by
    simp [amount,total,Function.comp_def]
  rw [join] at d
  rw [←d];apply total_eq
  intro x m;unfold hit upper
  rw [show f x/243=byPlace x i from q x (B.all _ m)]
#print axioms quota

end K3.One
