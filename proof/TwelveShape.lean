import TwelveRich
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve.Rich
open K3.OldEleven
def dark (a b : Nat) := if a=b then a else 3-a-b
def middle : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => dark (x/3^n) (y/3^n)*3^n + middle n (x%3^n) (y%3^n)
theorem midSmall (n x y : Nat) (hx : x<3^n) (hy : y<3^n) : middle n x y<3^n := by
  induction n generalizing x y with
  | zero => simp [middle]
  | succ n ih =>
    have pos : 0<3^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at hx hy
    have a : x/3^n<3 := Nat.div_lt_of_lt_mul hx
    have b : y/3^n<3 := Nat.div_lt_of_lt_mul hy
    have d : dark (x/3^n) (y/3^n) < 3 :=
      (show ∀ a b : Fin 3, dark a.val b.val <3 by decide +kernel) ⟨_,a⟩ ⟨_,b⟩
    have u := ih _ _ (Nat.mod_lt x pos) (Nat.mod_lt y pos)
    have e := Nat.mul_le_mul_right (3^n) (show dark (x/3^n) (y/3^n)≤2 by omega)
    rw [middle,Nat.pow_succ];omega

theorem stats (n x y z : Nat) (hx : x<3^n) (hy : y<3^n) (hz : z<3^n) :
    ∃ a b c d e : Nat, a+b+c+d+e=n ∧
      tag n x y z=a+7*b+49*c+343*d+2401*e ∧
      dist n x y=c+d+e ∧ dist n x z=b+d+e ∧ dist n y z=b+c+e ∧
      dist n (middle n x y) z=b+c+d ∧ dist n x (middle n x y)=c+d+e ∧
      dist n y (middle n x y)=c+d+e := by
  induction n generalizing x y z with
  | zero => exact ⟨0,0,0,0,0,by simp [dist,tag]⟩
  | succ n ih =>
    have pos : 0<3^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at hx hy hz
    have xx : x/3^n<3 := Nat.div_lt_of_lt_mul hx
    have yy : y/3^n<3 := Nat.div_lt_of_lt_mul hy
    have zz : z/3^n<3 := Nat.div_lt_of_lt_mul hz
    obtain ⟨a,b,c,d,e,num,t,u,v,w,g,r,s⟩ :=
      ih _ _ _ (Nat.mod_lt x pos) (Nat.mod_lt y pos) (Nat.mod_lt z pos)
    have sm := midSmall n _ _ (Nat.mod_lt x pos) (Nat.mod_lt y pos)
    have top : middle (n+1) x y/3^n=dark (x/3^n) (y/3^n) := by
      rw [middle,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt sm,Nat.zero_add]
    have bot : middle (n+1) x y%3^n=middle n (x%3^n) (y%3^n) := by
      rw [middle,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt sm]
    have deq : dark (x/3^n) (y/3^n)=z/3^n ↔
        (x/3^n=y/3^n ∧ y/3^n=z/3^n) ∨
        (x/3^n≠y/3^n ∧ x/3^n≠z/3^n ∧ y/3^n≠z/3^n) := by
      have h : ∀ a b c : Fin 3, dark a.val b.val=c.val ↔
          (a.val=b.val ∧ b.val=c.val) ∨ (a.val≠b.val ∧ a.val≠c.val ∧ b.val≠c.val) := by decide +kernel
      exact h ⟨_,xx⟩ ⟨_,yy⟩ ⟨_,zz⟩
    have first : x/3^n=dark (x/3^n) (y/3^n) ↔ x/3^n=y/3^n := by
      exact (show ∀ a b : Fin 3, a.val=dark a.val b.val ↔ a.val=b.val by decide +kernel) ⟨_,xx⟩ ⟨_,yy⟩
    have second : y/3^n=dark (x/3^n) (y/3^n) ↔ x/3^n=y/3^n := by
      exact (show ∀ a b : Fin 3, b.val=dark a.val b.val ↔ a.val=b.val by decide +kernel) ⟨_,xx⟩ ⟨_,yy⟩
    simp only [tag,t,dist,top,bot,u,v,w,g,r,s,mark,deq,first,second]
    by_cases xy : x/3^n=y/3^n
    · by_cases yz : y/3^n=z/3^n
      · refine ⟨a+1,b,c,d,e,?_⟩
        simp only [xy,yz,↓reduceIte,ne_eq,not_true_eq_false,and_self,true_or];omega
      · refine ⟨a,b+1,c,d,e,?_⟩
        simp only [xy,yz,↓reduceIte,ne_eq,not_true_eq_false,false_and,or_self,and_false];omega
    · by_cases xz : x/3^n=z/3^n
      · have yz : y/3^n≠z/3^n := by omega
        refine ⟨a,b,c+1,d,e,?_⟩
        simp only [xy,xz,yz,Ne.symm yz,↓reduceIte,ne_eq,not_true_eq_false,false_and,false_or,and_false];omega
      · by_cases yz : y/3^n=z/3^n
        · refine ⟨a,b,c,d+1,e,?_⟩
          simp only [xy,xz,yz,↓reduceIte,ne_eq,not_true_eq_false,false_and,false_or,and_false];omega
        · refine ⟨a,b,c,d,e+1,?_⟩
          simp only [xy,xz,yz,↓reduceIte,ne_eq,not_false_eq_true,false_and,false_or,and_self];omega
end K3.OldTwelve.Rich

namespace K3.OldTwelve.Rich
theorem decode {n x y z : Nat} (hn : n≤6) (hx : x<3^n) (hy : y<3^n) (hz : z<3^n) :
    pairAB n (tag n x y z)=dist n x y ∧ pairAC n (tag n x y z)=dist n x z ∧
    pairBC n (tag n x y z)=dist n y z ∧ far n (tag n x y z)=dist n (middle n x y) z ∧
    dist n x (middle n x y)=dist n x y ∧ dist n y (middle n x y)=dist n x y := by
  obtain ⟨a,b,c,d,e,num,t,u,v,w,g,r,s⟩ := stats n x y z hx hy hz
  have ca : a<7 := by omega
  have cb : b<7 := by omega
  have cc : c<7 := by omega
  have cd : d<7 := by omega
  have ct : tag n x y z=a+7*(b+7*(c+7*(d+7*e))) := by omega
  have rem {a s : Nat} (h : a<7) : (a+7*s)%7=a := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have quo {a s : Nat} (h : a<7) : (a+7*s)/7=s := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add]
  have v0 : first (tag n x y z)=a := by rw [first,ct,rem ca]
  have v1 : second (tag n x y z)=b := by rw [second,ct,quo ca,rem cb]
  have v2 : third (tag n x y z)=c := by
    rw [third,ct,show 49=7*7 by decide,←Nat.div_div_eq_div_mul,quo ca,quo cb,rem cc]
  have v3 : fourth (tag n x y z)=d := by
    rw [fourth,ct,show 343=7*7*7 by decide,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
        quo ca,quo cb,quo cc,rem cd]
  have v4 : last (tag n x y z)=e := by
    rw [last,ct,show 2401=7*7*7*7 by decide,←Nat.div_div_eq_div_mul,
        ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,quo ca,quo cb,quo cc,quo cd]
  rw [pairAB,pairAC,pairBC,far,v0,v1,v2,v3,v4]
  omega

theorem specialTag {x y z : Nat} (hx : x<243) (hy : y<243) (hz : z<243)
    (e : tag 5 x y z=uniformTag) :
    dist 5 x y=3 ∧ dist 5 x z=3 ∧ dist 5 y z=3 ∧ middle 5 x y=z := by
  obtain ⟨u,v,w,m,_,_⟩ := decode (n:=5) (by decide) hx hy hz
  rw [e] at u v w m
  exact ⟨u.symm,v.symm,w.symm,identical (midSmall 5 x y hx hy) hz m.symm⟩

theorem redCount {x y z : Nat} (hx : x<243) (hy : y<243) (hz : z<243) :
    reds (tag 5 x y z) = red (dist 5 x y) + red (dist 5 x z) + red (dist 5 y z) := by
  obtain ⟨u,v,w,_,_,_⟩ := decode (n:=5) (by decide) hx hy hz
  rw [reds,u,v,w]

theorem useful {x y z : Nat} (hx : x<729) (hy : y<729) (hz : z<729)
    (h : dist 6 x y ≤3 ∨ dist 6 (middle 6 x y) z ≤ 2) : useful6 (tag 6 x y z)=true := by
  obtain ⟨u,_,_,v,_,_⟩ := decode (n:=6) (by decide) hx hy hz
  rw [useful6,decide_eq_true_eq,u,v]
  exact h
#print axioms decode
end K3.OldTwelve.Rich
