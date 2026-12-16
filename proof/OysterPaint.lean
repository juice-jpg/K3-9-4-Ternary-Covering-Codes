import OysterPolar
import OysterRun
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
abbrev Tone:=Col→Nat
def Clean (s:Tone):Prop:=∀i,s i<3
def agreements (A:List Col)(x:Nat)(f:Tone):=total A (fun i=>on x i (f i))
def mark (w:Nat):Nat:=if 5≤w then 1 else 0
theorem inRange (g:Polar s A cs){f:Tone}(v:Clean f):
   1≤total cs (fun x=>mark (agreements A x f)):=by
  have tern:ternary (descending.map f):=by
    intro z hz;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz;exact v i
  have l:(descending.map f).length=9:=by rw [List.length_map];rfl
  have b:=encode_bound _ tern;rw [l] at b
  have e:=decode_encode _ tern;rw [l] at e
  obtain ⟨x,m,d⟩:=g.cover _ b
  rw [dist_is_hamming,decode9 _ (g.shape.1 x m),e,mismatch_places,
      total_perm (show descending.Perm A from (List.reverse_perm cols).trans g.order.symm)] at d
  have u:agreements A x f+total A (fun i=>if digit x i=f i then 0 else 1)=9:=by
    unfold agreements
    rw [← total_add]
    have k:A.length=9:=g.order.length_eq.trans (by rfl)
    rw [total_eq _ _ (fun _=>1) (by intro i _;unfold on;split <;> rfl),total_const,k]
  have w:mark (agreements A x f)=1:=if_pos (by omega)
  have any {α:Type}(ys:List α)(r:α→Nat)(y:α)(m:y∈ys):r y≤total ys r:=by
    induction ys with
    | nil=>simp at m
    | cons a ys ih=>
      rw [total_cons]
      rcases List.mem_cons.mp m with rfl|m
      · omega
      have j:=ih m;omega
  rw [← w];exact any cs (fun y=>mark (agreements A y f)) x m

def alter (i:Col)(c:Nat)(f:Tone):Tone:=fun j=>if j=i then c else f j
def tint (a b S J w:Nat):Nat:=if S%2=1 then a else if J%2=1 then b else (a+w)%3
def paints (s b:Tone):List Col→Nat→Nat→List Tone
 | [],_,_=>[fun _=>0]
 | i::A,S,J=>
    let tail:=paints s b A (S/2) (J/2)
    tail.map (alter i (tint (s i) (b i) S J 1)) ++ tail.map (alter i (tint (s i) (b i) S J 2))
variable {B₀:Tone} {S J₀:Nat}
theorem capacity (s b:Tone)(A:List Col)(S J:Nat):(paints s b A S J).length=2^A.length:=by
  induction A generalizing S J with
  | nil=>rfl
  | cons i A ih=>simp only [paints,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ,Nat.mul_two]
theorem cleanPaint (hs:Clean s)(hb:Clean B₀){f:Tone}(m:f∈paints s B₀ A S J₀):Clean f:=by
  induction A generalizing f S J₀ with
  | nil=>simp [paints] at m;rw [m];intro;exact (by decide:0<3)
  | cons i A ih=>
    rw [paints,List.mem_append] at m
    rcases m with m|m <;> obtain ⟨u,t,rfl⟩:=List.mem_map.mp m <;>
      intro j <;> simp only [alter,tint] <;> split
    all_goals first | exact ih t j | (split;exact hs i;split;exact hb i;exact Nat.mod_lt _ (by decide))
theorem plusHead {i₀:Col}{h:Nat}{f:Tone} (g:i₀∉A):
   agreements (i₀::A) x (alter i₀ h f)=on x i₀ h+agreements A x f:=by
  unfold agreements
  rw [total_cons]
  simp only [alter,if_true]
  congr 1;apply total_eq;intro j m
  rw [if_neg (show j≠i₀ from by intro k;exact g (k ▸ m))]
def howMany:Nat→Nat→Nat
 | 0,h=>mark h
 | n+1,h=>howMany n h+howMany n (h+1)
def fixedBits (z y S J:Nat):=(S &&& z) ||| minus (J &&& y) S
def busy (z S J:Nat):=z ||| S ||| J
def pay (n z y S J h:Nat):=
  2^mass n (busy z S J)*howMany (n-mass n (busy z S J)) (h+mass n (fixedBits z y S J))
theorem payStep {h a b:Nat}
    (L:if busy z S J₀%2=1 then a=fixedBits z y S J₀%2 ∧ b=fixedBits z y S J₀%2
       else fixedBits z y S J₀%2=0 ∧ a+b=1):
 pay (n+1) z y S J₀ h=
   pay n (z/2) (y/2) (S/2) (J₀/2) (h+a)+pay n (z/2) (y/2) (S/2) (J₀/2) (h+b):=by
  have sh:busy z S J₀/2=busy (z/2) (S/2) (J₀/2):=by simp only [busy,Nat.or_div_two]
  have fx:fixedBits z y S J₀/2=fixedBits (z/2) (y/2) (S/2) (J₀/2):=by
    simp only [fixedBits,minus,Nat.or_div_two,Nat.and_div_two,Nat.xor_div_two]
  unfold pay
  rw [mass,mass,sh,fx]
  split at L
  · rename_i e
    rw [e,L.1,L.2,Nat.add_comm 1 (mass n _),Nat.pow_succ,Nat.add_sub_add_right,Nat.add_assoc,
      Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
  rename_i e
  have w:=massCap (busy (z/2) (S/2) (J₀/2)) n
  rw [show busy z S J₀%2=0 by omega,L.1,Nat.zero_add,Nat.zero_add,
      show n+1-mass n (busy (z/2) (S/2) (J₀/2))=n-mass n (busy (z/2) (S/2) (J₀/2))+1 by omega,
      howMany,Nat.mul_add]
  rcases show a=0 ∧ b=1 ∨ a=1 ∧ b=0 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Nat.add_zero h,Nat.add_right_comm h 1]
  rw [Nat.add_zero h,Nat.add_right_comm h 1,Nat.add_comm]
def point (a c:Nat):Nat:=if a=c then 1 else 0
def gateOK (a b c S J:Nat):Prop:=
  let u:=point c (tint a b S J 1)
  let v:=point c (tint a b S J 2)
  let z:=point c a
  let y:=point c b
  if busy z S J%2=1 then u=fixedBits z y S J%2 ∧ v=fixedBits z y S J%2
  else fixedBits z y S J%2=0 ∧ u+v=1
theorem unitGate : ∀a b c:Fin 3,∀S J:Fin 2,gateOK a b c S J:=by
  unfold gateOK
  decide +kernel
theorem flat {a b:Nat}(h:a.testBit 0=b.testBit 0):a%2=b%2:=by
  simp only [Nat.testBit_zero,decide_eq_decide] at h
  omega
theorem gateHead {i₀:Col}(h:s i₀<3)(u:B₀ i₀<3):
    let z:=mask s (i₀::A) x
    let y:=mask B₀ (i₀::A) x
    let a:=on x i₀ (tint (s i₀) (B₀ i₀) S J₀ 1)
    let b:=on x i₀ (tint (s i₀) (B₀ i₀) S J₀ 2)
    if busy z S J₀%2=1 then a=fixedBits z y S J₀%2 ∧ b=fixedBits z y S J₀%2
    else fixedBits z y S J₀%2=0 ∧ a+b=1:=by
  let i:=i₀
  have r:=unitGate ⟨_,h⟩ ⟨_,u⟩ ⟨digit x i,by exact Nat.mod_lt _ (by decide)⟩
     ⟨S%2,Nat.mod_lt _ (by decide)⟩ ⟨J₀%2,Nat.mod_lt _ (by decide)⟩
  have one (j:Tone):(mask j (i₀::A) x).testBit 0=(on x i₀ (j i₀)).testBit 0:=by
    have m:=single j x i₀
    simp only [mask,Nat.testBit_zero]
    congr 1;apply propext;omega
  have two (k:Nat):k.testBit 0=(k%2).testBit 0:=by simp [Nat.testBit_zero,Nat.mod_mod]
  have l:busy (mask s (i₀::A) x) S J₀%2=busy (on x i₀ (s i₀)) (S%2) (J₀%2)%2:=by
    apply flat
    simp only [busy,Nat.testBit_or,one,two S,two J₀]
  have k:fixedBits (mask s (i₀::A) x) (mask B₀ (i₀::A) x) S J₀%2=
      fixedBits (on x i₀ (s i₀)) (on x i₀ (B₀ i₀)) (S%2) (J₀%2)%2:=by
    apply flat
    simp only [fixedBits,minus,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,one,two S,two J₀]
  simp only [l,k]
  simpa only [gateOK,tint,Nat.mod_mod,point,on,i] using r
theorem half (s:Tone) (x:Nat)(i:Col)(A:List Col):mask s (i::A) x/2=mask s A x:=by
  have h:=single s x i
  rw [mask];omega
theorem along {α β:Type}(a:List α)(f:α→β)(g:β→Nat):
  total (a.map f) g=total a (fun x=>g (f x)):=by simp [total,List.map_map,Function.comp_def]
theorem paintCount (hs:Clean s)(hb:Clean B₀)(ok:A.Nodup)(h:Nat):
 total (paints s B₀ A S J₀) (fun f=>mark (h+agreements A x f))=
 pay A.length (mask s A x) (mask B₀ A x) S J₀ h:=by
  induction A generalizing h S J₀ with
  | nil=>simp [agreements,paints,total,pay,mass,howMany]
  | cons i A ih=>
    have o:=List.nodup_cons.mp ok
    rw [paints,total_append,along,along,List.length_cons,payStep (gateHead (hs i) (hb i))]
    simp only [half,plusHead o.1,←Nat.add_assoc,ih o.2]
theorem capacityCount (g:Polar s A cs) (hb:Clean B₀)(S J:Nat):
    512≤total cs (fun x=>pay 9 (mask s A x) (mask B₀ A x) S J 0):=by
  have hs:Clean s:=fun i=>(g.four i).1
  have o:A.Nodup:=g.order.nodup_iff.mpr (by decide +kernel)
  have e:=total_le (paints s B₀ A S J) (fun _=>1)
    (fun f=>total cs (fun x=>mark (agreements A x f))) (fun _ m=>inRange g (cleanPaint hs hb m))
  have l:A.length=9:=g.order.length_eq.trans (by rfl)
  rw [total_const,capacity,l,Nat.mul_one,total_swap _ _ (fun f x=>mark (agreements A x f))] at e
  have r (x:Nat):total (paints s B₀ A S J) (fun f=>mark (agreements A x f))=
      pay 9 (mask s A x) (mask B₀ A x) S J 0:=by
    simpa only [l,Nat.zero_add] using (paintCount (x:=x) (S:=S) (J₀:=J) hs hb o 0)
  simp only [r] at e
  exact e
theorem bare (h:Witness vs)(S:Nat):512≤total vs (fun z=>pay 9 z 0 S 0 0):=by
  obtain ⟨s,A,cs,g,rfl⟩:=h
  rw [along]
  have e:=capacityCount g (fun i=>(g.four i).1) S 0
  simpa only [pay,fixedBits,minus,Nat.zero_and] using e
#print axioms capacityCount
#print axioms bare
end K3.Oyster
