import OysterPaint
import OysterIndex
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def peek (p n:Nat):Nat:=Nat.mod (Nat.shiftRight p (Nat.mul 9 n)) 512
theorem recoup (g:∀x∈vs,x<512)(p:Nat):
    traceCode p vs / 512^vs.length=p:=by
  induction vs generalizing p with
  | nil=>simp [traceCode]
  | cons x vs ih=>
    have a:=g _ List.mem_cons_self
    rw [traceCode,List.length_cons,Nat.pow_succ,←Nat.div_div_eq_div_mul,
      ih (fun _ m=>g _ (List.mem_cons_of_mem _ m))]
    omega
theorem seeFirst (g:∀x∈vs,x<512)(p:Nat)(f:x<512):
    peek (traceCode p (x::vs)) vs.length=x:=by
  change (traceCode (p*512+x) vs >>> (9*vs.length))%512=x
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^9=512 by decide,recoup g];omega
noncomputable def aggregate (f:Nat→Nat)(p n:Nat):Nat:=
  Nat.rec (motive:=fun _=>Nat) 0 (fun i r=>Nat.add (f (peek p i)) r) n
theorem countBack (g:∀x∈vs,x<512)(p:Nat)(f:Nat→Nat):
    aggregate f (traceCode p vs) vs.length=total vs f:=by
  induction vs generalizing p with
  | nil=>rfl
  | cons x vs ih=>
    have w:=g _ List.mem_cons_self
    have j:∀x∈vs,x<512:=fun _ h=>g _ (List.mem_cons_of_mem _ h)
    change f (peek (traceCode p (x::vs)) vs.length) +
        aggregate f (traceCode p (x::vs)) vs.length=_
    rw [seeFirst j p w,total_cons,traceCode,ih j]
def restore (p:Nat):Nat→List Nat
 | 0=>[]
 | n+1=>peek p n::restore p n
theorem restored (g:∀x∈vs,x<512)(p:Nat):
    restore (traceCode p vs) vs.length=vs:=by
  induction vs generalizing p with
  | nil=>rfl
  | cons x vs ih=>
    have w:=g _ List.mem_cons_self
    have j:∀x∈vs,x<512:=fun _ h=>g _ (List.mem_cons_of_mem _ h)
    rw [List.length_cons,restore,seeFirst j p w,traceCode,ih j]
#print axioms restored
def fare (b h:Nat):Nat:=
  Nat.land (Nat.shiftRight tariffs (Nat.add (Nat.mul 100 b) (Nat.mul 10 h))) 1023
theorem prices : ∀b h:Fin 10,fare b h=2^b.val*howMany (9-b.val) h.val:=by decide +kernel
theorem price {b h:Nat}(e:b≤9)(g:h≤9):fare b h=2^b*howMany (9-b) h:=
 prices ⟨b,by omega⟩ ⟨h,by omega⟩
def fee (S z:Nat):=fare (Direct.width (Nat.lor z S)) (Direct.width (Nat.land S z))
theorem cost {S z:Nat}(hs:S<512)(g:z<512):fee S z=pay 9 z 0 S 0 0:=by
  have j:S &&& z<512:=Nat.lt_of_le_of_lt Nat.and_le_left hs
  have l:z ||| S<512:=Nat.or_lt_two_pow (n:=9) g hs
  change fare (mass9 (z ||| S)) (mass9 (S &&& z))=_
  rw [countMass l,countMass j,price (massCap _ _) (massCap _ _)]
  simp [pay,fixedBits,busy,minus]
noncomputable def bill (p S:Nat):=aggregate (fee S) p 14
theorem witnessBill {S:Nat}(f:Plot vs)(h:Witness vs)(g:S<512):
   512≤bill (traceCode 0 vs) S:=by
  rw [bill,←f.len,countBack f.fit,total_eq _ _ (fun z=>pay 9 z 0 S 0 0)
    (fun z m=>cost g (f.fit _ m))]
  exact bare h S
#print axioms witnessBill
noncomputable def spanOK (f:Nat→Bool)(l n:Nat):Bool:=
  Nat.rec (motive:=fun _=>Bool) true (fun i r=>f (Nat.add l i) && r) n
theorem spanCovers {f:Nat→Bool}{l:Nat}(ok:spanOK f l n=true)(p:l≤i)(q:i<l+n):f i=true:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    change (f (l+n) && spanOK f l n)=true at ok
    rw [Bool.and_eq_true] at ok
    by_cases k:i=l+n
    · exact k ▸ ok.1
    exact ih ok.2 (by omega)
def Span (f:Nat→Bool)(a b:Nat):Prop:=∀{i},a≤i→i<b→f i=true
theorem spanProof (f:Nat→Bool)(a n:Nat)(ok:spanOK f a n=true):Span f a (a+n):=
 fun p q=>spanCovers ok p q
theorem spanJoin {f:Nat→Bool}{a b c:Nat}(l:Span f a b)(r:Span f b c):Span f a c:=by
  intro i p q
  by_cases h:i<b
  · exact l p h
  exact r (by omega) q
#print axioms spanProof
end K3.Oyster
