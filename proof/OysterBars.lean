import OysterRule
import OysterThreads
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def must (r:Gauge)(n:Nat):=if n>4 then 0 else
  minus 511 (if n=4 then r.a else if n=3 then r.b else if n=2 then r.c else r.d)
def bars (r:Gauge)(n:Nat):=
   pass barLo barHi 5 r.d ||| pass fillLo fillHi 5 (must r n) |||
   pass fallLo fallHi 4 (minus 255 r.broken)
theorem vol_le (vs:List Nat) (i:Nat):vol vs i≤vs.length:=by
  have l:=total_le vs (fun x=>pos x i) (fun _=>1) (by intro;intro;simp only [pos];split <;> decide)
  rw [total_const,Nat.mul_one] at l;exact l
theorem Tracks.forced {r:Gauge} (h:Tracks r (x::vs))(hi:i<9)
    (d:(must r (vs.length+1)).testBit i=true):x.testBit i=true:=by
  apply Classical.byContradiction;intro m
  have e:vol (x::vs) i=vol vs i:=by simp [vol,total_cons,pos,m]
  have u:=vol_le vs i;have v:=h.col _ hi
  rw [e] at v
  unfold must at d
  split at d
  · rw [Nat.zero_testBit] at d;contradiction
  have g:=((negbit _ _ _).mp d).2
  split at g
  · have p:=v.2.1.mpr (by omega)
    rw [p] at g;contradiction
  split at g
  · have p:=v.2.2.1.mpr (by omega)
    rw [p] at g;contradiction
  split at g
  · have p:=v.2.2.2.1.mpr (by omega)
    rw [p] at g;contradiction
  have p:=v.2.2.2.2.mpr (by omega)
  rw [p] at g;contradiction
theorem Tracks.clear {r:Gauge}(h:Tracks r (x::vs))(g:x<512):
    (bars r (vs.length+1)).testBit x=false:=by
  have a:∀i<4+5,r.d.testBit i=true→(strand i).testBit x=false:=by
    intro i j m
    have e:=(h.col i j).2.2.2.2.mp m
    rw [occupied g j]
    cases k:x.testBit i
    · rfl
    · simp [vol,total_cons,pos,k] at e
  have b:∀i<4+5,(must r (vs.length+1)).testBit i=true→(spare i).testBit x=false:=by
    intro i j m
    apply Bool.eq_false_iff.mpr;intro e
    have v:=((negbit _ _ _).mp e).2
    rw [occupied g j,h.forced j m] at v;contradiction
  have c:∀i<4+4,(minus 255 r.broken).testBit i=true→(slope i).testBit x=false:=by
    intro i j m
    have v:=h.tie i j ((negbit _ _ _).mp m).2
    rw [Climb] at v
    apply Bool.eq_false_iff.mpr;intro e
    have k:=(negbit _ _ _).mp e
    rw [occupied g (by omega:i<9),occupied g (by omega:i+1<9)] at k
    have z:=v.1;simp [pos,k.1,k.2] at z
  rw [bars,Nat.testBit_or,Nat.testBit_or,unclipped clothA a,unclipped clothB b,unclipped clothC c]
  rfl
#print axioms Tracks.clear
end K3.Oyster
