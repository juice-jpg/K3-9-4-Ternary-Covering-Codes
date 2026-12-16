import OysterSprint
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
theorem each_mono {f g:Nat→Bool}(a:∀x,f x=true→g x=true)(h:each f n z=true):each g n z=true:=by
  induction n generalizing z with
  | zero=>simpa only [each] using h
  | succ n ih=>
    rw [each] at *
    split <;>rename_i d
    · rfl
    rw [if_neg d] at h
    have p:=Bool.and_eq_true _ _ |>.mp h
    exact (Bool.and_eq_true _ _).mpr ⟨a _ p.1,ih p.2⟩
structure Frame where
 r:Gauge
 n:Nat
 t:Nat
 d:Nat
 z:Nat
 p:Nat
def rootFrame:Frame:=⟨new,14,36,9,511,0⟩
def Frame.push (s:Frame)(x:Nat):Frame:=
 ⟨Direct.go s.r x,s.n-1,s.t-Direct.width x,cap x,last x,s.p*512+x⟩
noncomputable def Frame.accept (s:Frame)(f:Nat→Bool):Bool:=
 sprint f s.n s.r s.t s.d s.z s.p
noncomputable def Frame.inspect (s:Frame)(xs:List Nat):Bool:=
 !(s.n==0) && !(s.t==0) &&
 scan (fun x=>xs.contains x) 512 (Direct.options s.r s.n s.t s.d s.z)
def Ready (f:Nat→Bool)(s:Frame)(xs:List Nat):Prop:=∀x∈xs,(s.push x).accept f=true
variable {f:Nat→Bool} {F:Frame}
theorem nilReady : Ready f F []:=by simp [Ready]
theorem addReady (h:(F.push x).accept f=true)(rest:Ready f F xs):Ready f F (x::xs):=by
  intro y m;rcases List.mem_cons.mp m with rfl|k
  · exact h
  exact rest _ k
theorem Frame.join (s:Frame)(f:Nat→Bool)(xs:List Nat)
    (i:s.inspect xs=true)(h:Ready f s xs):s.accept f=true:=by
  rcases s with ⟨r,n,t,d,z,p⟩
  cases n with
  | zero=>simp [Frame.inspect] at i
  | succ n=>
    change (!(n+1==0) && !(t==0) && scan (fun x=>xs.contains x) 512 (offer r (n+1) t d z))=true at i
    simp only [Bool.and_eq_true,Bool.not_eq_true,scanEq] at i
    change sprint f (n+1) r t d z p=true
    rw [sprintEq,race,if_neg (show ¬(t==0)=true from by simpa using i.1.2)]
    refine each_mono ?_ i.2
    intro x k
    have m:=h x (List.contains_iff_mem.mp k)
    rw [Frame.accept,sprintEq] at m
    exact m
theorem rootComplete (ok:rootFrame.accept f=true)(h:Plot vs):f (traceCode 0 vs)=true:=by
  rw [Frame.accept,sprintEq] at ok
  exact fastCheck ok h
#print axioms Frame.join
#print axioms rootComplete
end K3.Oyster
