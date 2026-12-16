import SheetRank
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldSheet
set_option maxHeartbeats 16000000
open K3.OldPacket
def signature : List Quad→Nat
 | []=>0
 | q::xs=>no q+14*signature xs
def widen (j x : Nat) :=
 let e:= 8*3^j
 let g:=fun i:Nat => let t:=pp (5^i);if j<i then 1+t+t*t else 1
 let f:= g 1*g 2*g 3*g 4
 let v:= ((1 <<< e)-1)*f
 (x &&& v) + ((x >>> e &&& v) <<< (24*5^j)) + ((x >>> (2*e) &&& v) <<< (48*5^j))
def spreadPrice (x:Nat) := widen 0 (widen 1 (widen 2 (widen 3 (widen 4 x))))

structure Offer where
  k : Nat
  l : Nat
  m : Nat
  p : Nat
def approve (get:Nat→Offer) (xs:List Quad):Bool :=
  loses xs || (let w:=form xs
               (tally w==1) ||
                let t:=get (signature xs)
                check 5 (spreadPrice t.k) t.l t.m t.p w.a w.b w.c w.d)

def candidates (next : List Quad → List Quad → Bool) : List Quad → List Quad → Bool
 | [],_=>true
 | q::qs,xs=>next (q::qs) (q::xs) && candidates next qs xs

def visit (get: Nat → Offer) : Nat → List Quad → List Quad → Bool
 | 0,_,xs=> approve get xs
 | n+1,ys,xs=> candidates (visit get n) ys xs
theorem visitStep (f:Nat→Offer) (n:Nat) (q:Quad) (ys xs:List Quad):
    visit f (n+1) (q::ys) xs=(visit f n (q::ys) (q::xs) && visit f (n+1) ys xs) := by
  rw [visit,candidates,visit]

variable {xs ys zs : List Quad} {f:Nat→Offer} {p q:Quad} {n:Nat}
theorem peel (a:visit f n (q::ys) (q::xs)=true) (b:visit f (n+1) ys xs=true) :
    visit f (n+1) (q::ys) xs=true := by rw [visitStep,a,b];rfl

theorem walk (v:visit f n ys xs=true) (s:zs⊆ys) (l:zs.length=n) :
    ∃ ws:List Quad, (zs++xs).Perm ws ∧ approve f ws=true := by
  induction n generalizing xs ys zs with
  | zero =>
    have z:zs=[]:=List.length_eq_zero_iff.mp l
    subst zs;rw [visit] at v;exact ⟨xs,List.Perm.refl _,v⟩
  | succ n ih =>
    induction ys with
    | nil =>
      have z:zs=[]:=List.eq_nil_of_subset_nil s
      rw [z] at l;cases l
    | cons a ys jh =>
      rw [visitStep,Bool.and_eq_true] at v
      by_cases m:a∈zs
      · have del:=List.perm_cons_erase m
        have e:zs.erase a⊆a::ys:=fun _ h=>s (List.mem_of_mem_erase h)
        obtain ⟨w,p,h⟩:=ih v.1 e (by rw [List.length_erase_of_mem m,l];rfl)
        refine ⟨w,?_,h⟩
        exact (del.append_right xs).trans (List.perm_middle.symm.trans p)
      · apply jh v.2
        intro x hx
        exact (List.mem_cons.mp (s hx)).resolve_left (fun e=>m (e ▸ hx))

def Live (xs:List Quad) := xs.length=5 ∧ xs⊆palette ∧ Fails (form xs)
theorem adapt (h:proper xs) (l:xs.length=5) (b:Fails (form xs)) : Live (xs.map paint) := by
  obtain ⟨m,f,I,p⟩:=convert h
  rw [l] at I
  exact ⟨by simpa using l,m,by rw [←p];exact b.image I⟩
theorem rearrange (h:Live xs) (p:xs.Perm ys) : Live ys := by
  obtain ⟨l,m,b⟩:=h
  obtain ⟨f,I,q⟩:=permute p (paletteOK m)
  rw [l] at I
  exact ⟨p.length_eq.symm.trans l,fun _ e=>m (p.mem_iff.mpr e),by rw [←q];exact b.image I⟩
theorem descend (live:Live xs) (t:approve f xs=true) : ∃ ys,Live ys ∧ fee ys<fee xs := by
  obtain ⟨l,m,b⟩:=live
  rw [approve,Bool.or_eq_true] at t
  rcases t with t|t
  · obtain ⟨j,d⟩:=orient m l t
    obtain ⟨p,q⟩:=permRows j (paletteOK m) b
    exact ⟨_,adapt p (by rw [List.length_map,l]) q,d⟩
  · simp only [Bool.or_eq_true,beq_iff_eq] at t
    obtain ⟨z,x,M,B,h⟩:=b.witness
    rcases t with t|t
    · exact False.elim (b.bad t)
    · exact False.elim (OldPacket.exclude t B h)
theorem noLive (v:visit f 5 palette []=true) (h:Live xs) : False := by
  generalize p:fee xs=t
  induction t using Nat.strongRecOn generalizing xs with
  | ind t ih =>
    obtain ⟨w,q,c⟩:=walk v h.2.1 h.1
    rw [List.append_nil] at q
    obtain ⟨y,r,e⟩:=descend (rearrange h q) c
    have eq:fee xs=fee w:=total_perm q _
    exact ih (fee y) (by omega) r rfl
theorem solved (v:visit f 5 palette []=true) (b:Fails q) : False := by
  obtain ⟨xs,l,p,e⟩:=pack (small b)
  exact noLive v (adapt p l (by rwa [e]))

end K3.OldSheet
