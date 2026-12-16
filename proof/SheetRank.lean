import SheetWitness
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldSheet
open K3.OldPacket
set_option maxHeartbeats 10000000
def path (t:Nat) : List Nat :=
  if t=0 then [] else
  if t=1 then [2] else
  if t=2 then [1] else
  if t=3 then [2,1] else
  if t=4 then [1,2] else
  if t=5 then [2,1,2] else
  if t=6 then [0] else
  if t=7 then [2,0] else
  if t=8 then [1,0] else
  if t=9 then [2,1,0] else
  if t=10 then [1,2,0] else
  if t=11 then [2,1,2,0] else
  if t=12 then [0,1] else
  if t=13 then [2,0,1] else
  if t=14 then [1,0,1] else
  if t=15 then [2,1,0,1] else
  if t=16 then [1,2,0,1] else
  if t=17 then [2,1,2,0,1] else
  if t=18 then [0,1,2] else
  if t=19 then [2,0,1,2] else
  if t=20 then [1,0,1,2] else
  if t=21 then [2,1,0,1,2] else
  if t=22 then [1,2,0,1,2] else
  [2,1,2,0,1,2]
def no (p:Quad) :=
 let d := 9*p.b+3*p.c+p.d
 if d<3 then d else if d<9 then d-1 else d-4
def tariff (p:Quad) :=
  let t:=no p
  if t=0 then 1275936 else
  if t=1 then 955442 else
  if t=2 then 766705 else
  if t=3 then 404680 else
  if t=4 then 461744 else
  if t=5 then 61461 else
  if t=6 then 112861 else
  if t=7 then 24792 else
  if t=8 then 262901 else
  if t=9 then 1219905 else
  if t=10 then 974123 else
  if t=11 then 1369133 else
  if t=12 then 755440 else
  909954
def label (p:Quad) : Nat :=
  let t:=no p
  if t=0 then 0x137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820137820 else
  if t=1 then 0x129d41129d41129d41129d41129d41129d4100f01500f0150bb2f10e94320bb2f10e943200f01500f0150bb2f10e94320bb2f10e943200f01500f0150bb2f10e94320bb2f10e9432 else
  if t=2 then 0xf01500f0150bb2f10e94320bb2f10e9432129d41129d41129d41129d41129d41129d410bb2f10e943200f01500f0150e94320bb2f10bb2f10e943200f01500f0150e94320bb2f1 else
  if t=3 then 0x62cc8062cc801b8dd0402f501b8dd0402f5062cc8062cc801b8dd0402f501b8dd0402f50402f501b8dd0402f501b8dd062cc8062cc80402f501b8dd0402f501b8dd062cc8062cc8 else
  if t=4 then 0xde2820de2820b86f00edd2b0b86f00edd2b0de2820de2820b86f00edd2b0b86f00edd2b14e42d0060d814e42d0060d8070bb0070bb014e42d0060d814e42d0060d8070bb0070bb0 else
  if t=5 then 0xbb2f10e943200f01500f0150e94320bb2f10bb2f10e943200f01500f0150e94320bb2f1129d41129d41129d41129d41129d41129d410e94320bb2f10e94320bb2f100f01500f015 else
  if t=6 then 0x1b8dd0402f5062cc8062cc80402f501b8dd0402f501b8dd0402f501b8dd062cc8062cc8062cc8062cc801b8dd0402f501b8dd0402f501b8dd0402f5062cc8062cc80402f501b8dd else
  if t=7 then 0xb86f00edd2b0de2820de2820edd2b0b86f014e42d0060d814e42d0060d8070bb0070bb00de2820de2820b86f00edd2b0b86f00edd2b0060d814e42d070bb0070bb014e42d0060d8 else
  if t=8 then 0x402f501b8dd0402f501b8dd062cc8062cc801b8dd0402f5062cc8062cc80402f501b8dd01b8dd0402f5062cc8062cc80402f501b8dd062cc8062cc801b8dd0402f501b8dd0402f5 else
  if t=9 then 0xe94320bb2f10e94320bb2f100f01500f0150e94320bb2f10e94320bb2f100f01500f0150e94320bb2f10e94320bb2f100f01500f015129d41129d41129d41129d41129d41129d41 else
  if t=10 then 0xedd2b0b86f00edd2b0b86f00de2820de2820060d814e42d070bb0070bb014e42d0060d80060d814e42d070bb0070bb014e42d0060d80de2820de2820b86f00edd2b0b86f00edd2b else
  if t=11 then 0x14e42d0060d814e42d0060d8070bb0070bb00b86f00edd2b0de2820de2820edd2b0b86f00b86f00edd2b0de2820de2820edd2b0b86f0070bb0070bb00060d814e42d0060d814e42d else
  if t=12 then 0x60d814e42d070bb0070bb014e42d0060d80edd2b0b86f00edd2b0b86f00de2820de282070bb0070bb00060d814e42d0060d814e42d0b86f00edd2b0de2820de2820edd2b0b86f0 else
  0x70bb0070bb00060d814e42d0060d814e42d070bb0070bb00060d814e42d0060d814e42d0edd2b0b86f00edd2b0b86f00de2820de2820edd2b0b86f00edd2b0b86f00de2820de282
def vote (xs:List Quad) := total xs label
def fee (xs:List Quad) := total xs tariff
def sector (x:Nat) :=
  let j1:=if x < pp (0 + 16) then 0 else 0+16
  let j2:=if x < pp (j1 + 8) then j1 else j1+8
  let j3:=if x < pp (j2 + 4) then j2 else j2+4
  let j4:=if x < pp (j3 + 2) then j3 else j3+2
  let j5:=if x < pp (j4 + 1) then j4 else j4+1
  j5
def ballot (x:Nat) :=
 let u:=panel 24 half
 let v:=x+u-panel 24 (cell x 0)
 sector ((v ^^^ u) &&& u)%24
def loses (xs:List Quad) :=
 let v:=vote xs
 decide (cell v (ballot v)<cell v 0)

theorem labels {p:Quad} (m:p∈palette) :
   (label p &&& panel 24 (2^21-1))=label p := by
  have x:palette.all (fun t => (label t &&& panel 24 (2^21-1))==label t)=true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp x p m)
theorem labelBound {p:Quad} (m:p∈palette) : bounded (label p) 2097151 := by
  exact clean (labels m) (by decide)
theorem rates {p:Quad} (m:p∈palette) :
    cell (label p) 0=tariff p ∧
    ∀ j:Fin 24,cell (label p) j.val=tariff (paint (perm (path j.val) p)) := by
  have data : palette.all (fun p=> decide (cell (label p) 0=tariff p ∧
      ∀ j:Fin 24,cell (label p) j.val=tariff (paint (perm (path j.val) p))))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp data _ m)
theorem rollVote {xs:List Quad} (ok:xs⊆palette) (len:xs.length≤5) :
    bounded (vote xs) (xs.length*2097151) ∧
      ∀ i,cell (vote xs) i=total xs (fun t=>cell (label t) i) := by
  induction xs with
  | nil =>
    rw [vote,total_nil];exact ⟨fun i=>by simp [cell],fun _=>by simp [cell]⟩
  | cons a l ih =>
    rw [List.length_cons] at len
    obtain ⟨p,b⟩:=List.cons_subset.mp ok
    obtain ⟨g,e⟩:=ih b (by omega)
    obtain ⟨q,r⟩:=OldPacket.block (labelBound p) g (by unfold base;omega)
    rw [show vote (a::l)=label a+vote l from total_cons _ _ _]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
    exact ⟨q,fun i=>by rw [r,e,total_cons]⟩
theorem orient {xs:List Quad} (h:xs⊆palette) (l:xs.length=5) (cut:loses xs=true) :
    ∃ j,fee ((xs.map (perm j)).map paint)<fee xs := by
  let b:=ballot (vote xs)
  have c:b<24:=Nat.mod_lt _ (by decide)
  have v:cell (vote xs) b<cell (vote xs) 0 := of_decide_eq_true cut
  have e:=(rollVote h (by omega)).2
  rw [e,e] at v
  refine ⟨path b,?_⟩
  have a:total xs (fun t=>cell (label t) 0)=fee xs:=total_eq _ _ _ (fun _ m=>(rates (h m)).1)
  have t:total xs (fun t=>cell (label t) b)=fee ((xs.map (perm (path b))).map paint) := by
    rw [fee,show total ((xs.map (perm (path b))).map paint) tariff=
        total xs (fun t=>tariff (paint (perm (path b) t))) by simp [total,Function.comp_def]]
    exact total_eq _ _ _ (fun _ m=>(rates (h m)).2 ⟨b,c⟩)
  rwa [a,t] at v

end K3.OldSheet
