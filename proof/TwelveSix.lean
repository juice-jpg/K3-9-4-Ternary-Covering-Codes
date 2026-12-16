import TwelveBound
import TwelveCheck02
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
open K3.Nine K3.Ten

theorem noTwelveMedium (bs : Mixed) (pr : Proper 6 bs) (caps : Caps 2 3 bs)
    (cov : mixedCover 6 bs) (n : bs.length=12) : False := by
  have none : 0=num 4 bs := by
    by_cases pos : 0<num 4 bs
    · obtain ⟨x,h,g⟩ := found pos
      have k := caps x h;omega
    · omega
  have cs : Caps 2 4 bs := fun x m => by have y := caps x m;omega
  have x := blocked none (by decide) Q0.passed pr cs cov n
  change 13 ≤ num 3 bs + 2*0 at x
  have v := digits bs (fun z m => by have p := cs z m;omega)
  omega
end K3.OldTwelve
namespace K3
theorem sixLower13 : LowerBound 6 2 13 := by
  apply lower_of_exact (m:=12) (by decide)
  intro cs good _ n cv
  let bs := cs.map (fun z => (z,3))
  apply OldTwelve.noTwelveMedium bs _ _ _ (by simp [bs,n])
  · intro p m
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
    exact good x k
  · intro p m
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
    change 2≤3 ∧ 3≤3
    decide
  · intro t ht
    obtain ⟨x,m,h⟩ := cv t ht
    exact ⟨(x,3),List.mem_map.mpr ⟨x,m,rfl⟩,by change dist 6 x t<3;omega⟩
#print axioms sixLower13
end K3
#check K3.sixLower13
