import CliffAuto.CasesO5.O50VoronoiDistance
import CliffAuto.CasesO5.O50FdInf

/-!
# The printed `𝒪_{5,0}` domain lies in the zero Voronoi cell

This connects the closed domain of `L7786-proposition` (auto-tex L7596) to the
Voronoi hypothesis of `L7795-proposition` (auto-tex L7605). The map from five
real coordinates into Clifford vectors is the standard scalar-plus-vector map
`vec 4`; compatibility with the separate blade-model real-coordinate map is
recorded as a further bridge obligation.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses

namespace CliffAuto.CasesO5.O50VoronoiInclusion

open CliffAuto.CasesO5.O50Hemisphere
open CliffAuto.CasesO5.O50VoronoiDistance

/-- Every printed closed-domain point is closest to zero among the Clifford
vectors of the `𝒪_{5,0}` order, in the scalar-plus-vector coordinate model. -/
theorem Dclosed_mem_voronoi0 {x : Fin 5 → ℝ}
    (hx : x ∈ CliffAuto.CasesO5.O50FdInf.Dclosed) :
    vec 4 (x 0, Fin.tail x) ∈ voronoi0 := by
  refine ⟨CliffAuto.Mobius.AffineMoebius.vec_mem_Vec _, ?_⟩
  intro ν hν
  obtain ⟨r, w, hrw⟩ := (mem_Vec_iff (Q 4) ν).1 hν.2
  have hνeq : ν = vec 4 (r, w) := by rw [hrw]; rfl
  have hL : InL ((r, w) : E 4) := inL_of_mem (hνeq ▸ hν.1)
  have hd := sqE_nearest (y := ((x 0, Fin.tail x) : E 4)) (ν := (r, w)) hx.1 hx.2 hL
  rw [hνeq, ← map_sub, normSq_vec4, normSq_vec4]
  exact hd

#print axioms Dclosed_mem_voronoi0

end CliffAuto.CasesO5.O50VoronoiInclusion
