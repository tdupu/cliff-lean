import CliffAuto.CasesO5.O50VoronoiInclusion
import CliffAuto.CasesO5.O50Bridge

/-!
# Real-coordinate compatibility for the `𝒪_{5,0}` Voronoi bridge

The domain at auto-tex L7596 (`L7786-proposition`) uses the blade-model
coordinates `(x₀,…,x₄)` on `1,i₁,…,i₄`; the hemisphere proposition at L7605
(`L7795-proposition`) uses the Clifford-vector model `C 4`. This file checks
that the real-linear extension `O50Bridge.Θr` maps the five blade coordinates
to the scalar-plus-vector encoding used by `O50Hemisphere.voronoi0`.
-/

open CliffCases CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses

namespace CliffAuto.CasesO5.O50VoronoiModelBridge

open CliffAuto.CasesO5.O50Bridge
open CliffAuto.CasesO5.O50Hemisphere
open CliffAuto.CasesO5.O50VoronoiInclusion

/-- The coefficients of the real blade vector `x₀ + x₁i₁ + ⋯ + x₄i₄`. -/
def realVecCoeffs (x : Fin 5 → ℝ) : Fin (2 ^ 4) → ℝ :=
  x 0 • Pi.single 0 1 + ∑ j : Fin 4, x j.succ • Pi.single (pw j) 1

/-- The real-linear order bridge agrees with the Clifford-vector coordinate
map on the five-dimensional vector subspace. -/
theorem Θr_realVecCoeffs (x : Fin 5 → ℝ) :
    Θr (realVecCoeffs x) = vec 4 (x 0, Fin.tail x) := by
  have hw : Fin.tail x = ∑ j : Fin 4, x j.succ • Pi.single j 1 := by
    funext i
    change x i.succ = _
    simp [Finset.sum_apply, Pi.single_apply]
  rw [realVecCoeffs, map_add, map_smul, map_sum, Θr_single]
  rw [vec_apply, hw, map_sum, Algebra.algebraMap_eq_smul_one]
  congr 1
  · congr 1
    change Θ (Cl.blade (0 : Fin (2 ^ 4)).val) = 1
    rw [blade_zero, map_one]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Θr_single, map_smul]
    congr 1
    exact Θ_gen j

/-- The printed closed domain lies in the zero Voronoi cell after the checked
real-linear identification of the two Clifford models. -/
theorem Dclosed_mem_voronoi0_Θr {x : Fin 5 → ℝ}
    (hx : x ∈ CliffAuto.CasesO5.O50FdInf.Dclosed) :
    Θr (realVecCoeffs x) ∈ voronoi0 := by
  rw [Θr_realVecCoeffs]
  exact Dclosed_mem_voronoi0 hx

#print axioms Θr_realVecCoeffs
#print axioms Dclosed_mem_voronoi0_Θr

end CliffAuto.CasesO5.O50VoronoiModelBridge
