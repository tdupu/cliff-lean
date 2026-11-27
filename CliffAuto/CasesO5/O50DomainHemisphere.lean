import CliffAuto.CasesO5.O50VoronoiModelBridge

/-!
# The `𝒪_{5,0}` fundamental domain and the unit hemisphere

This combines `L7786-proposition` (auto-tex L7596) and `L7795-proposition`
(auto-tex L7605): the printed closed horizontal domain is in the zero Voronoi
cell, so the existing hemisphere theorem applies to points above it. The
explicit five-coordinate map below drops the height coordinate of a point of
`ℋ⁶`, and the `Θr` equation checks the blade-model interpretation.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain

namespace CliffAuto.CasesO5.O50DomainHemisphere

open CliffAuto.CasesO5.O50Hemisphere
open CliffAuto.CasesO5.O50Bridge
open CliffAuto.CasesO5.O50VoronoiModelBridge

/-- The scalar and four vector coordinates of a point of `ℋ⁶`, omitting its
height coordinate. -/
def horizontalCoords (x : E (4 + 1)) : Fin 5 → ℝ :=
  Fin.cons x.1 (Fin.init x.2)

/-- The hemisphere model's horizontal Clifford vector equals the real-linear
image of the blade-model coordinates. -/
theorem zpart_eq_Θr (x : E (4 + 1)) :
    zpart x = Θr (realVecCoeffs (horizontalCoords x)) := by
  rw [Θr_realVecCoeffs]
  rfl

/-- A point under any nontrivial cusp hemisphere and above the printed closed
fundamental domain is under the unit hemisphere `B(0)`. -/
theorem O50_only_B0_above_Dclosed {μ lam : C 4} (hu : RightUnimodular O50 μ lam)
    (ha : Ring.inverse μ * lam ∈ Vec (Q 4)) (hμ : μ ≠ 0) {x : E (4 + 1)}
    (hx : x ∈ underB (Ring.inverse μ * lam) (1 / Real.sqrt (normSq (ι := Fin 4) μ)))
    (hD : horizontalCoords x ∈ CliffAuto.CasesO5.O50FdInf.Dclosed) :
    x ∈ underB 0 1 := by
  apply O50_only_B0 hu ha hμ hx
  rw [zpart_eq_Θr]
  exact Dclosed_mem_voronoi0_Θr hD

#print axioms zpart_eq_Θr
#print axioms O50_only_B0_above_Dclosed

end CliffAuto.CasesO5.O50DomainHemisphere
