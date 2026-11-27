import CliffAuto.CasesO5.O50VoronoiCoordinates

/-!
# Squared-distance form of the `𝒪_{5,0}` Voronoi inequalities

This is a supporting bridge for `L7786-proposition` (auto-tex L7596) and
`L7795-proposition` (auto-tex L7605). It combines the four-dimensional
fundamental domain from `cor:O4-F` with the integer scalar coordinate.
-/

namespace CliffAuto.CasesO5.O50VoronoiDistance

open Matrix
open CliffAuto.CasesO4.O4F
open CliffAuto.CasesO5.O50Hemisphere
open CliffAuto.CasesO5.O50VoronoiCoordinates
open CliffAuto.Mobius.Inverses

/-- The four-dimensional Voronoi inequality, written as a squared-distance
inequality for the coordinate lattice. -/
theorem F_sq_le_sq_sub {z : Fin 4 → ℝ} (hz : z ∈ CliffAuto.CasesO4.O4FCor.F)
    {w : Fin 4 → ℝ} (hw : w ∈ Λ) :
    (∑ i, (z i) ^ 2) ≤ ∑ i, (z i - w i) ^ 2 := by
  have h := CliffAuto.CasesO4.O4FVoronoiBridge.F_subset_Vor hz w hw
  change 2 * (z ⬝ᵥ w) ≤ w ⬝ᵥ w at h
  have hid : (∑ i, (z i - w i) ^ 2) =
      (∑ i, (z i) ^ 2) - 2 * (z ⬝ᵥ w) + (w ⬝ᵥ w) := by
    calc
      (∑ i, (z i - w i) ^ 2) =
          ∑ i, ((z i) ^ 2 - 2 * z i * w i + (w i) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (∑ i, (z i) ^ 2) - 2 * (z ⬝ᵥ w) + (w ⬝ᵥ w) := by
            simp only [dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.mul_sum]
            ring
  rw [hid]
  linarith

/-- The printed closed domain's real coordinates are closest to zero among
all points of `ℤ ⊕ Λ'`. -/
theorem sqE_nearest {y ν : E 4} (hy0 : y.1 ∈ Set.Icc 0 (1 / 2))
    (hyF : y.2 ∈ CliffAuto.CasesO4.O4FCor.F) (hν : InL ν) :
    sqE y ≤ sqE (y - ν) := by
  obtain ⟨n, hn⟩ := hν.1
  have hs := scalar_nearest_int hy0 n
  have hv := F_sq_le_sq_sub hyF (inL_tail_mem_Λ hν)
  unfold sqE
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  rw [hn]
  linarith

#print axioms F_sq_le_sq_sub
#print axioms sqE_nearest

end CliffAuto.CasesO5.O50VoronoiDistance
