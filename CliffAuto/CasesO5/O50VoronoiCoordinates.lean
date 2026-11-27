import CliffAuto.CasesO4.O4FVoronoiBridge
import CliffAuto.CasesO5.O50Hemisphere

/-!
# Coordinate lemmas for the `𝒪_{5,0}` Voronoi bridge

For the unlabelled proposition at auto-tex L7596 (`L7786-proposition`) and the
hemisphere proposition at L7605 (`L7795-proposition`), these lemmas identify the
scalar and four-dimensional lattice inequalities needed to show that the
printed closed fundamental domain lies in the Voronoi cell of zero.
-/

namespace CliffAuto.CasesO5.O50VoronoiCoordinates

open CliffAuto.CasesO4.O4F
open CliffAuto.CasesO5.O50Hemisphere
open CliffAuto.Mobius.Inverses

/-- The interval `[0, 1/2]` is the Voronoi cell of zero for the integer lattice. -/
theorem scalar_nearest_int {t : ℝ} (ht : t ∈ Set.Icc 0 (1 / 2)) (n : ℤ) :
    t ^ 2 ≤ (t - (n : ℝ)) ^ 2 := by
  rcases le_or_gt n 0 with hn | hn
  · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hnr, sq_nonneg (n : ℝ)]
  · have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h0 : 0 ≤ (n : ℝ) := by linarith
    have h1 : 0 ≤ (n : ℝ) - 2 * t := by linarith [ht.2]
    nlinarith [mul_nonneg h0 h1]

/-- The four-dimensional component of `ℤ ⊕ Λ'` belongs to the lattice `Λ`
used in `O4F.Vor`. -/
theorem inL_tail_mem_Λ {y : E 4} (hy : InL y) : y.2 ∈ Λ := by
  obtain ⟨_, m, hm, hpar⟩ := hy
  exact ⟨m, (fun i => ⟨(m i - m 0) / 2, by have h := hpar i; omega⟩), hm⟩

#print axioms scalar_nearest_int
#print axioms inL_tail_mem_Λ

end CliffAuto.CasesO5.O50VoronoiCoordinates
