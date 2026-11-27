import CliffAuto.CasesLarge.C1111O5bFixedDiagonal
import CliffAuto.CasesLarge.C1111UnitNorm
import CliffAuto.CasesLarge.C1111NormCount

/-!
# Exclusion of the signed transposition code

The count of 1920 Clifford units of `𝒪_{5,!}` in the proof of
`rem:not-invariant` (auto tex L7437–L7438) requires an upper bound on
its signed action codes. This module treats the representative that
swaps basis indices 0 and 1, reverses the sign at 0, and leaves the
other signs positive. The linear equations leave only coordinates
0 and 1, and norm one would require a rational square root of 1/2.
-/

namespace CliffAuto.CasesLarge.C1111O5bSignedSwap

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bLinearAction (linear_action)
open CliffAuto.CasesLarge.C1111O5bFixedDiagonal (diagonal_zero_of_fix)

private abbrev U := CU O5b orders.2
private def swap01 : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]

/-- No concrete oddball Clifford unit realizes the signed swap code. -/
theorem no_signed_swap (u : U)
    (hperm : ∀ k : Fin 5, sig u k = swap01 k)
    (hscalar : sgn u 0 = -1)
    (hother : ∀ k : Fin 5, k ≠ 0 → sgn u k = 1) : False := by
  let x : A := ((u : Aˣ) : A)
  have hfix : ∀ k : Fin 5, 2 ≤ k.val → x * E k = E k * Cl.par x := by
    intro k hk
    have hp : swap01 k = k := by
      have hall : ∀ j : Fin 5, 2 ≤ j.val → swap01 j = j := by decide +kernel
      exact hall k hk
    have hs := hother k (by omega)
    simpa [x, hperm k, hp, hs] using linear_action u k
  have hzero : ∀ a : Fin 16, 2 ≤ a.val → x a = 0 :=
    fun a ha => diagonal_zero_of_fix x hfix a ha
  have hE0 : E 0 = (1 : A) := by decide +kernel
  have hpar1 : (Cl.par x) 1 = -x 1 := by
    have hg : CliffCases.grade 4 1 % 2 ≠ 0 := by decide +kernel
    simp [Cl.par, hg]
  have hc11 : bladeCoef 4 G 1 1 = (-1 : ℚ) := by decide +kernel
  have h0 : x * E 0 = ((-1 : ℚ) • E 1) * Cl.par x := by
    simpa [x, hperm 0, hscalar, swap01] using linear_action u 0
  have h01 : x 0 = -x 1 := by
    have h0a := congrFun h0 (0 : Fin 16)
    rw [hE0, mul_one, smul_mul_assoc, E] at h0a
    simp only [Cl.smul_apply] at h0a
    rw [blade_mul_apply] at h0a
    simpa [vi, hc11, hpar1, Cl.smul_apply] using h0a
  have hmem : x ∈ cliffordUnits O5b :=
    (coe_CU_iff O5b orders.2 _).2 ⟨u, u.2, rfl⟩
  have hnorm := CliffAuto.CasesLarge.C1111UnitNorm.unit_norm5b hmem
  have hsum : (∑ a : Fin 16, x a * x a) = 1 := by
    have hh := congrFun hnorm (0 : Fin 16)
    rw [CliffAuto.CasesLarge.C1111NormCount.scalar_coord] at hh
    simpa [show (1 : A) 0 = 1 from rfl] using hh
  have hsum2 : (∑ a : Fin 16, x a * x a) = x 0 * x 0 + x 1 * x 1 := by
    classical
    have hs : (∑ a ∈ ({0, 1} : Finset (Fin 16)), x a * x a) =
        (∑ a : Fin 16, x a * x a) := by
      apply Finset.sum_subset (by simp)
      intro a _ ha
      have hne : a ≠ 0 ∧ a ≠ 1 := by simpa using ha
      have hz := hzero a (by omega)
      simp [hz]
    rw [← hs]
    simp
  have hsq : 2 * (x 0)^2 = (1 : ℚ) := by
    rw [hsum2] at hsum
    have h10 : x 1 = -x 0 := by linarith
    rw [h10] at hsum
    nlinarith [hsum]
  have hnot : ¬ IsSquare (1 / 2 : ℚ) := by norm_num
  apply hnot
  refine ⟨x 0, ?_⟩
  nlinarith [hsq]

#print axioms CliffAuto.CasesLarge.C1111O5bSignedSwap.no_signed_swap

end CliffAuto.CasesLarge.C1111O5bSignedSwap
