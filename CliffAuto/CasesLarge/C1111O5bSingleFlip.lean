import CliffAuto.CasesLarge.C1111O5bLinearAction

/-!
# Exclusion of one signed-code representative

The 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–L7438) requires excluding signed codes outside the checked
960-code lower bound. This file treats the code that fixes every
basis index and flips only the scalar basis element.
-/

namespace CliffAuto.CasesLarge.C1111O5bSingleFlip

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bLinearAction (linear_action)

private abbrev U := CU O5b orders.2

/-- For an odd blade, choose a generator contained in its bitmask. -/
private def oddWitness : Fin 16 → Fin 4 :=
  ![0, 0, 1, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0]

/-- The selected generator commutes with an odd blade, with coefficient `-1`. -/
private theorem odd_coefficients : ∀ a : Fin 16,
    CliffCases.grade 4 a.val % 2 ≠ 0 →
      bladeCoef 4 G a.val (vi (oddWitness a).succ).val = -1 ∧
      bladeCoef 4 G (vi (oddWitness a).succ).val a.val = -1 := by
  decide +kernel

/-- A linear action with only the scalar basis sign flipped has zero lift. -/
theorem single_flip_zero (x : A)
    (h0 : x * E 0 = (-1 : ℚ) • Cl.par x)
    (h : ∀ k : Fin 4, x * E k.succ = E k.succ * Cl.par x) : x = 0 := by
  have h0' : x = -Cl.par x := by
    have hE0 : E 0 = (1 : A) := by decide +kernel
    simpa [hE0] using h0
  funext a
  change x a = 0
  by_cases heven : CliffCases.grade 4 a.val % 2 = 0
  · have he := congrFun h0' a
    simp [Cl.par, heven] at he
    linarith
  · obtain ⟨hc1, hc2⟩ := odd_coefficients a heven
    have hpar : (Cl.par x) a = -x a := by simp [Cl.par, heven]
    have hh := congrFun (h (oddWitness a))
      (a ^^^ vi (oddWitness a).succ)
    simp only [E, mul_blade_apply, blade_mul_apply, xor_cancel_r, xor_cancel_l] at hh
    rw [hc1, hc2, hpar] at hh
    linarith

/-- No oddball Clifford unit acts as the identity permutation with just
the scalar basis sign reversed. -/
theorem no_single_flip (u : U)
    (hperm : ∀ k : Fin 5, sig u k = k)
    (hscalar : sgn u 0 = -1)
    (hother : ∀ k : Fin 4, sgn u k.succ = 1) : False := by
  have h0 : (((u : Aˣ) : A)) * E 0 =
      (-1 : ℚ) • Cl.par (((u : Aˣ) : A)) := by
    have hE0 : E 0 = (1 : A) := by decide +kernel
    simpa [hperm 0, hscalar, hE0] using linear_action u 0
  have h : ∀ k : Fin 4,
      (((u : Aˣ) : A)) * E k.succ =
        E k.succ * Cl.par (((u : Aˣ) : A)) := by
    intro k
    simpa [hperm k.succ, hother k] using linear_action u k.succ
  have hz := single_flip_zero (((u : Aˣ) : A)) h0 h
  exact (Units.ne_zero (u : Aˣ)) hz

#print axioms CliffAuto.CasesLarge.C1111O5bSingleFlip.single_flip_zero
#print axioms CliffAuto.CasesLarge.C1111O5bSingleFlip.no_single_flip

end CliffAuto.CasesLarge.C1111O5bSingleFlip
