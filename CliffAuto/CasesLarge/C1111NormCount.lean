import CliffAuto.CasesLarge.C1111

/-!
# A norm bound for the C1111 Clifford-unit enumeration

The manuscript computes the Clifford-unit group orders 1152 and 1920 in the
proof of `rem:not-invariant` (auto tex L7437–7438), and repeats the second
order in `sec:c5-oddball` (L7460). This file supplies the first reduction for
a finite count: in the concrete `(-1,-1,-1,-1)` model, the scalar coordinate
of `x * conj x` is the Euclidean sum of squares of all 16 blade coordinates.
It does not assert the unit-group cardinalities.
-/

namespace CliffAuto.CasesLarge.C1111NormCount

open CliffCases CliffCases.C1111

/-- Sign of Clifford conjugation on the 16 blades. -/
def conjSign : Fin 16 → ℤ :=
  ![1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1]

private def conjSignFormula (a : Fin 16) : ℚ :=
  if (CliffCases.grade 4 a.val * (CliffCases.grade 4 a.val - 1) / 2) % 2 = 0 then
    (if CliffCases.grade 4 a.val % 2 = 0 then 1 else -1)
  else -(if CliffCases.grade 4 a.val % 2 = 0 then 1 else -1)

private theorem conjSignFormula_eq :
    ∀ a : Fin 16, conjSignFormula a = (conjSign a : ℚ) := by
  decide +kernel

theorem conj_apply (x : A) (a : Fin 16) :
    (Cl.conj x) a = (conjSign a : ℚ) * x a := by
  rw [← conjSignFormula_eq a]
  simp only [Cl.conj, Cl.rev, Cl.par, conjSignFormula]
  split_ifs <;> ring

theorem bladeCoef_diag :
    ∀ a : Fin 16, bladeCoef 4 G a.val a.val = (conjSign a : ℚ) := by
  decide +kernel

/-- The scalar coordinate of `x x̄` is positive definite. -/
theorem scalar_coord (x : A) :
    (x * Cl.conj x) 0 = ∑ a : Fin 16, x a * x a := by
  rw [Cl.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 : a ^^^ (0 : Fin 16) = a := by fin_cases a <;> rfl
  rw [h0, conj_apply, bladeCoef_diag]
  fin_cases a <;> simp [conjSign]

#print axioms CliffAuto.CasesLarge.C1111NormCount.scalar_coord

end CliffAuto.CasesLarge.C1111NormCount
