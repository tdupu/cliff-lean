import CliffAuto.CasesLarge.C1111O5bLinearAction

/-!
# Fixed imaginary-basis equations for the oddball order

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–L7438), both signed transposition representatives fix the
imaginary basis elements 2, 3, and 4 with positive signs. Their
linear action equations kill all blade coordinates except 0 and 1.
This is a supporting reduction, not the unit count.
-/

namespace CliffAuto.CasesLarge.C1111O5bFixedDiagonal

open CliffCases CliffAuto.CasesO5.NotInvariant

private def diagWitness : Fin 16 → Fin 5 :=
  ![2, 2, 2, 2, 3, 3, 2, 2, 4, 4, 2, 2, 3, 3, 2, 2]

private theorem diagWitness_ge (a : Fin 16) : 2 ≤ (diagWitness a).val := by
  revert a; decide +kernel

private theorem diag_coefficients : ∀ a : Fin 16, 2 ≤ a.val →
    let k := diagWitness a
    let c := bladeCoef 4 G a.val (vi k).val
    let d := bladeCoef 4 G (vi k).val a.val
    let eps : ℚ := if CliffCases.grade 4 a.val % 2 = 0 then 1 else -1
    c = -(eps * d) ∧ c ≠ 0 := by
  decide +kernel

/-- The fixed equations at indices 2, 3, 4 kill all blade coordinates
except the scalar and first imaginary coordinates. -/
theorem diagonal_zero_of_fix (x : A)
    (h : ∀ k : Fin 5, 2 ≤ k.val → x * E k = E k * Cl.par x)
    (a : Fin 16) (ha : 2 ≤ a.val) : x a = 0 := by
  obtain ⟨hcoeff, hcne⟩ := diag_coefficients a ha
  have hpar : (Cl.par x) a =
      (if CliffCases.grade 4 a.val % 2 = 0 then (1 : ℚ) else -1) * x a := by
    by_cases he : CliffCases.grade 4 a.val % 2 = 0 <;> simp [Cl.par, he]
  have hh := congrFun (h (diagWitness a) (diagWitness_ge a))
    (a ^^^ vi (diagWitness a))
  simp only [E] at hh
  rw [mul_blade_apply, blade_mul_apply, xor_cancel_r, xor_cancel_l] at hh
  rw [hpar] at hh
  have heq : x a * bladeCoef 4 G a.val (vi (diagWitness a)).val =
      -(x a * bladeCoef 4 G a.val (vi (diagWitness a)).val) := by
    calc
      x a * bladeCoef 4 G a.val (vi (diagWitness a)).val =
          bladeCoef 4 G (vi (diagWitness a)).val a.val *
            ((if CliffCases.grade 4 a.val % 2 = 0 then (1 : ℚ) else -1) * x a) := hh
      _ = ((if CliffCases.grade 4 a.val % 2 = 0 then (1 : ℚ) else -1) *
          bladeCoef 4 G (vi (diagWitness a)).val a.val) * x a := by ring
      _ = -(bladeCoef 4 G a.val (vi (diagWitness a)).val) * x a := by
            rw [hcoeff]; ring
      _ = -(x a * bladeCoef 4 G a.val (vi (diagWitness a)).val) := by ring
  have hz : x a * bladeCoef 4 G a.val (vi (diagWitness a)).val = 0 := by
    linarith
  exact (mul_eq_zero.mp hz).resolve_right hcne

#print axioms CliffAuto.CasesLarge.C1111O5bFixedDiagonal.diagonal_zero_of_fix

end CliffAuto.CasesLarge.C1111O5bFixedDiagonal
