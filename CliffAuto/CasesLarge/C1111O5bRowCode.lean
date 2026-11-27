import CliffAuto.CasesLarge.C1111O5bRowAction

/-!
# Computable codes for the sixteen oddball-order basis units

The 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438) reduces to counting the signed-code image. This file
identifies the codes of the sixteen checked lattice-basis units with
the explicit table in `C1111O5bRowAction`. Their generated image
size is a separate finite certificate.
-/

namespace CliffAuto.CasesLarge.C1111O5bRowCode

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bGenerators (generators)
open CliffAuto.CasesLarge.C1111O5bBitCode (SignedCode bitCode)
open CliffAuto.CasesLarge.C1111O5bRowAction (rowTarget rowPositive row_action)

private theorem rowTarget_injective (i : Fin 16) : Function.Injective (rowTarget i) := by
  revert i
  decide +kernel

/-- The finite signed code given by the explicit row-action table. -/
noncomputable def rowCode (i : Fin 16) : SignedCode :=
  (Equiv.ofBijective (rowTarget i)
    (Finite.injective_iff_bijective.1 (rowTarget_injective i)), rowPositive i)

private theorem row_components (i : Fin 16) (k : Fin 5) :
    sig (generators i) k = rowTarget i k ∧
      sgn (generators i) k = (if rowPositive i k then (1 : ℚ) else -1) := by
  have h : sgn (generators i) k • E (sig (generators i) k) =
      (if rowPositive i k then (1 : ℚ) else -1) • E (rowTarget i k) := by
    rw [← (sgn_spec (generators i) k).2]
    exact row_action i k
  exact smul_E_inj (sign_sq (sgn_spec (generators i) k).1) h

/-- Each explicit row unit has exactly the computable table code. -/
theorem bitCode_generator (i : Fin 16) : bitCode (generators i) = rowCode i := by
  apply Prod.ext
  · apply Equiv.ext
    intro k
    change sig (generators i) k = rowTarget i k
    exact (row_components i k).1
  · funext k
    change (decide (sgn (generators i) k = 1) : Bool) = rowPositive i k
    rw [(row_components i k).2]
    cases h : rowPositive i k <;> simp [h] <;> norm_num

#print axioms CliffAuto.CasesLarge.C1111O5bRowCode.bitCode_generator

end CliffAuto.CasesLarge.C1111O5bRowCode
