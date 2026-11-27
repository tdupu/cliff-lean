import CliffAuto.CasesLarge.C1111O5bRawCode

/-!
# Identity for the computable oddball action code

The 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438) is reduced to a finite signed-code image. This module
identifies the raw code of the identity unit, allowing explicit words
in the sixteen checked row units to be evaluated recursively.
-/

namespace CliffAuto.CasesLarge.C1111O5bRawIdentity

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode)

private abbrev U := CU O5b orders.2

/-- Identity permutation with five positive signs. -/
def rawId : RawCode := (id, fun _ => true)

private theorem sgn_one (k : Fin 5) : sgn (1 : U) k = 1 := by
  have h : (1 : ℚ) • E k = sgn (1 : U) k • E (sig (1 : U) k) := by
    rw [← (sgn_spec 1 k).2]
    simp [rev_one]
  exact (smul_E_inj one_ne_zero h).2.symm

/-- The identity Clifford unit has the identity permutation and all positive signs. -/
theorem rawCode_one : rawCode (1 : U) = rawId := by
  apply Prod.ext
  · funext k
    change psi (1 : U) k = k
    rw [map_one]
    rfl
  · funext k
    change (decide (sgn (1 : U) k = 1) : Bool) = true
    rw [sgn_one]
    rfl

#print axioms CliffAuto.CasesLarge.C1111O5bRawIdentity.rawCode_one

end CliffAuto.CasesLarge.C1111O5bRawIdentity
