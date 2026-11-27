import CliffAuto.CasesLarge.C1111O5bNegCode

/-!
# Exact fibers of the oddball Clifford-unit action code

The 1920-unit count quoted in `rem:not-invariant` (auto tex L7437–7438)
reduces to counting the image of a finite signed-permutation code. Each
realized code has exactly two Clifford-unit lifts, differing by scalar `-1`.
This does not count the image, so it does not establish the 1920-unit claim.
-/

namespace CliffAuto.CasesLarge.C1111O5bTwoLifts

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode bitCode_fibers)
open CliffAuto.CasesLarge.C1111O5bNegLift (negOne negOne_mul_val negOne_mul_ne)
open CliffAuto.CasesLarge.C1111O5bNegCode (bitCode_neg)

private abbrev U := CU O5b orders.2

/-- Two oddball Clifford units have the same finite action code exactly when
they agree or differ by multiplication by scalar `-1`. -/
theorem bitCode_eq_iff (u v : U) :
    bitCode v = bitCode u ↔ v = u ∨ v = negOne * u := by
  constructor
  · intro h
    rcases bitCode_fibers u v h.symm with hpos | hneg
    · left
      apply Subtype.ext
      exact Units.ext hpos
    · right
      apply Subtype.ext
      apply Units.ext
      rw [negOne_mul_val]
      exact hneg
  · rintro (rfl | rfl)
    · rfl
    · exact bitCode_neg u

/-- The fiber over a realized code is the pair of scalar-sign lifts. -/
theorem fiber_eq_pair (u : U) :
    {v : U | bitCode v = bitCode u} = {u, negOne * u} := by
  ext v
  change bitCode v = bitCode u ↔ v = u ∨ v = negOne * u
  exact bitCode_eq_iff u v

/-- Every realized code has exactly two Clifford-unit lifts. -/
theorem fiber_ncard (u : U) :
    ({v : U | bitCode v = bitCode u} : Set U).ncard = 2 := by
  rw [fiber_eq_pair]
  exact Set.ncard_pair (Ne.symm (negOne_mul_ne u))

#print axioms CliffAuto.CasesLarge.C1111O5bTwoLifts.bitCode_eq_iff
#print axioms CliffAuto.CasesLarge.C1111O5bTwoLifts.fiber_eq_pair
#print axioms CliffAuto.CasesLarge.C1111O5bTwoLifts.fiber_ncard

end CliffAuto.CasesLarge.C1111O5bTwoLifts
