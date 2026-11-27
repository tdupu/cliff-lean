import CliffAuto.CasesLarge.C1111O5bNegLift

/-!
# Scalar negation preserves the signed action code

The 1920 Clifford-unit count in the proof of `rem:not-invariant`
(auto tex L7437–7438) can be reduced to an action image once its
fibers are counted. The checked scalar-negative lift acts identically
on the five Clifford-vector basis elements and has the same finite code.
The size of the code image remains open.
-/

namespace CliffAuto.CasesLarge.C1111O5bNegCode

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bNegLift (negOne negOne_mul_val)
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode)

private abbrev U := CU O5b orders.2

private theorem rev_neg (x : A) : Cl.rev (-x) = -Cl.rev x := by
  funext j
  simp only [Cl.rev, Cl.neg_apply]
  split_ifs <;> simp

private theorem action_neg (u : U) (k : Fin 5) :
    (((negOne * u : U) : Aˣ) : A) * E k * Cl.rev (((negOne * u : U) : Aˣ) : A) =
      ((u : Aˣ) : A) * E k * Cl.rev ((u : Aˣ) : A) := by
  simp only [negOne_mul_val, rev_neg]
  noncomm_ring

private theorem code_components (u : U) (k : Fin 5) :
    sig (negOne * u) k = sig u k ∧ sgn (negOne * u) k = sgn u k := by
  have hrepr : sgn (negOne * u) k • E (sig (negOne * u) k) =
      sgn u k • E (sig u k) := by
    rw [← (sgn_spec (negOne * u) k).2, ← (sgn_spec u k).2]
    exact action_neg u k
  exact smul_E_inj (sign_sq (sgn_spec (negOne * u) k).1) hrepr

/-- Every scalar-negative lift has the same finite signed-permutation code. -/
theorem bitCode_neg (u : U) : bitCode (negOne * u) = bitCode u := by
  apply Prod.ext
  · apply Equiv.ext
    intro k
    change sig (negOne * u) k = sig u k
    exact (code_components u k).1
  · funext k
    change (decide (sgn (negOne * u) k = 1) : Bool) = decide (sgn u k = 1)
    rw [(code_components u k).2]

#print axioms CliffAuto.CasesLarge.C1111O5bNegCode.bitCode_neg

end CliffAuto.CasesLarge.C1111O5bNegCode
