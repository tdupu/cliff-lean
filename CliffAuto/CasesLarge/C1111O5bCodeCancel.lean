import CliffAuto.CasesLarge.C1111O5bRawCode

/-!
# Cancellation of oddball signed action codes

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–L7438), the three excluded signed codes must be transported
along the 960 known realized codes. The computable code product is
left cancellative whenever its permutation component is injective.
-/

namespace CliffAuto.CasesLarge.C1111O5bCodeCancel

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode)
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode rawMul rawCode_mul)

private abbrev U := CU O5b orders.2

private theorem decide_eq_right_injective (x y z : Bool)
    (h : decide (x = z) = decide (y = z)) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Left multiplication of raw codes is injective if the left permutation is. -/
theorem rawMul_left_injective (c : RawCode) (hc : Function.Injective c.1) :
    Function.Injective (rawMul c) := by
  intro x y h
  have hp : x.1 = y.1 := by
    funext k
    apply hc
    have hk := congrArg (fun z : RawCode => z.1 k) h
    simpa only [rawMul] using hk
  have hs : x.2 = y.2 := by
    funext k
    have hk := congrArg (fun z : RawCode => z.2 k) h
    simp only [rawMul] at hk
    rw [hp] at hk
    exact decide_eq_right_injective _ _ _ hk
  exact Prod.ext hp hs

/-- A realized Clifford-unit code has a cancellative left action. -/
theorem rawMul_left_injective_unit (u : U) :
    Function.Injective (rawMul (rawCode u)) := by
  apply rawMul_left_injective
  change Function.Injective (psi u)
  exact (psi u).injective

/-- Divide a code equality by a realized Clifford-unit code on the left. -/
theorem rawCode_div_left (u v : U) (c : RawCode)
    (h : rawCode v = rawMul (rawCode u) c) :
    rawCode (u⁻¹ * v) = c := by
  apply rawMul_left_injective_unit u
  calc
    rawMul (rawCode u) (rawCode (u⁻¹ * v)) = rawCode (u * (u⁻¹ * v)) :=
      (rawCode_mul u (u⁻¹ * v)).symm
    _ = rawCode v := by simp
    _ = rawMul (rawCode u) c := h

#print axioms CliffAuto.CasesLarge.C1111O5bCodeCancel.rawMul_left_injective
#print axioms CliffAuto.CasesLarge.C1111O5bCodeCancel.rawCode_div_left

end CliffAuto.CasesLarge.C1111O5bCodeCancel
