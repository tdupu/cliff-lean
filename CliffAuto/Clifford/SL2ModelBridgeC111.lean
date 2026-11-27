import CliffAuto.CasesLarge.C111
import CliffAuto.Clifford.SL2ModelBridge

/-!
# `CasesLarge/C111.SL2` is `IsSL2O` / `glgSL2` (NIGHT-QUEUE item 2)

This file imports `CasesLarge/C111.lean`, which contains `sorry`s, because it states results
about `CliffCases.C111.SL2` itself. The theorems here use none of those `sorry`s: their
`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

`C111.SL2` and `C111.IsCliffordOrZero` are definitionally the verbatim copies `SL2B` and
`IsCliffordOrZeroB` of `SL2ModelBridge`. The two copies of the Hermite basis of `𝒪₄`
(`C111.O4` and `O4Euclidean.O4L`) are also equal by `rfl`. The bridge theorems of
`SL2BladeBridge` then transfer directly.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-12, working for Taylor Dupuy. The proofs are checked by the Lean kernel.
No human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.SL2BladeBridge

open CliffCases CliffAuto.Orders.ClosedUnderConj CliffAuto.CasesO4.O4Euclidean

theorem c111_isCliffordOrZero_eq : CliffCases.C111.IsCliffordOrZero = IsCliffordOrZeroB := rfl

theorem c111_SL2_eq (L : AddSubgroup A) : CliffCases.C111.SL2 L = SL2B L := rfl

theorem c111_O4_eq : CliffCases.C111.O4 = O4L := rfl

/-- `C111.SL2 L` is `SL₂(𝒪)` of `def:clifford-bianchi-groups` (auto-tex L462) in the `IsSL2O`
form, for any subring `O` of `Clf(ℚ³, x₁²+x₂²+x₃²)` matched with `L` by `O4Euclidean.Φ`. -/
theorem c111_mem_SL2_iff {L : AddSubgroup A} {O : Subring K} (hOL : ∀ x, x ∈ O ↔ Φ x ∈ L)
    (M : M2 3 G) :
    M ∈ CliffCases.C111.SL2 L ↔ IsSL2O (CliffAuto.Orders.EuclideanOrders.sumSq 3) O (toMat M) :=
  mem_SL2B_iff hOL M

/-- The same in the long `def:gl2` form (auto-tex L1636). -/
theorem c111_mem_SL2_iff_glgSL2 {L : AddSubgroup A} {O : Subring K}
    (hOL : ∀ x, x ∈ O ↔ Φ x ∈ L) (M : M2 3 G) :
    M ∈ CliffCases.C111.SL2 L ↔
      toMat M ∈ CliffAuto.Clifford.glgSL2 (CliffAuto.Orders.EuclideanOrders.sumSq 3) ∧
        ∀ i j, toMat M i j ∈ O :=
  mem_SL2B_iff_glgSL2 hOL M

/-- `SL₂(𝒪₄)` of `C111` (`prop:index-120`) is `SL₂(𝒪₄)` for `O4Euclidean.O4`. -/
theorem c111_mem_SL2_O4_iff (M : M2 3 G) :
    M ∈ CliffCases.C111.SL2 CliffCases.C111.O4 ↔
      IsSL2O (CliffAuto.Orders.EuclideanOrders.sumSq 3) O4 (toMat M) :=
  mem_SL2B_O4L_iff M

theorem c111_mem_SL2_O4_iff_glgSL2 (M : M2 3 G) :
    M ∈ CliffCases.C111.SL2 CliffCases.C111.O4 ↔
      toMat M ∈ CliffAuto.Clifford.glgSL2 (CliffAuto.Orders.EuclideanOrders.sumSq 3) ∧
        ∀ i j, toMat M i j ∈ O4 :=
  mem_SL2B_O4L_iff_glgSL2 M

end CliffAuto.Clifford.SL2BladeBridge
