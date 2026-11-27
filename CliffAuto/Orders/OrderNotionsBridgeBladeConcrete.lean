import CliffAuto.Orders.OrderNotionsBridgeBlade
import CliffAuto.CasesLarge.C1111Fixed
import CliffAuto.CasesLarge.C113Fixed

/-!
# The order notions agree on the C1111 and C113 orders

NIGHT-QUEUE item 15, concrete part. Using `Orders/OrderNotionsBridgeBlade.lean`:

* C1111 (`Cl 4 (-1,-1,-1,-1)`, orders `CliffCases.C1111.O50`, `O5b`): `C1111_isOrder`,
  `C1111_isMaximalOrder` (as subrings of the model), and `C1111_orderImage_isOrder`,
  `C1111_orderImage_isMaximalOrder` (images in `Clf (x₁² + ⋯ + x₄²)` through `bladeEquiv`,
  i.e. the subrings `BladeUnitsBridge.orderImage (hd_negOne 4) …` used by
  `BladeUnitsConcrete`).
* C113 (`Cl 3 (-1,-1,-3)`, orders `CliffCases.C113.B0`, `B1`, `B2`, `AA`): `C113_isOrder`,
  `C113_isMaximalOrder`, `C113_orderImage_isOrder`, `C113_orderImage_isMaximalOrder`
  (images in `Clf (x₁² + x₂² + 3x₃²)`).

All are `Orders/Basic` notions (`CliffAuto.Orders.IsOrder`, `IsMaximalOrder`). Full rank comes
from `Λ₀ ≤ L` (`C1111.Λ₀_le`, `C113.Λ₀_le`; `Λ₀ = lat 1 = stdLat` by `rfl`); maximality from
`C1111Fixed.maximal'` and `C113Fixed.maximal_four`.

`C1111.lean` and `C113.lean` contain `sorry` in other declarations; only sorry-free
declarations are used (`#print axioms` checked).

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto subagent) on 2026-11-13, working for Taylor Dupuy. The proofs are AI-generated and
checked by the Lean kernel; no human has reviewed this file.
-/

namespace CliffAuto.Orders.OrderNotionsBridgeBladeConcrete

open CliffAuto.Orders CliffAuto.Orders.OrderNotionsBridgeBlade CliffCases.BladeModelBridge
open CliffCases.BladeUnitsBridge (orderSubring orderImage)

/-! ### C1111 -/

section C1111
open CliffCases.C1111

/-- `𝒪_{5,0}` and `𝒪_{5,!}` are orders in the sense of `Orders/Basic` (L2290). -/
theorem C1111_isOrder :
    IsOrder (orderSubring O50 orders.1) ∧ IsOrder (orderSubring O5b orders.2) :=
  ⟨(isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le Λ₀_le.1),
    (isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le Λ₀_le.2)⟩

/-- `𝒪_{5,0}` and `𝒪_{5,!}` are maximal orders in the sense of `Orders/Basic`. -/
theorem C1111_isMaximalOrder :
    IsMaximalOrder (orderSubring O50 orders.1) ∧ IsMaximalOrder (orderSubring O5b orders.2) :=
  ⟨(isMaximalOrder_orderSubring_iff _ _).2 CliffAuto.CasesLarge.C1111Fixed.maximal'.1,
    (isMaximalOrder_orderSubring_iff _ _).2 CliffAuto.CasesLarge.C1111Fixed.maximal'.2⟩

/-- The images of `𝒪_{5,0}`, `𝒪_{5,!}` in `Clf (x₁² + ⋯ + x₄²)` are orders. -/
theorem C1111_orderImage_isOrder :
    IsOrder (orderImage (hd_negOne 4) O50 orders.1) ∧
      IsOrder (orderImage (hd_negOne 4) O5b orders.2) :=
  ⟨isOrder_orderImage_of_stdLat_le _ _ Λ₀_le.1, isOrder_orderImage_of_stdLat_le _ _ Λ₀_le.2⟩

/-- The images of `𝒪_{5,0}`, `𝒪_{5,!}` in `Clf (x₁² + ⋯ + x₄²)` are maximal orders. -/
theorem C1111_orderImage_isMaximalOrder :
    IsMaximalOrder (orderImage (hd_negOne 4) O50 orders.1) ∧
      IsMaximalOrder (orderImage (hd_negOne 4) O5b orders.2) :=
  ⟨(isMaximalOrder_orderImage_iff _ _ _).2 CliffAuto.CasesLarge.C1111Fixed.maximal'.1,
    (isMaximalOrder_orderImage_iff _ _ _).2 CliffAuto.CasesLarge.C1111Fixed.maximal'.2⟩

end C1111

/-! ### C113 -/

section C113
open CliffCases.C113

/-- `B₀, B₁, B₂, A` are orders in the sense of `Orders/Basic` (L2290). -/
theorem C113_isOrder :
    IsOrder (orderSubring B0 orders_113.1) ∧ IsOrder (orderSubring B1 orders_113.2.1) ∧
      IsOrder (orderSubring B2 orders_113.2.2.1) ∧ IsOrder (orderSubring AA orders_113.2.2.2) :=
  ⟨(isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le Λ₀_le.1),
    (isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le Λ₀_le.2.1),
    (isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le Λ₀_le.2.2.1),
    (isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le Λ₀_le.2.2.2)⟩

/-- `B₀, B₁, B₂, A` are maximal orders in the sense of `Orders/Basic`. -/
theorem C113_isMaximalOrder :
    IsMaximalOrder (orderSubring B0 orders_113.1) ∧
      IsMaximalOrder (orderSubring B1 orders_113.2.1) ∧
      IsMaximalOrder (orderSubring B2 orders_113.2.2.1) ∧
      IsMaximalOrder (orderSubring AA orders_113.2.2.2) :=
  ⟨(isMaximalOrder_orderSubring_iff _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.1,
    (isMaximalOrder_orderSubring_iff _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.2.1,
    (isMaximalOrder_orderSubring_iff _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.2.2.1,
    (isMaximalOrder_orderSubring_iff _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.2.2.2⟩

/-- The images of `B₀, B₁, B₂, A` in `Clf (x₁² + x₂² + 3x₃²)` are orders. -/
theorem C113_orderImage_isOrder :
    IsOrder (orderImage hd_C113 B0 orders_113.1) ∧
      IsOrder (orderImage hd_C113 B1 orders_113.2.1) ∧
      IsOrder (orderImage hd_C113 B2 orders_113.2.2.1) ∧
      IsOrder (orderImage hd_C113 AA orders_113.2.2.2) :=
  ⟨isOrder_orderImage_of_stdLat_le _ _ Λ₀_le.1, isOrder_orderImage_of_stdLat_le _ _ Λ₀_le.2.1,
    isOrder_orderImage_of_stdLat_le _ _ Λ₀_le.2.2.1,
    isOrder_orderImage_of_stdLat_le _ _ Λ₀_le.2.2.2⟩

/-- The images of `B₀, B₁, B₂, A` in `Clf (x₁² + x₂² + 3x₃²)` are maximal orders. -/
theorem C113_orderImage_isMaximalOrder :
    IsMaximalOrder (orderImage hd_C113 B0 orders_113.1) ∧
      IsMaximalOrder (orderImage hd_C113 B1 orders_113.2.1) ∧
      IsMaximalOrder (orderImage hd_C113 B2 orders_113.2.2.1) ∧
      IsMaximalOrder (orderImage hd_C113 AA orders_113.2.2.2) :=
  ⟨(isMaximalOrder_orderImage_iff _ _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.1,
    (isMaximalOrder_orderImage_iff _ _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.2.1,
    (isMaximalOrder_orderImage_iff _ _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.2.2.1,
    (isMaximalOrder_orderImage_iff _ _ _).2 CliffAuto.CasesLarge.C113Fixed.maximal_four.2.2.2⟩

end C113

end CliffAuto.Orders.OrderNotionsBridgeBladeConcrete

