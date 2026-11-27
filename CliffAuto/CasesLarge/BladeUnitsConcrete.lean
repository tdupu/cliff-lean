import CliffAuto.CasesLarge.BladeUnitsBridge
import CliffAuto.CasesLarge.C1111O5bExactCount
import CliffAuto.CasesLarge.C113

/-!
# Blade-model Clifford units in `Clf (wSumSq d)`: the C1111 and C113 orders

NIGHT-QUEUE item 14, concrete corollaries of `BladeUnitsBridge.lean`.

* `C1111_units_card_clf`: transported through `equivNegOne 4 = bladeEquiv` with
  `d = (1,1,1,1)`, the images of `𝒪_{5,0}` (`C1111.O50`) and `𝒪_{5,!}` (`C1111.O5b`) in
  `Clf (x₁² + ⋯ + x₄²)` (the paper's `(-1,-1,-1,-1 / ℚ)`) have exactly `1152` and `1920`
  Clifford units in the sense of `Orders/Units.cliffordUnits` (`U(O) ∩ Clf^×`). This is
  `C1111O5bExactCount.C1111_units_card_replacement` moved across `ncard_cliffordUnits`.
* `C113_image_cliffordUnits`: for the four C113 orders `B0, B1, B2, AA` of
  `(-1,-1,-3 / ℚ)` (`d = (1,1,3)`), `bladeEquiv` maps the blade-model Clifford units onto
  `Units.cliffordUnits` of the image order. No unit count is transported: the blade side
  has none for C113.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code) working for
Taylor Dupuy, 2026-11-13 (NIGHT-QUEUE item 14). No human has reviewed this file yet.
-/

namespace CliffCases.BladeUnitsConcrete

open CliffCases CliffCases.BladeModelBridge CliffCases.BladeUnitsBridge

/-- The image of `𝒪_{5,0}` in `Clf (x₁² + x₂² + x₃² + x₄²)`. -/
noncomputable abbrev O50clf : Subring (CliffAuto.Clifford.Clf
    (CliffAuto.Clifford.wSumSq (fun _ : Fin 4 => (1 : ℚ)))) :=
  orderImage (hd_negOne 4) CliffCases.C1111.O50 CliffCases.C1111.orders.1

/-- The image of `𝒪_{5,!}` in `Clf (x₁² + x₂² + x₃² + x₄²)`. -/
noncomputable abbrev O5bclf : Subring (CliffAuto.Clifford.Clf
    (CliffAuto.Clifford.wSumSq (fun _ : Fin 4 => (1 : ℚ)))) :=
  orderImage (hd_negOne 4) CliffCases.C1111.O5b CliffCases.C1111.orders.2

/-- **C1111 unit counts in the `Orders/Units` framework.** The images of `𝒪_{5,0}` and
`𝒪_{5,!}` under `bladeEquiv` (`d = (1,1,1,1)`, i.e. `(-1,-1,-1,-1 / ℚ)`) have `1152` and
`1920` Clifford units `U(O) ∩ Clf^×` (`Orders/Units.cliffordUnits`, `defn:CliffordGroup`). -/
theorem C1111_units_card_clf :
    (CliffAuto.Orders.Units.cliffordUnits (fun _ : Fin 4 => (1 : ℚ)) O50clf).ncard = 1152 ∧
    (CliffAuto.Orders.Units.cliffordUnits (fun _ : Fin 4 => (1 : ℚ)) O5bclf).ncard = 1920 := by
  rw [ncard_cliffordUnits, ncard_cliffordUnits]
  exact CliffAuto.CasesLarge.C1111O5bExactCount.C1111_units_card_replacement

/-- **C113.** For each of the orders `B0, B1, B2, AA` of `(-1,-1,-3 / ℚ)` (`d = (1,1,3)`),
`bladeEquiv` maps the blade-model Clifford units onto `Units.cliffordUnits` of the image
order. -/
theorem C113_image_cliffordUnits :
    bladeEquiv _ _ hd_C113 '' CliffCases.cliffordUnits CliffCases.C113.B0 =
      CliffAuto.Orders.Units.cliffordUnits _
        (orderImage hd_C113 CliffCases.C113.B0 CliffCases.C113.orders_113.1) ∧
    bladeEquiv _ _ hd_C113 '' CliffCases.cliffordUnits CliffCases.C113.B1 =
      CliffAuto.Orders.Units.cliffordUnits _
        (orderImage hd_C113 CliffCases.C113.B1 CliffCases.C113.orders_113.2.1) ∧
    bladeEquiv _ _ hd_C113 '' CliffCases.cliffordUnits CliffCases.C113.B2 =
      CliffAuto.Orders.Units.cliffordUnits _
        (orderImage hd_C113 CliffCases.C113.B2 CliffCases.C113.orders_113.2.2.1) ∧
    bladeEquiv _ _ hd_C113 '' CliffCases.cliffordUnits CliffCases.C113.AA =
      CliffAuto.Orders.Units.cliffordUnits _
        (orderImage hd_C113 CliffCases.C113.AA CliffCases.C113.orders_113.2.2.2) :=
  ⟨image_cliffordUnits _ _, image_cliffordUnits _ _, image_cliffordUnits _ _,
    image_cliffordUnits _ _⟩


end CliffCases.BladeUnitsConcrete
