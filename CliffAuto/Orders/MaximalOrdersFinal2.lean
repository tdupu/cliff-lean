import Mathlib
import CliffAuto.Orders.MaximalOrdersFinal
import CliffAuto.Orders.SplitAlmostEverywhere
import CliffAuto.Orders.MaximalOrderExists

/-!
# `prop:maximal-orders-unique`: single citation point (NIGHT-QUEUE item 91)

Pure assembly. Parts (1), (2) and the "iff odd" corollary are re-exported from
`MaximalOrdersFinal` (they never needed `SplitAlmostEverywhere` or `MaximalOrderExists`); part (3)
and the "isomorphic implies conjugate iff every element of `G_C` has order at most 2" corollary
come from `SplitAlmostEverywhere` with `MaximalOrderExists` discharged by
`MaximalOrderExists.maximalOrderExists` (Reiner Cor. 10.4) and `SplitAlmostEverywhere` already a
theorem there.

Target (auto tex L2611-2627, `prop:maximal-orders-unique`): for a nondegenerate rational quadratic
form `q` of rank `r > 3`, `C = Clf(q)`, `δ = ω²`:
(1) "If `r` is even, or if `r` is odd and `δ` is a square in `ℚ`, then all the maximal orders of
`C` are conjugate."
(2) For `r` odd, `δ` not a square, `K = ℚ(ω)`: "`Λ' ↦` the class of `Nrd(ΛΛ')` in `G_C` ...
induces a bijection from the set of conjugacy classes of maximal orders of `C` onto `G_C`. In
particular, all the maximal orders of `C` are conjugate if and only if `Cl_C(K)` has odd order."
(3) "In the situation of (2), the number of isomorphism classes of maximal orders of `C`, as rings,
is `½(|G_C|+|G_C[2]|)` ... In particular, isomorphic maximal orders of `C` are always conjugate if
and only if every element of `G_C` has order at most `2`."

## AI statement

Written by an AI agent (Claude Sonnet 5.5, model id `claude-sonnet-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersFinal2

open NumberField Module IsDedekindDomain nonZeroDivisors
open CliffAuto.Clifford CliffAuto.Clifford.CSA
open CliffAuto.BlackBox.Reiner CliffAuto.BlackBox.ReinerLocal
open CliffAuto.BlackBox.ReinerLocalGlobal CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- **`prop:maximal-orders-unique` (1)** (tex L2616): "If `r` is even, or if `r` is odd and `δ` is
a square in `ℚ`, then all the maximal orders of `C` are conjugate." Re-export of
`MaximalOrdersFinal.maximal_orders_unique_part1`.
Black boxes still taken: `ReducedNormExists`, `ConnectingLatticeExists`, `EichlerConjugacy`
(`BlackBox.Reiner`). -/
theorem maximal_orders_unique_part1 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr3 : 3 < r)
    (hcase : Even r ∨ (Odd r ∧ ∃ s : ℚ, Jscalar q b = s ^ 2))
    {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ :=
  MaximalOrdersFinal.maximal_orders_unique_part1 hRN hCE hE hb hnd hr3 hcase h₁ h₂

/-- **`prop:maximal-orders-unique` (2), bijection** (tex L2622): "`Λ' ↦` the class of `Nrd(ΛΛ')`
in `G_C` ... induces a bijection from the set of conjugacy classes of maximal orders of `C` onto
`G_C`." Re-export of `MaximalOrdersFinal.maximal_orders_unique_part2`.
Black boxes still taken: `ReducedNormExists`, `ConnectingLatticeExists`, `NrdClassWellDefined`,
`NrdClassMul`, `EichlerConjugacy`, `NrdClassSurjective` (`BlackBox.Reiner`); `LocalIndexDvdTwo`,
`LocalIndexBaseChange`, `CliffordRealPlaceRamification` (`BlackBox.ReinerLocal`). -/
theorem maximal_orders_unique_part2 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
        (∀ (Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}) (M : AddSubgroup (Clf q))
          (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), IsConnecting K Λ Λ'.1 M →
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = latticeNrd nrd M →
          d Λ' = gcMk q b K I) ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d :=
  MaximalOrdersFinal.maximal_orders_unique_part2 hRN hCE hWD hMul hE hS hLD hLB hR hb hnd hr
    hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (2), "in particular"** (tex L2623): "all the maximal orders of
`C` are conjugate if and only if `Cl_C(K)` has odd order." Re-export of
`MaximalOrdersFinal.maximal_orders_conj_iff_odd`. Same black boxes as part (2). -/
theorem maximal_orders_conj_iff_odd (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      Odd (Nat.card (ClC q b K)) :=
  MaximalOrdersFinal.maximal_orders_conj_iff_odd hRN hCE hWD hMul hE hS hLD hLB hR hb hnd hr
    hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (3)** (tex L2624): "the number of isomorphism classes of maximal
orders of `C`, as rings, is `½(|G_C|+|G_C[2]|)`", stated as `2 · #classes = |G_C| + |G_C[2]|`.
`MaximalOrderExists` is discharged by `MaximalOrderExists.maximalOrderExists`, and
`SplitAlmostEverywhere` is the theorem `even_splitAlmostEverywhere` (used inside
`SplitAlmostEverywhere.maximal_orders_unique_part3`).

Black boxes still taken (textbook, Reiner 1975): `ReducedNormExists`, `ConnectingLatticeExists`,
`NrdClassWellDefined`, `NrdClassMul`, `EichlerConjugacy`, `NrdClassSurjective`, `NrdClassSemilinear`
(`BlackBox.Reiner`); `LocalIndexDvdTwo`, `LocalIndexBaseChange`, `CliffordRealPlaceRamification`
(`BlackBox.ReinerLocal`); `MaximalLocalOfMaximal`, `LatticeLocalGlobal`, `LocalMaximalTensor`,
`NrdLocalSupport` (`BlackBox.ReinerLocalGlobal`); `LocalQuaternionMatrix`,
`QuaternionUnramifiedIntegers`, `UnramifiedCompositumIntegers`, `UniqueMaximalOrderUnramified`
(`BlackBox.ReinerLocalRamified`). NOT taken: `SplitAlmostEverywhere`, `MaximalOrderExists`,
`MaximalOrdersOverCentre`, `CliffordAlphaStableMaximalOrder`. -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  SplitAlmostEverywhere.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS hLD hLB hR hSL
    MaximalOrderExists.maximalOrderExists hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

/-- **`prop:maximal-orders-unique` (3), "in particular"** (tex L2625): "isomorphic maximal orders
of `C` are always conjugate if and only if every element of `G_C` has order at most `2`."
Same discharges and black boxes as `maximal_orders_unique_part3`.

Black boxes still taken (textbook, Reiner 1975): `ReducedNormExists`, `ConnectingLatticeExists`,
`NrdClassWellDefined`, `NrdClassMul`, `EichlerConjugacy`, `NrdClassSurjective`, `NrdClassSemilinear`
(`BlackBox.Reiner`); `LocalIndexDvdTwo`, `LocalIndexBaseChange`, `CliffordRealPlaceRamification`
(`BlackBox.ReinerLocal`); `MaximalLocalOfMaximal`, `LatticeLocalGlobal`, `LocalMaximalTensor`,
`NrdLocalSupport` (`BlackBox.ReinerLocalGlobal`); `LocalQuaternionMatrix`,
`QuaternionUnramifiedIntegers`, `UnramifiedCompositumIntegers`, `UniqueMaximalOrderUnramified`
(`BlackBox.ReinerLocalRamified`). NOT taken: `SplitAlmostEverywhere`, `MaximalOrderExists`,
`MaximalOrdersOverCentre`, `CliffordAlphaStableMaximalOrder`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  SplitAlmostEverywhere.iso_implies_conj_iff hRN hCE hWD hMul hE hS hLD hLB hR hSL
    MaximalOrderExists.maximalOrderExists hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

end CliffAuto.Orders.MaximalOrdersFinal2

