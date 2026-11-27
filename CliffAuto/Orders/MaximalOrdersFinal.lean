import Mathlib
import CliffAuto.Orders.MaximalOrdersOverCentre
import CliffAuto.Orders.LocalMaximalRamified

/-!
# `prop:maximal-orders-unique`: final assembly with textbook black boxes only

NIGHT-QUEUE item 86. Pure assembly: the hypothesis `CliffordAlphaStableMaximalOrder` is replaced
by `LocalMaximalRamified.cliffordAlphaStableMaximalOrder`, and `MaximalOrdersOverCentre` by the
theorem `MaximalOrdersOverCentre.maximalOrdersOverCentre`. What remains as hypotheses are
textbook black boxes only (Reiner, *Maximal orders*, 1975), from
`BlackBox.Reiner`, `BlackBox.ReinerLocal`, `BlackBox.ReinerLocalGlobal` and
`BlackBox.ReinerLocalRamified`.

Target (auto tex L2611-2630, `prop:maximal-orders-unique`): for a nondegenerate rational quadratic
form `q` of rank `r > 3`, `C = Clf(q)`, `δ = ω²`:
1. if `r` is even, or `r` odd and `δ` a square in `ℚ`, all maximal orders of `C` are conjugate;
2. if `r` is odd and `δ` is not a square, with centre `K = ℚ(ω)`, then
   `Λ' ↦ [Nrd(ΛΛ')] ∈ G_C` induces a bijection from conjugacy classes of maximal orders onto
   `G_C`; in particular all maximal orders are conjugate iff `Cl_C(K)` has odd order;
3. in the situation of (2), the number of ring-isomorphism classes of maximal orders is
   `½(|G_C| + |G_C[2]|)`; in particular isomorphic maximal orders are always conjugate iff every
   element of `G_C` has order at most `2`.

## AI statement

Written by an AI agent (Claude Sonnet 5.5, model id `claude-sonnet-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Orders.MaximalOrdersFinal

open NumberField Module IsDedekindDomain nonZeroDivisors
open CliffAuto.Clifford CliffAuto.Clifford.CSA
open CliffAuto.BlackBox.Reiner CliffAuto.BlackBox.ReinerLocal
open CliffAuto.BlackBox.ReinerLocalGlobal CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- **`prop:maximal-orders-unique` (1)** (tex L2617): "If `r` is even, or if `r` is odd and `δ` is
a square in `ℚ`, then all the maximal orders of `C` are conjugate."

Black boxes used (all of `BlackBox.Reiner`): `ReducedNormExists`, `ConnectingLatticeExists`,
`EichlerConjugacy`. Divergence: none; `q` is given by an orthogonal basis `b` with nonzero
values (diagonal form as in the tex). -/
theorem maximal_orders_unique_part1 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr3 : 3 < r)
    (hcase : Even r ∨ (Odd r ∧ ∃ s : ℚ, Jscalar q b = s ^ 2))
    {Λ₁ Λ₂ : Subring (Clf q)} (h₁ : IsMaximalOrder Λ₁) (h₂ : IsMaximalOrder Λ₂) :
    ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂ :=
  MaximalOrdersFromReiner.maximal_orders_unique_part1 hRN hCE hE hb hnd hr3 hcase h₁ h₂

/-- **`prop:maximal-orders-unique` (2), first assertion** (tex L2618-2623): with `r` odd, `δ` not
a square, `K` a number field over which `C` is central, and `Λ` a fixed maximal order, there is a
reduced norm `Nrd` over `K` and a map `d` from maximal orders to `G_C` with `d Λ'` the class of
`Nrd(M)` for every lattice `M` with left order `Λ` and right order `Λ'` (e.g. `M = ΛΛ'`),
`d Λ₁ = d Λ₂` iff `Λ₁, Λ₂` are conjugate, and `d` surjective: a bijection from conjugacy classes
onto `G_C`.

Black boxes used: `ReducedNormExists`, `ConnectingLatticeExists`, `NrdClassWellDefined`,
`NrdClassMul`, `EichlerConjugacy`, `NrdClassSurjective` (`BlackBox.Reiner`);
`LocalIndexDvdTwo`, `LocalIndexBaseChange`, `CliffordRealPlaceRamification`
(`BlackBox.ReinerLocal`). The former `MaximalOrdersOverCentre` is now a theorem. -/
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
  MaximalOrdersOverCentre.maximal_orders_unique_part2 hRN hCE hWD hMul hE hS hLD hLB hR hb hnd hr
    hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (2), "In particular"** (tex L2624): all maximal orders of `C`
are conjugate iff `Cl_C(K)` has odd order. Same black boxes as `maximal_orders_unique_part2`. -/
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
  MaximalOrdersOverCentre.maximal_orders_conj_iff_odd hRN hCE hWD hMul hE hS hLD hLB hR hb hnd hr
    hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (3)** (tex L2625-2626): in the situation of (2), the number of
ring-isomorphism classes of maximal orders of `C` is `½(|G_C| + |G_C[2]|)`, stated as
`2 · #classes = |G_C| + |G_C[2]|`.

Black boxes used: those of `maximal_orders_unique_part2` plus `NrdClassSemilinear`
(`BlackBox.Reiner`), and, replacing `CliffordAlphaStableMaximalOrder`, the textbook black boxes
`MaximalOrderExists`, `SplitAlmostEverywhere`, `MaximalLocalOfMaximal`, `LatticeLocalGlobal`,
`LocalMaximalTensor`, `NrdLocalSupport` (`BlackBox.ReinerLocalGlobal`) and
`LocalQuaternionMatrix`, `QuaternionUnramifiedIntegers`, `UnramifiedCompositumIntegers`,
`UniqueMaximalOrderUnramified` (`BlackBox.ReinerLocalRamified`). -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hME : MaximalOrderExists) (hSAE : SplitAlmostEverywhere) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  MaximalOrdersOverCentre.maximal_orders_unique_part3 hRN hCE hWD hMul hE hS hLD hLB hR hSL
    (LocalMaximalRamified.cliffordAlphaStableMaximalOrder
      MaximalOrdersOverCentre.maximalOrdersOverCentre hME hSAE hMLM hLG hA h1 h2 h3 h4 hSupp)
    hb hnd hr hr3 hδ

/-- **`prop:maximal-orders-unique` (3), "In particular"** (tex L2626): isomorphic maximal orders
of `C` are always conjugate iff every element of `G_C` has order at most `2`. Same black boxes as
`maximal_orders_unique_part3`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hR : CliffordRealPlaceRamification.{0, 0}) (hSL : NrdClassSemilinear.{0, 0})
    (hME : MaximalOrderExists) (hSAE : SplitAlmostEverywhere) (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  MaximalOrdersOverCentre.iso_implies_conj_iff hRN hCE hWD hMul hE hS hLD hLB hR hSL
    (LocalMaximalRamified.cliffordAlphaStableMaximalOrder
      MaximalOrdersOverCentre.maximalOrdersOverCentre hME hSAE hMLM hLG hA h1 h2 h3 h4 hSupp)
    hb hnd hr hr3 hδ

end CliffAuto.Orders.MaximalOrdersFinal
