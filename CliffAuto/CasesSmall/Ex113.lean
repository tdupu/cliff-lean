import CliffAuto.CasesSmall.Ex113.Conj

/-!
# `ex:113`: the maximal orders of `(-1,-1,-3 / ℚ)` and their Clifford unit groups

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `ex:113`
(L558–566) and the sentence after it (L567–569):

> In the Clifford algebra `(-1,-1,-3 / ℚ)` we found four maximal orders `A(-1,-1,-3)`,
> `B(-1,-1,-3)_0`, `B(-1,-1,-3)_1`, `B(-1,-1,-3)_2` and `|A(-1,-1,-3)^×| = |B(-1,-1,-3)_i^×| = 24`
> for `i = 0,1,2`, but these groups are not isomorphic: `A(-1,-1,-3)^× ≅ SL₂(𝔽₃)`, while
> `B(-1,-1,-3)_i^×` is the dicyclic group of order `24`, which has elements of order `12`. This is
> an example where there are actually two isomorphism classes of orders which also correspond to
> the Clifford conjugacy classes.
>
> … in Example `ex:113` the `B(-1,-1,-3)_i` for `i = 0,1,2` are one Clifford conjugacy class while
> `A(-1,-1,-3)` is in its own Clifford conjugacy class.

The orders are the ones described in `sec:1-1-3` (L7186–7204). The module is split into
`Ex113/Model.lean` (the algebra), `Ex113/Orders.lean` (the orders), `Ex113/Maximal.lean`
(maximality), `Ex113/Units.lean` (`|𝒪^×| = 24`), `Ex113/Iso.lean` (isomorphism types) and
`Ex113/Conj.lean` (Clifford conjugacy); see their docstrings for the proofs.

## Main declarations

* (1) `B0K`, `B1K`, `B2K`, `AK : Subring K` (`K = Clf(ℚ³, x₁²+x₂²+3x₃²)`, Mathlib's
  `CliffordAlgebra (-q)`), defined as `ℤ[i₁,i₂,a₃][ζ_j]` and `ℤ[i₁,i₂,a₃][α,β,γ]`;
  `B0K_maximal`, …, `AK_maximal : IsMaximalOrder _`; `orders_distinct`.
* (2) `card_UA`, `card_UB0`, `card_UB1`, `card_UB2 : Nat.card _ = 24`.
* (3) `UA_equiv : UA ≃* SL(2, ZMod 3)`; `UB0_equiv`, `UB1_equiv`, `UB2_equiv : _ ≃* QuaternionGroup 6`;
  `UB0_order12` (and `UB1_order12`, `UB2_order12`), `UA_no_order12`, `UA_not_iso_UB0`.
* (4) `conj_B0_B1`, `conj_B0_B2`, `conj_B1_B2 : CliffordConjugate q113 _ _`;
  `not_conj_A_B0`, `not_conj_A_B1`, `not_conj_A_B2`.
* `ex_113`: everything together.

## Divergences

* **"we found four"** is a computational report (`magma`, L551). We prove that the four orders
  are maximal and pairwise distinct; we do **not** prove that they are all the maximal orders
  of the algebra (nor all those containing `ℤ[i₁,i₂,a₃]`).
* Maximality is not proved in the tex; the proof here (integrality of the reduced trace to
  `ℚ(√3)` plus an explicit dual-basis computation) is new, see `Maximal.lean`.
* `^×` is the group of Clifford units `U(𝒪) ∩ Clf^×` of `CliffAuto.Domains.cliffordUnits`
  (units `u` with `u, u⁻¹ ∈ 𝒪` and `u` in the Clifford monoid `{x : x x̄ ∈ ℚ, x V x* ⊆ V}`),
  a subgroup of `K^×`.
* "The dicyclic group of order `24`" is Mathlib's `QuaternionGroup 6` (`QuaternionGroup n` is the
  dicyclic group of order `4n`); `SL₂(𝔽₃)` is `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`.
  "Not isomorphic" is `IsEmpty (UA ≃* UB_i)`.
* "Two isomorphism classes of orders": we formalize the Clifford conjugacy classes
  (`B₀ ~ B₁ ~ B₂`, `A` alone). The `B_i` are then isomorphic rings (by conjugation). That `A` is
  not *ring*-isomorphic to the `B_i` (`prop:no-zeta-12`, L7262) is **not** formalized here
  (it is in the concrete model in `CliffAuto/CasesLarge/C113.lean`, `prop_no_zeta_12`).
* `ζ₁ = (1 + √3 i₁₃)/2`, `ζ₂ = (1 + √3 i₂₃)/2` are read as `(1 + i₁a₃)/2`, `(1 + i₂a₃)/2`
  (`a₃ = √3 i₃`); likewise `α`, `β`.
* Clifford conjugacy `x⁻¹ 𝒪 x = 𝒪'` uses the Clifford vectors `1 + i₁`, `1 + i₂`, `i₁ + i₂`
  (the tex's "conjugate of `B_j` by `i_j + i_k`", L7199, with `i₀ = 1`).

## AI statement

This file and the files `Ex113/*.lean` were written by an AI agent (Claude Opus 5.5, model id
`claude-opus-5-5`, running in Claude Code as a lean-auto child agent) on 2026-11-10, working for
Taylor Dupuy. All statements and proofs are AI-generated and checked by the Lean kernel; the
fidelity of the statements to the manuscript has NOT been reviewed by a human. Responsibility
for the mathematics stays with the human authors of the manuscript.
-/

namespace CliffAuto.CasesSmall.Ex113

open CliffAuto.Orders CliffAuto.Orders.CliffordConjugacy

/-- **`ex:113`** (auto tex L558–569), as formalized; see the module docstring for the
divergences (in particular: maximality and distinctness of the four orders are proved, not that
they are the only maximal orders; ring non-isomorphism of `A` and `B_i` is not included). -/
theorem ex_113 :
    -- four distinct maximal orders
    (IsMaximalOrder AK ∧ IsMaximalOrder B0K ∧ IsMaximalOrder B1K ∧ IsMaximalOrder B2K) ∧
    (AK ≠ B0K ∧ AK ≠ B1K ∧ AK ≠ B2K ∧ B0K ≠ B1K ∧ B0K ≠ B2K ∧ B1K ≠ B2K) ∧
    -- `|A^×| = |B_i^×| = 24`
    (Nat.card UA = 24 ∧ Nat.card UB0 = 24 ∧ Nat.card UB1 = 24 ∧ Nat.card UB2 = 24) ∧
    -- the groups are not isomorphic
    (IsEmpty (UA ≃* UB0) ∧ IsEmpty (UA ≃* UB1) ∧ IsEmpty (UA ≃* UB2)) ∧
    -- `A^× ≅ SL₂(𝔽₃)`, `B_i^×` dicyclic of order `24`, with elements of order `12`
    Nonempty (UA ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    (Nonempty (UB0 ≃* QuaternionGroup 6) ∧ Nonempty (UB1 ≃* QuaternionGroup 6) ∧
      Nonempty (UB2 ≃* QuaternionGroup 6)) ∧
    ((∃ u : UB0, orderOf u = 12) ∧ (∃ u : UB1, orderOf u = 12) ∧ (∃ u : UB2, orderOf u = 12)) ∧
    -- Clifford conjugacy classes `{B₀, B₁, B₂}` and `{A}`
    (CliffordConjugate q113 B0K B1K ∧ CliffordConjugate q113 B0K B2K ∧
      CliffordConjugate q113 B1K B2K) ∧
    (¬ CliffordConjugate q113 AK B0K ∧ ¬ CliffordConjugate q113 AK B1K ∧
      ¬ CliffordConjugate q113 AK B2K) :=
  ⟨⟨AK_maximal, B0K_maximal, B1K_maximal, B2K_maximal⟩, orders_distinct,
    ⟨card_UA, card_UB0, card_UB1, card_UB2⟩, ⟨UA_not_iso_UB0, UA_not_iso_UB1, UA_not_iso_UB2⟩,
    ⟨UA_equiv⟩, ⟨⟨UB0_equiv⟩, ⟨UB1_equiv⟩, ⟨UB2_equiv⟩⟩,
    ⟨UB0_order12, UB1_order12, UB2_order12⟩, ⟨conj_B0_B1, conj_B0_B2, conj_B1_B2⟩,
    ⟨not_conj_A_B0, not_conj_A_B1, not_conj_A_B2⟩⟩

end CliffAuto.CasesSmall.Ex113
