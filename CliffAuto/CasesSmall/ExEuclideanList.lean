import CliffAuto.CasesSmall.LipschitzEuclidean
import CliffAuto.CasesSmall.Ex579.O5Vec

/-!
# The unlabelled example at auto tex L3191–3197: Clifford-Euclidean examples

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
example at L3191–3197 (STATUS row `L3381-example`), after `def:clifford-euclidean`
(L2947–2960):

> 1. We show that `ℤ[i,j]` and the Hurwitz order `𝒪₃` in `(-1,-1 / ℚ)` are both
>    Clifford-Euclidean.
> 2. We have proved that no maximal order in `(-2,-13 / ℚ)` is Clifford-Euclidean. This will be
>    presented in a subsequent paper [DHIL2].
> 3. In `(-1,-1,-1,-1 / ℚ)` we have two maximal orders which are conjugate but whose underlying
>    lattice and Clifford groups are not the same.

Main declaration: `CliffAuto.CasesSmall.ExEuclideanList.ex_euclidean_list`
(= `item1 ∧ item3`).

## Statement as formalized

* **(1)** `item1`: reuses `LipschitzEuclidean.lipschitz_euclidean`. In
  `K = Clf(ℚ², x² + y²) = (-1,-1 / ℚ)`, `lipschitz = ℤ[i, j]` and `hurwitz = ℤ[i, j, ζ]`
  (`ζ = (1+i+j+ij)/2`) are orders, and each is right Clifford-Euclidean
  (`CoveringRadius.IsRightCliffordEuclideanWith`, `def:clifford-euclidean`, which includes
  `*`-stability, the zero-divisor condition on `N` and the division condition with quotient in
  `Vec(O)`) for the norm `N(x) = x x̄` (`CliffordEuclideanForNorm`).
* **(2)** Not formalized (see divergences).
* **(3)** `item3`: in the blade model `A` of `(-1,-1,-1,-1 / ℚ)` (from
  `CasesO5/NotInvariant.lean`), `𝒪_{5,0}` and `𝒪_{5,!}` are maximal orders, conjugate by the
  explicit unit `v = 1 + i₂ + i₁i₂ + i₂i₃i₄` (`𝒪_{5,!} = v 𝒪_{5,0} v⁻¹`, `v' = v⁻¹`); their
  lattices of Clifford vectors differ (`Vec(𝒪_{5,0}) ≠ Vec(𝒪_{5,!})`, witnessed by
  `s₀ = (i₁+i₂+i₃+i₄)/2 ∈ 𝒪_{5,0} \ 𝒪_{5,!}`); no `ℚ`-algebra automorphism preserving the
  Clifford vectors carries one onto the other; and the groups of Clifford units are not
  isomorphic.

## Divergences

* **(2) out of scope.** Item (2) is a forward reference to unpublished work ([DHIL2]); the tex
  gives no proof, so it is not formalized here.
* **(1) side.** "Clifford-Euclidean" is read as *right* Clifford-Euclidean, the version defined
  in `def:clifford-euclidean`; the left version is not stated. The norm is the specific
  `N(x) = x x̄`, which is stronger than the existential in the definition.
* **(3) "lattice … not the same".** Read as inequality of the sets `Vec(𝒪) = 𝒪 ∩ Vec` inside
  the common ambient algebra; the stronger "no `Vec`-preserving automorphism maps one order to
  the other" (`no_vec_aut`) is also included. "Clifford groups not the same" is read as
  non-isomorphism of the Clifford unit groups `CU` (see the conventions recorded in
  `CasesO5/NotInvariant.lean`: blade model, `CU` description of Clifford units). "Conjugate" is
  conjugation by an explicit unit `v` of `A`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. It only
assembles results proved in `LipschitzEuclidean.lean`, `CasesO5/NotInvariant.lean` and
`Ex579/O5Vec.lean`. The Lean statement is an AI translation of the manuscript statement; no
human has reviewed this file yet. Responsibility for the mathematics remains with the human
authors of the manuscript.
-/

namespace CliffAuto.CasesSmall.ExEuclideanList

open CliffCases
open CliffAuto.CasesSmall.LipschitzEuclidean (lipschitz hurwitz CliffordEuclideanForNorm
  lipschitz_euclidean isOrder_lipschitz isOrder_hurwitz)
open CliffAuto.CasesO5.NotInvariant (A O50 O5b O5bB O5bD O5b_inv orders v v' CU v_conj
  maximal_O50 maximal_O5b no_vec_aut CU_not_iso)
open CliffAuto.CasesSmall.Ex579.O5 (s s_mem O5_zero isVec_vecOf s_not_mem_O5b)

/-- Item (1): `ℤ[i, j]` and `𝒪₃` are orders of `(-1,-1 / ℚ)` and both are right
Clifford-Euclidean for the norm `N(x) = x x̄`. -/
theorem item1 :
    CliffAuto.Orders.IsOrder lipschitz ∧ CliffAuto.Orders.IsOrder hurwitz ∧
      CliffordEuclideanForNorm lipschitz ∧ CliffordEuclideanForNorm hurwitz :=
  ⟨isOrder_lipschitz, isOrder_hurwitz, lipschitz_euclidean.1, lipschitz_euclidean.2⟩

/-- `s₀ = (i₁+i₂+i₃+i₄)/2` is a Clifford vector of `𝒪_{5,0}` not in `𝒪_{5,!}`. -/
theorem s0_mem : s 0 ∈ O50 ∧ Cl.IsVec (s 0) ∧ s 0 ∉ O5b := by
  refine ⟨O5_zero ▸ s_mem 0, isVec_vecOf _, fun h => ?_⟩
  change s 0 ∈ lat O5bB at h
  rw [← latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2, s_not_mem_O5b 0] at h
  exact Bool.false_ne_true h

/-- `Vec(𝒪_{5,0}) ≠ Vec(𝒪_{5,!})`. -/
theorem vec_ne : {x | x ∈ O50 ∧ Cl.IsVec x} ≠ {x | x ∈ O5b ∧ Cl.IsVec x} := by
  intro h
  have : s 0 ∈ {x | x ∈ O50 ∧ Cl.IsVec x} := ⟨s0_mem.1, s0_mem.2.1⟩
  rw [h] at this
  exact s0_mem.2.2 this.1

/-- Item (3): two conjugate maximal orders of `(-1,-1,-1,-1 / ℚ)` with different lattices of
Clifford vectors and non-isomorphic Clifford unit groups. -/
theorem item3 :
    IsMaximalOrder O50 ∧ IsMaximalOrder O5b ∧
    (v * v' = 1 ∧ v' * v = 1) ∧
    (∀ y, y ∈ O5b ↔ ∃ x ∈ O50, y = v * x * v') ∧
    {x | x ∈ O50 ∧ Cl.IsVec x} ≠ {x | x ∈ O5b ∧ Cl.IsVec x} ∧
    (¬ ∃ f : A ≃ₐ[ℚ] A, (∀ x, Cl.IsVec x ↔ Cl.IsVec (f x)) ∧ ∀ x, x ∈ O50 ↔ f x ∈ O5b) ∧
    IsEmpty (CU O50 orders.1 ≃* CU O5b orders.2) :=
  ⟨maximal_O50, maximal_O5b, CliffAuto.CasesO5.NotInvariant.v_inv, v_conj, vec_ne, no_vec_aut,
    CU_not_iso⟩

/-- The unlabelled example at `cliff-revised-revision-01-auto.tex` L3191–3197 (STATUS row
`L3381-example`): items (1) and (3). Item (2) is a forward reference to [DHIL2] and is not
formalized; see the module docstring for this and the other divergences. -/
theorem ex_euclidean_list :
    (CliffAuto.Orders.IsOrder lipschitz ∧ CliffAuto.Orders.IsOrder hurwitz ∧
      CliffordEuclideanForNorm lipschitz ∧ CliffordEuclideanForNorm hurwitz) ∧
    (IsMaximalOrder O50 ∧ IsMaximalOrder O5b ∧
      (v * v' = 1 ∧ v' * v = 1) ∧
      (∀ y, y ∈ O5b ↔ ∃ x ∈ O50, y = v * x * v') ∧
      {x | x ∈ O50 ∧ Cl.IsVec x} ≠ {x | x ∈ O5b ∧ Cl.IsVec x} ∧
      (¬ ∃ f : A ≃ₐ[ℚ] A, (∀ x, Cl.IsVec x ↔ Cl.IsVec (f x)) ∧ ∀ x, x ∈ O50 ↔ f x ∈ O5b) ∧
      IsEmpty (CU O50 orders.1 ≃* CU O5b orders.2)) :=
  ⟨item1, item3⟩

end CliffAuto.CasesSmall.ExEuclideanList
