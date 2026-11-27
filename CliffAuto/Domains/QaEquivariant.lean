import CliffAuto.Clifford.JustNeedTwo

/-!
# `lem:qa-is-g-equivariant`: change of coordinates for the Hermitian form `q_A`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`lem:qa-is-g-equivariant` (L4773-4780). It uses the Clifford adjoint `A^†` (L4649-4650),
Clifford-Hermitian and positive definite matrices (L4653-4668) and the Hermitian form
`q_A(w) = w^† A w` of `def:matrix-to-form` (L4707-4713).

Main declarations: `qForm_mul_vec` (the identity for every `g`, `A`, `w`, over any commutative
ring) and `lem_qa_is_g_equivariant` (the lemma with its printed hypotheses).

## Conventions

* `Clf q` is the paper's `Clf(W,q)` (`v² = -q(v)`), Mathlib's `CliffordAlgebra (-q)`; the
  paper's `ℂ_n` is the case `W = ℝ^{n-1}`, `q = y_1² + ⋯ + y_{n-1}²`.
* `w ∈ ℂ_n^2` is a column vector `Fin 2 → Clf q`; `g w` is `g.mulVec w`.
* `cliffordAdjoint A = A^† = (Ā)^t`, entrywise Clifford conjugation `bar` and transpose.
* `qForm A w = w^† A w = ∑_{i,j} \bar{w_i} A_{ij} w_j`, valued in `Clf q`.
* `SL_2(ℂ_n)` is `InSL2 q ⊤` (`CliffAuto.Clifford.JustNeedTwo`).

`CliffAuto/Domains/HermitianForm.lean` was being written concurrently by another agent, so
`cliffordAdjoint`, `qForm` and `IsHermPos` are defined here locally (in the namespace
`CliffAuto.Domains.QaEquivariant`) rather than imported. They should be identified with that
file's definitions when both exist.

## Divergences

* The proof uses no hypothesis on `g` or `A`: `qForm_mul_vec` holds for every matrix `g`,
  every matrix `A` and every `w`, over any commutative base ring. The printed hypotheses are
  kept in `lem_qa_is_g_equivariant` (unused).
* `def:matrix-to-form` defines `q_A` only for `A ∈ M_2(ℂ_n)_herm^pos`; here `qForm` is
  defined for every matrix, so `q_{g^† A g}` makes sense without first showing `g^† A g` is
  Hermitian positive definite (the paper does not show this in the lemma either).
* The base field is any linearly ordered field `F` in place of `ℝ`, and `(W,q)` any
  quadratic space over it.
* "Positive definite" (L4663) is encoded as: `a = A₀₀`, `c = A₁₁` are scalars `> 0` and
  `ac - b b̄` is a scalar `> 0`, with `b = A₀₁`; the paper writes `|b|² = b b̄`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains.QaEquivariant

open CliffAuto.Clifford Matrix

section General

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-- The Clifford adjoint `A^† = (Ā)^t` (L4649-4650) of an `m × n` matrix over `Clf q`.
Local definition (see the module docstring). -/
def cliffordAdjoint {m n : Type*} (A : Matrix m n (Clf q)) : Matrix n m (Clf q) :=
  Matrix.of fun i j => bar q (A j i)

/-- The Hermitian form `q_A(w) = w^† A w` of `def:matrix-to-form` (L4707-4713), for any
`2 × 2` matrix `A` (see Divergences). Local definition. -/
def qForm (A : Matrix (Fin 2) (Fin 2) (Clf q)) (w : Fin 2 → Clf q) : Clf q :=
  ∑ i, ∑ j, bar q (w i) * A i j * w j

/-- `(gw)^† = w^† g^†`, entrywise: `\overline{(gw)_i} = ∑_k \bar{w_k} \bar{g_{ik}}`. -/
theorem bar_mulVec {n : Type*} [Fintype n] (g : Matrix n n (Clf q)) (w : n → Clf q) (i : n) :
    bar q ((g *ᵥ w) i) = ∑ k, bar q (w k) * bar q (g i k) := by
  simp only [mulVec, dotProduct, map_sum, bar_mul]

/-- The identity of `lem:qa-is-g-equivariant` for every `g`, `A`, `w`:
`q_A(g w) = q_{g^† A g}(w)`. -/
theorem qForm_mul_vec (g A : Matrix (Fin 2) (Fin 2) (Clf q)) (w : Fin 2 → Clf q) :
    qForm q A (g *ᵥ w) = qForm q (cliffordAdjoint q g * A * g) w := by
  simp only [qForm, cliffordAdjoint, mul_apply, of_apply, mulVec, dotProduct,
    Fin.sum_univ_two, map_add, bar_mul, add_mul, mul_add, mul_assoc]
  abel

end General

section Paper

variable {F : Type*} [Field F] [LinearOrder F]
  {W : Type*} [AddCommGroup W] [Module F W] (q : QuadraticForm F W)

/-- `A ∈ M_2(ℂ_n)_herm^pos` (L4653-4668): Clifford vector entries, `A = A^†`, and
`A = (a b; b̄ c)` with `a, c > 0` and `det A = ac - |b|² > 0`, where `|b|² = b b̄`.
Local definition. -/
def IsHermPos (A : Matrix (Fin 2) (Fin 2) (Clf q)) : Prop :=
  (∀ i j, A i j ∈ Vec q) ∧ A = cliffordAdjoint q A ∧
    ∃ a c d : F, A 0 0 = algebraMap F (Clf q) a ∧ A 1 1 = algebraMap F (Clf q) c ∧
      0 < a ∧ 0 < c ∧ algebraMap F (Clf q) (a * c) - A 0 1 * bar q (A 0 1) =
        algebraMap F (Clf q) d ∧ 0 < d

/-- `lem:qa-is-g-equivariant` (`cliff-revised-revision-01-auto.tex` L4773-4780):
"For all `g ∈ SL_2(ℂ_n)`, all `A ∈ M_2(ℂ_n)_herm^pos`, and all `w ∈ ℂ_n^2`, we have
`q_A(g w) = q_{g^† A g}(w)`."

Divergences (see the module docstring): the hypotheses `hg`, `hA` are not used
(`qForm_mul_vec` is the general identity); `q_B` is defined for every matrix `B`; `ℝ` is
replaced by a linearly ordered field `F` and `ℂ_n` by any `Clf q` over it. -/
theorem lem_qa_is_g_equivariant [IsStrictOrderedRing F] (g A : Matrix (Fin 2) (Fin 2) (Clf q))
    (_hg : InSL2 q ⊤ g) (_hA : IsHermPos q A) (w : Fin 2 → Clf q) :
    qForm q A (g *ᵥ w) = qForm q (cliffordAdjoint q g * A * g) w :=
  qForm_mul_vec q g A w

end Paper

end CliffAuto.Domains.QaEquivariant
