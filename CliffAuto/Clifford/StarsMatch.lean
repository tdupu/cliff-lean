import CliffAuto.Clifford.GLGroup

/-!
# `cor:stars-match` of `cliff-revised-revision-01-auto.tex`

Corollary `cor:stars-match` (L2032-2039 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`):

> If `(a b; c d) ∈ SL_2(ℂ_n)` then `c^*a = a^*c, b^*d = d^*b, ab^* = ba^*, cd^* = dc^*`.

Main declarations:
* `stars_match_gl2`: the four identities for every `g ∈ GL_2(C)` (`def:gl2`, `glgGL2`),
  `C = Clf(W,q)` over any commutative ring `R` with `W` finitely generated;
* `cor_stars_match`: the statement as printed, for `SL_2(ℂ_n)` (`glgSL2`),
  `ℂ_n = Clf(ℝ^{n-1}, y_1^2 + ⋯ + y_{n-1}^2)` (L370-371).

Proof as in the text: `g^{-1} = Δ(g)^{-1} Adj(g)` is a two-sided inverse (`glg_inv_spec`,
from `lem:gl-is-group`); the off-diagonal entries of `Adj(g) g = Δ(g)` give
`d^*b = b^*d` and `a^*c = c^*a`, and `ab^* = ba^*`, `cd^* = dc^*` are item (2) of `def:gl2`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-10, working for Taylor Dupuy. The Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra

section General

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  (q : QuadraticForm R W) [Module.Finite R W]

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

omit [Module.Finite R W] in
/-- The entries of `Adj(g) g`. -/
theorem starsMatch_adj_mul (g : M₂) : cliffordAdj q g * g =
    !![transpose q (g 1 1) * g 0 0 - transpose q (g 0 1) * g 1 0,
      transpose q (g 1 1) * g 0 1 - transpose q (g 0 1) * g 1 1;
      transpose q (g 0 0) * g 1 0 - transpose q (g 1 0) * g 0 0,
      transpose q (g 0 0) * g 1 1 - transpose q (g 1 0) * g 0 1] := by
  rw [Matrix.eta_fin_two g]
  simp only [cliffordAdj, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    neg_mul]
  rw [glg_fin_two_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

/-- `cor:stars-match` for `GL_2(C)` (generalization of the printed statement, see
`cor_stars_match`): for `g = (a b; c d) ∈ GL_2(C)` (`def:gl2`), `C = Clf(W,q)` with `W` a
finitely generated `R`-module, `c^*a = a^*c`, `b^*d = d^*b`, `ab^* = ba^*`, `cd^* = dc^*`. -/
theorem stars_match_gl2 {g : M₂} (hg : g ∈ glgGL2 q) :
    transpose q (g 1 0) * g 0 0 = transpose q (g 0 0) * g 1 0 ∧
      transpose q (g 0 1) * g 1 1 = transpose q (g 1 1) * g 0 1 ∧
      g 0 0 * transpose q (g 0 1) = g 0 1 * transpose q (g 0 0) ∧
      g 1 0 * transpose q (g 1 1) = g 1 1 * transpose q (g 1 0) := by
  obtain ⟨⟨u, hu0⟩, h2, -⟩ := id hg
  have hu : g * cliffordAdj q g = algebraMap R M₂ (u : R) := (glg_cond_i q g u).2 ⟨hu0, h2⟩
  have hl := (glg_inv_spec q hg hu).2.1
  have hag : cliffordAdj q g * g = algebraMap R M₂ (u : R) := by
    have := congrArg (fun A => (u : R) • A) hl
    simp only [smul_mul_assoc, smul_smul, Units.mul_inv, one_smul] at this
    rw [this, Algebra.algebraMap_eq_smul_one]
  rw [starsMatch_adj_mul, algebraMap_fin_two, glg_fin_two_eq_iff] at hag
  obtain ⟨-, h01, h10, -⟩ := hag
  refine ⟨(sub_eq_zero.1 h10).symm, (sub_eq_zero.1 h01).symm, h2.1, h2.2⟩

end General

/-- The form `f_{n-1} = y_1^2 + ⋯ + y_{n-1}^2` on `ℝ^{n-1}`, so that
`ℂ_n = Clf(ℝ^{n-1}, f_{n-1})` (L370-371); in the convention `Clf q = CliffordAlgebra (-q)`,
the generators satisfy `i_a^2 = -1`. -/
noncomputable abbrev starsFn (n : ℕ) : QuadraticForm ℝ (Fin (n - 1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ => (1 : ℝ))

/-- `cor:stars-match` (corollary at L2032-2035 of `cliff-revised-revision-01-auto.tex`):
"If `(a b; c d) ∈ SL_2(ℂ_n)` then `c^*a = a^*c, b^*d = d^*b, ab^* = ba^*, cd^* = dc^*`."

`SL_2(ℂ_n)` is the group of `def:gl2` with `Δ = 1` (`glgSL2`), as L413 of the text says.
No divergence: the statement is formalized as printed. `stars_match_gl2` proves it more
generally for `GL_2(C)` over any commutative ring with `W` finitely generated. -/
theorem cor_stars_match (n : ℕ) {g : Matrix (Fin 2) (Fin 2) (Clf (starsFn n))}
    (hg : g ∈ glgSL2 (starsFn n)) :
    transpose _ (g 1 0) * g 0 0 = transpose _ (g 0 0) * g 1 0 ∧
      transpose _ (g 0 1) * g 1 1 = transpose _ (g 1 1) * g 0 1 ∧
      g 0 0 * transpose _ (g 0 1) = g 0 1 * transpose _ (g 0 0) ∧
      g 1 0 * transpose _ (g 1 1) = g 1 1 * transpose _ (g 1 0) :=
  stars_match_gl2 (starsFn n) hg.1

end CliffAuto.Clifford
