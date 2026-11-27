import CliffAuto.Clifford.SameNorms

/-!
# `cor:norms-over-q`: the Clifford norm on `(-d_1,…,-d_n / ℚ)^mon`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L1717-1723.
Main declaration: `CliffAuto.Clifford.norms_over_q`.

Derived from `nrd_eq_sum_of_isScalar` (`SameNorms.lean`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra Module

section WeightedSum

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (d : ι → ℚ)

/-- The form `d_1 y_1² + ⋯ + d_n y_n²` on `ℚ^ι`, so that `Clf (wSumSq d)` is the paper's
`(-d_1,…,-d_n / ℚ)` with generators `γ_j = clfι _ (Pi.single j 1)`, `γ_j² = -d_j`. -/
noncomputable abbrev wSumSq : QuadraticForm ℚ (ι → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ d

theorem wSumSq_basisFun (i : ι) : wSumSq d (Pi.basisFun ℚ ι i) = d i := by
  classical
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem isOrthoBasis_wSumSq : IsOrthoBasis (wSumSq d) (Pi.basisFun ℚ ι) := by
  classical
  intro i j hij
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Pi.basisFun_apply,
    Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

/-- The generators square to `-d_j`. -/
theorem gamma_sq (j : ι) :
    clfι (wSumSq d) (Pi.basisFun ℚ ι j) * clfι (wSumSq d) (Pi.basisFun ℚ ι j) =
      algebraMap ℚ (Clf (wSumSq d)) (-d j) := by
  rw [clfι_sq, wSumSq_basisFun, map_neg]

/-- `γ_S` has Clifford norm `∏_{i ∈ S} d_i`. -/
theorem nrd_gammaS (s : Finset ι) :
    nrd (wSumSq d) (gammaS (wSumSq d) (Pi.basisFun ℚ ι) s) =
      algebraMap ℚ (Clf (wSumSq d)) (∏ i ∈ s, d i) := by
  rw [nrd, gammaS_mul_bar_self]
  simp only [wSumSq_basisFun]

/-- The coordinates are those in the paper's basis `γ_S`. -/
theorem clfBasis_wSumSq_eq_gammaS (s : Finset ι) :
    clfBasis (wSumSq d) (Pi.basisFun ℚ ι) s = gammaS (wSumSq d) (Pi.basisFun ℚ ι) s :=
  clfBasis_eq_gammaS (isOrthoBasis_wSumSq d) s

/-- General index version of `norms_over_q` (positivity of `d` is not needed). -/
theorem norms_over_q_general {a : Clf (wSumSq d)} (ha : a ∈ cliffordMonoid (wSumSq d)) :
    nrd (wSumSq d) a = algebraMap ℚ (Clf (wSumSq d))
      (∑ s, ((clfBasis (wSumSq d) (Pi.basisFun ℚ ι)).repr a s) ^ 2 * ∏ i ∈ s, d i) := by
  obtain ⟨⟨r, hr⟩, -⟩ := ha
  rw [hr, nrd_eq_sum_of_isScalar two_ne_zero (isOrthoBasis_wSumSq d) hr]
  simp only [wSumSq_basisFun]

end WeightedSum

/-- `cor:norms-over-q` (auto tex L1717-1723):
"Let `d_1, …, d_n` be positive rational numbers. On the Clifford monoid of
`(-d_1,…,-d_n / ℚ)`, the Clifford norm `nrd(a) = a ā` coincides with the scaled Euclidean norm
for which the set `{γ_S : S ⊆ {1,2,…,n}}` is orthogonal and `γ_S` has norm `∏_{i ∈ S} d_i`,
where `γ_1,…,γ_n` are the generators, `γ_j² = -d_j`."

Formalized as: with `q = d_1 y_1² + ⋯ + d_n y_n²` on `ℚ^n` (`Clf q` has `γ_j² = -d_j`,
`gamma_sq`), for `a` in `cliffordMonoid q`, `a ā = ∑_S a_S² ∏_{i ∈ S} d_i` (as a scalar),
where `a_S` is the coordinate of `a` in `clfBasis`, which is the paper's basis `γ_S`
(`clfBasis_wSumSq_eq_gammaS`). The right side is the quadratic form for which the `γ_S` are
orthogonal with `|γ_S|² = ∏_{i ∈ S} d_i`.

Divergences:
* Indices are `Fin n` (`{0,…,n-1}`) instead of `{1,…,n}`.
* The hypothesis `0 < d_i` is kept for fidelity but is not used: the identity holds for all
  `d_i ∈ ℚ` (`norms_over_q_general`). Only the condition `a ā ∈ ℚ` of the Clifford monoid is
  used.
* The proof is not the manuscript's embedding into `CC_n` (which needs `√d_j ∈ ℝ`); it applies
  `nrd_eq_sum_of_isScalar` directly over `ℚ` to the orthogonal basis. -/
theorem norms_over_q (n : ℕ) (d : Fin n → ℚ) (_hd : ∀ i, 0 < d i)
    {a : Clf (wSumSq d)} (ha : a ∈ cliffordMonoid (wSumSq d)) :
    nrd (wSumSq d) a = algebraMap ℚ (Clf (wSumSq d))
      (∑ s, ((clfBasis (wSumSq d) (Pi.basisFun ℚ (Fin n))).repr a s) ^ 2 * ∏ i ∈ s, d i) :=
  norms_over_q_general d ha

end CliffAuto.Clifford
