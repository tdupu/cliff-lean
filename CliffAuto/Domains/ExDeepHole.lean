import CliffAuto.Algorithms.DeepHole

/-!
# Example after `lem:deephole`: three instances of the distance lemma

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the example
following `lem:deephole` (L5356-5364):

> In what follows, `a ∈ V_n` satisfies `0 ≤ a_j ≤ 1/2` for all `j`, as in Lemma deephole.
> 1. If `n = 4, r₁ = 1, r₂ = 0`, then either `a = h` or `|a| ≤ 1`.
> 2. If `n = 4`, we can also say that for every `a` we have `|a| ≤ 1/√2` or `|a - h| ≤ 1/√2`.
> 3. If `n = 5, r₁ = 1, r₂ = 1/2`, then `|a| ≤ 1` or `|a - h| ≤ 1/2`. Another way of seeing the
>    same numbers is that `|a| ≤ 1/2` or `|a - h| ≤ 1`.

Main declarations (namespace `CliffAuto.Domains.ExDeepHole`): `item1`, `item2`, `item3`,
`item3'`, and `example_deephole` (all four together).

## Conventions (reused from `CliffAuto/Algorithms/DeepHole.lean`)

* `V_n` with `n = p + 1` is `E p = ℝ × ℝ^p` (coordinates `a = a_0 + a_1 i_1 + ⋯ + a_p i_p`),
  `|·|` is `eNorm`, and `h = deepHole p = (1/2, …, 1/2) = (1 + i_1 + ⋯ + i_{n-1})/2`.
  So `n = 4` is `p = 3` and `n = 5` is `p = 4`.
* `r₁, r₂` are the radii of `lem:deephole` (`r₁, r₂ ≥ 0`, `r₁² + r₂² = n/4`; conclusion
  `|a| ≤ r₁ ∨ |a - h| ≤ r₂`). Each item is the lemma at the pair
  `(1, 0)` (n = 4), `(1/√2, 1/√2)` (n = 4), `(1, 1/2)` and `(1/2, 1)` (n = 5); all four pairs
  satisfy `r₁² + r₂² = n/4`, so every printed inequality is TRUE (no counterexample exists).
* Item 1: `|a - h| ≤ 0` is rewritten as `a = h` (`eNorm_sub_le_zero`). The order of the
  disjuncts follows the print (`a = h ∨ |a| ≤ 1`).
* Item 3, "another way of seeing the same numbers": formalized as the second disjunction
  (`r₁ = 1/2, r₂ = 1`) holding for every `a`. Both item-3 disjunctions hold for every such `a`;
  they are not the same disjunction pointwise, so "the same" is read as "the same radii, swapped".

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor CliffAuto.Algorithms.DeepHole

noncomputable section

namespace CliffAuto.Domains.ExDeepHole

/-- `|y| ≤ 0` forces `y = 0`. -/
theorem eNorm_le_zero {p : ℕ} {y : E p} (hy : eNorm y ≤ 0) : y = 0 := by
  have h0 : y.1 ^ 2 + Q p y.2 ≤ 0 := Real.sqrt_eq_zero'.mp (le_antisymm hy (Real.sqrt_nonneg _))
  have hQ : 0 ≤ Q p y.2 := by
    rw [Q_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1]
  have h2 : Q p y.2 = 0 := by nlinarith [sq_nonneg y.1]
  rw [Q_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)] at h2
  ext i
  · exact h1
  · exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))

theorem eNorm_sub_le_zero {p : ℕ} {a b : E p} (h : eNorm (a - b) ≤ 0) : a = b :=
  sub_eq_zero.mp (eNorm_le_zero h)

/-- The coordinate hypothesis `0 ≤ a_j ≤ 1/2` for all `j = 0, …, p`. -/
def InBox {p : ℕ} (a : E p) : Prop := (0 ≤ a.1 ∧ a.1 ≤ 1 / 2) ∧ ∀ j, 0 ≤ a.2 j ∧ a.2 j ≤ 1 / 2

/-- **Item 1** (L5359): `n = 4`, `r₁ = 1`, `r₂ = 0`: `a = h` or `|a| ≤ 1`. -/
theorem item1 (a : E 3) (ha : InBox a) : a = deepHole 3 ∨ eNorm a ≤ 1 := by
  rcases deephole (r₁ := 1) (r₂ := 0) zero_le_one le_rfl (by norm_num) a ha.1 ha.2 with h | h
  · exact Or.inr h
  · exact Or.inl (eNorm_sub_le_zero h)

theorem inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- **Item 2** (L5360): `n = 4`: `|a| ≤ 1/√2` or `|a - h| ≤ 1/√2`. -/
theorem item2 (a : E 3) (ha : InBox a) :
    eNorm a ≤ 1 / Real.sqrt 2 ∨ eNorm (a - deepHole 3) ≤ 1 / Real.sqrt 2 := by
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  refine deephole hpos hpos ?_ a ha.1 ha.2
  rw [inv_sqrt_two_sq]; norm_num

/-- **Item 3** (L5361): `n = 5`, `r₁ = 1`, `r₂ = 1/2`: `|a| ≤ 1` or `|a - h| ≤ 1/2`. -/
theorem item3 (a : E 4) (ha : InBox a) : eNorm a ≤ 1 ∨ eNorm (a - deepHole 4) ≤ 1 / 2 :=
  deephole zero_le_one (by norm_num) (by norm_num) a ha.1 ha.2

/-- **Item 3, second form** (L5362): `n = 5`: `|a| ≤ 1/2` or `|a - h| ≤ 1`. -/
theorem item3' (a : E 4) (ha : InBox a) : eNorm a ≤ 1 / 2 ∨ eNorm (a - deepHole 4) ≤ 1 :=
  deephole (by norm_num) zero_le_one (by norm_num) a ha.1 ha.2

/-- The example after `lem:deephole` (`cliff-revised-revision-01-auto.tex`, L5356-5364), all
items together. -/
theorem example_deephole :
    (∀ a : E 3, InBox a → a = deepHole 3 ∨ eNorm a ≤ 1) ∧
    (∀ a : E 3, InBox a →
      eNorm a ≤ 1 / Real.sqrt 2 ∨ eNorm (a - deepHole 3) ≤ 1 / Real.sqrt 2) ∧
    (∀ a : E 4, InBox a → eNorm a ≤ 1 ∨ eNorm (a - deepHole 4) ≤ 1 / 2) ∧
    (∀ a : E 4, InBox a → eNorm a ≤ 1 / 2 ∨ eNorm (a - deepHole 4) ≤ 1) :=
  ⟨item1, item2, item3, item3'⟩

end CliffAuto.Domains.ExDeepHole
