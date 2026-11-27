import CliffAuto.Mobius.MagicCor

/-!
# `lem:deephole`: the distance lemma for the deep hole of `ℤ^n`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`lem:deephole` (L5533-5538, proof L5539-5545), with the deep hole
`h = (1 + i_1 + ⋯ + i_{n-1})/2` (L5528-5532). Main declaration:
`CliffAuto.Algorithms.DeepHole.deephole`.

## Conventions

* `V_n = Vec(CC_n)` with `n = p + 1`, in the coordinates `E p = ℝ × ℝ^p` of
  `CliffAuto.Mobius.Inverses`: `y ↦ vec p y = y₀ + y₁ i₁ + ⋯ + y_p i_p`.
* `|y|` is the Euclidean norm `eNorm y = √(y₀² + ⋯ + y_p²)` of `CliffAuto.Mobius.MagicCor`.
* `h` is `deepHole p = (1/2, (1/2, …, 1/2))`; `vec_deepHole` checks it is the printed element.

## Divergences

None in the statement. The coordinate-free core `deephole_coords` is the same statement on
`Fin n → ℝ` with `|·|` the Euclidean norm `√(∑ a_j²)`. The proof follows the printed one:
`(a_j - 1/2)² + a_j² = 1/4 - a_j + 2a_j² ≤ 1/4` on `[0, 1/2]`, so `|a - h|² + |a|² ≤ n/4`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor

noncomputable section

namespace CliffAuto.Algorithms.DeepHole

/-- Elementary core: if `r₁² + r₂² ≥ u + v` with `u, v ≥ 0` and `r₁, r₂ ≥ 0`, then
`√u ≤ r₁` or `√v ≤ r₂`. -/
theorem sqrt_le_or_sqrt_le {r₁ r₂ u v : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (h : u + v ≤ r₁ ^ 2 + r₂ ^ 2) : Real.sqrt u ≤ r₁ ∨ Real.sqrt v ≤ r₂ := by
  by_cases hu : u ≤ r₁ ^ 2
  · left; exact Real.sqrt_le_iff.mpr ⟨h₁, hu⟩
  · right
    exact Real.sqrt_le_iff.mpr ⟨h₂, by linarith [not_le.mp hu]⟩

/-- The pointwise inequality `(t - 1/2)² + t² ≤ 1/4` for `0 ≤ t ≤ 1/2`
(the minimum of `t - 2t²` on `[0, 1/2]` is `0`). -/
theorem pointwise {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : (t - 1 / 2) ^ 2 + t ^ 2 ≤ 1 / 4 := by
  nlinarith

/-- `lem:deephole` in plain coordinates `a = (a_0, …, a_{n-1}) ∈ ℝ^n`, `h = (1/2, …, 1/2)`. -/
theorem deephole_coords {n : ℕ} {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hr : r₁ ^ 2 + r₂ ^ 2 = n / 4) (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 / 2) :
    Real.sqrt (∑ j, a j ^ 2) ≤ r₁ ∨ Real.sqrt (∑ j, (a j - 1 / 2) ^ 2) ≤ r₂ := by
  apply sqrt_le_or_sqrt_le h₁ h₂
  rw [hr, ← Finset.sum_add_distrib]
  calc ∑ j, (a j ^ 2 + (a j - 1 / 2) ^ 2) ≤ ∑ _j : Fin n, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun j _ => by
          have := pointwise (ha j).1 (ha j).2; linarith
    _ = n / 4 := by simp; ring

/-- The deep hole `h = (1 + i_1 + ⋯ + i_{n-1})/2` of `ℤ^n`, in coordinates (`n = p + 1`). -/
def deepHole (p : ℕ) : E p := (1 / 2, fun _ => 1 / 2)

/-- `deepHole p` is the printed element `(1 + i_1 + ⋯ + i_p)/2` of `CC_{p+1}`. -/
theorem vec_deepHole (p : ℕ) :
    vec p (deepHole p) = (1 / 2 : ℝ) • (1 + ∑ j : Fin p, clfι (Q p) (Pi.single j 1)) := by
  have hw : (fun _ : Fin p => (1 / 2 : ℝ)) = (1 / 2 : ℝ) • ∑ j : Fin p, Pi.single j (1 : ℝ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [vec_apply, deepHole, hw, map_smul, map_sum, smul_add, Algebra.algebraMap_eq_smul_one]

theorem eNorm_sq_eq {p : ℕ} (y : E p) : y.1 ^ 2 + Q p y.2 = ∑ j : Fin (p + 1),
    (Fin.cons y.1 y.2 : Fin (p + 1) → ℝ) j ^ 2 := by
  rw [Fin.sum_univ_succ, Q_apply]; simp [sq]

/-- **`lem:deephole`** (`cliff-revised-revision-01-auto.tex`, L5533-5538). Let `r₁, r₂ ≥ 0`
with `r₁² + r₂² = n/4`. If `a = a_0 + a_1 i_1 + ⋯ + a_{n-1} i_{n-1} ∈ V_n` has
`0 ≤ a_j ≤ 1/2` for all `j`, then `|a| ≤ r₁` or `|a - h| ≤ r₂`.

Here `n = p + 1`, `a ∈ E p` are the coordinates of the Clifford vector `vec p a`, `|·|` is
`eNorm` and `h = deepHole p` (`vec_deepHole`). No divergence from the printed statement. -/
theorem deephole {p : ℕ} {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hr : r₁ ^ 2 + r₂ ^ 2 = ((p + 1 : ℕ) : ℝ) / 4) (a : E p)
    (ha₀ : 0 ≤ a.1 ∧ a.1 ≤ 1 / 2) (ha : ∀ j, 0 ≤ a.2 j ∧ a.2 j ≤ 1 / 2) :
    eNorm a ≤ r₁ ∨ eNorm (a - deepHole p) ≤ r₂ := by
  have hc : ∀ j, 0 ≤ (Fin.cons a.1 a.2 : Fin (p + 1) → ℝ) j ∧
      (Fin.cons a.1 a.2 : Fin (p + 1) → ℝ) j ≤ 1 / 2 := fun j =>
    Fin.cases ha₀ (fun i => ha i) j
  have key := deephole_coords h₁ h₂ hr _ hc
  have e1 : eNorm a = Real.sqrt (∑ j, (Fin.cons a.1 a.2 : Fin (p + 1) → ℝ) j ^ 2) := by
    rw [eNorm, eNorm_sq_eq]
  have e2 : eNorm (a - deepHole p) =
      Real.sqrt (∑ j, ((Fin.cons a.1 a.2 : Fin (p + 1) → ℝ) j - 1 / 2) ^ 2) := by
    rw [eNorm, eNorm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [deepHole]
  rw [e1, e2]; exact key

end CliffAuto.Algorithms.DeepHole
