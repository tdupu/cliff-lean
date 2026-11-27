import CliffAuto.Mobius.GMtoGL2
import CliffAuto.Clifford.GL2Short

/-!
# `prop:vn-equalities`: `Δ(g) = Δ(g₁) ∈ ℝ^×` and `c^*a, b^*d, ab^*, cd^* ∈ V_n`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`prop:vn-equalities`, line 4008 (§`sec:mobius`). Main result: `vn_equalities`.

## Proof used

The first statement is `lem:inverses` (`Inverses.inverses_relations`), as in the tex.
For the memberships the tex applies `eqn:simple-defn` (`thm:gl2-short`) to `g` and to
`g^{-1} = Δ^{-1} g₁`. The Lean `thm:gl2-short` (`CliffAuto/Clifford/GL2Short.lean`) carries a
strong-anisotropy hypothesis that has not been verified for `C_n` in this workspace, so we use
only the hypothesis-free half of its argument:

* `gm_to_gl2` gives `g ∈ GL₂(C_n)` and each entry of `g` is `0` or in `C_n^×`; the Clifford group
  is closed under `x ↦ x^*` (`AffineMoebius.reverse_mem_cliffordGroup`).
* `mem_Vec_of_bar_mul` (the step `key` of `gl2s_long_subset`, with `x ∈ C_n^× ∪ {0}` in place of
  strong anisotropy): if `x ∈ C_n^× ∪ {0}` and `x̄ y ∈ V_n`, then `x y^* ∈ V_n`, because
  `x (x̄ y) x^* = nrd(x) y x^*` and `nrd(x) ≠ 0` for a unit `x`.
* `ab^*`, `dc^*`: from `āb, d̄c ∈ V_n` (`gl2s_inv_facts`, i.e. `g^{-1} ∈ GL₂(C_n)`), then
  `cd^* = dc^*` (item (2) of `def:gl2`).
* `a^*c`, `d^*b` (with `x = a^*, d^*`): from `ac̄, bd̄ ∈ V_n` (item (4) of `def:gl2`), after
  applying `‾` and `*`; then `c^*a = (a^*c)^*` and `b^*d = (d^*b)^*`, as `V_n` is closed
  under `*`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.VnEqualities

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.AffineMoebius
  CliffAuto.Mobius.GMtoGL2

noncomputable section

variable {p : ℕ}

/-- If `x ∈ C_n^× ∪ {0}` and `x̄ y ∈ V_n`, then `x y^* ∈ V_n`. -/
theorem mem_Vec_of_bar_mul {x y : C p} (hx : x ∈ cliffordGroup (Q p) ∨ x = 0)
    (hxy : bar (Q p) x * y ∈ Vec (Q p)) : x * reverse y ∈ Vec (Q p) := by
  rcases hx with hx | rfl
  swap
  · rw [zero_mul]; exact (Vec (Q p)).zero_mem
  obtain ⟨⟨⟨n, hn⟩, hxV⟩, hxu⟩ := hx
  change IsUnit x at hxu
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, nrd] at hn
    have hb : bar (Q p) x = 0 := by
      obtain ⟨u, rfl⟩ := hxu
      have := congrArg (fun z => (↑u⁻¹ : C p) * z) hn
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using this
    have hx0 : x = 0 := by rw [← bar_bar (Q p) x, hb, map_zero]
    rw [hx0] at hxu
    exact not_isUnit_zero hxu
  have h := hxV _ hxy
  have e : x * (bar (Q p) x * y) * transpose (Q p) x = n • (y * transpose (Q p) x) := by
    rw [← algebraMap_mul_eq_smul, ← hn, nrd]; simp only [mul_assoc]
  rw [e] at h
  have := transpose_mem_Vec (Q p) (mem_Vec_of_smul_mem (Q p) hn0 h)
  rwa [transpose_mul, transpose_transpose] at this

/-- **`prop:vn-equalities`** (auto tex `cliff-revised-revision-01-auto.tex`, label
`prop:vn-equalities`, line 4008):

> If `g` is as in Theorem `thm:gm-to-gl2`, then `Δ(g) = Δ(g₁) ∈ ℝ^×`, and
> `c^*a, b^*d, ab^*, cd^* ∈ V_n` (`E:conditions`).

Conventions (as in `CliffAuto/Mobius/Inverses.lean` and `GMtoGL2.lean`): `C_n` is
`C p = Clf (Q p)` with `p = n - 1`; `g = (a b; c d)` is `!![g 0 0, g 0 1; g 1 0, g 1 1]`; "as in
`thm:gm-to-gl2`" (i.e. as in `def:moebius`) is `IsMoebiusMatrix p g`; `x^*` is
`CliffordAlgebra.reverse`; `V_n = ℝ ⊕ span(i₁,…,i_{n-1})` is `Vec (Q p)`;
`g₁ = (d^*, -b^*; -c^*, a^*)` is `cliffordAdj (Q p) g`; `Δ(h) = h₀₀ h₁₁^* - h₀₁ h₁₀^*` is
`pseudodet (Q p) h`; "`Δ(g) = Δ(g₁) ∈ ℝ^×`" is read as: both equal `Δ · 1` for one real
`Δ ≠ 0`.

Divergences: none in the statement. The proof of the memberships does not go through
`eqn:simple-defn` (see the module docstring). -/
theorem vn_equalities {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    (∃ Δ : ℝ, Δ ≠ 0 ∧ pseudodet (Q p) g = algebraMap ℝ (C p) Δ ∧
        pseudodet (Q p) (cliffordAdj (Q p) g) = algebraMap ℝ (C p) Δ) ∧
      reverse (g 1 0) * g 0 0 ∈ Vec (Q p) ∧
      reverse (g 0 1) * g 1 1 ∈ Vec (Q p) ∧
      g 0 0 * reverse (g 0 1) ∈ Vec (Q p) ∧
      g 1 0 * reverse (g 1 1) ∈ Vec (Q p) := by
  obtain ⟨Δ, hΔ, -, -, -, -, -, -, -, -, hpd, hpd1, -, -⟩ := inverses_relations hg
  obtain ⟨hGL, hent⟩ := gm_to_gl2 hg
  have hgrp : ∀ i j, reverse (g i j) ∈ cliffordGroup (Q p) ∨ reverse (g i j) = 0 := by
    intro i j
    rcases hent i j with h | h
    · exact Or.inl (reverse_mem_cliffordGroup h)
    · right; rw [h, map_zero]
  obtain ⟨-, hba, hdc⟩ := gl2s_inv_facts (Q p) hGL
  have hab1 : bar (Q p) (g 0 0) * g 0 1 ∈ Vec (Q p) := by
    have := bar_mem_Vec (Q p) (parity_mem_Vec (Q p) hba)
    rwa [map_mul, parity_transpose, parity_parity, bar_mul, bar_bar] at this
  have hdc1 : bar (Q p) (g 1 1) * g 1 0 ∈ Vec (Q p) := by
    have := parity_mem_Vec (Q p) hdc
    rwa [map_mul, parity_transpose, parity_parity] at this
  obtain ⟨hac, hbd⟩ := hGL.2.2.2.1
  -- `a^* c ∈ V_n` from `a c̄ ∈ V_n`
  have hac1 : reverse (g 0 0) * g 1 0 ∈ Vec (Q p) := by
    have h0 : bar (Q p) (reverse (g 0 0)) * reverse (g 1 0) ∈ Vec (Q p) := by
      have := transpose_mem_Vec (Q p) (bar_mem_Vec (Q p) hac)
      rw [bar_mul, bar_bar, transpose_mul, transpose_bar] at this
      exact (bar_transpose (Q p) (g 0 0)).symm ▸ this
    have := mem_Vec_of_bar_mul (hgrp 0 0) h0
    rwa [reverse_reverse] at this
  -- `d^* b ∈ V_n` from `b d̄ ∈ V_n`
  have hdb1 : reverse (g 1 1) * g 0 1 ∈ Vec (Q p) := by
    have h0 : bar (Q p) (reverse (g 1 1)) * reverse (g 0 1) ∈ Vec (Q p) := by
      have := transpose_mem_Vec (Q p) hbd
      rw [transpose_mul, transpose_bar] at this
      exact (bar_transpose (Q p) (g 1 1)).symm ▸ this
    have := mem_Vec_of_bar_mul (hgrp 1 1) h0
    rwa [reverse_reverse] at this
  refine ⟨⟨Δ, hΔ, hpd, hpd1⟩, ?_, ?_, ?_, ?_⟩
  · have := transpose_mem_Vec (Q p) hac1
    rwa [transpose_mul, transpose_transpose] at this
  · have := transpose_mem_Vec (Q p) hdb1
    rwa [transpose_mul, transpose_transpose] at this
  · exact mem_Vec_of_bar_mul (hent 0 0) hab1
  · have h := mem_Vec_of_bar_mul (hent 1 1) hdc1
    have hrel : g 1 0 * transpose (Q p) (g 1 1) = g 1 1 * transpose (Q p) (g 1 0) := hGL.2.1.2
    change g 1 0 * transpose (Q p) (g 1 1) ∈ Vec (Q p)
    rw [hrel]; exact h

end
end CliffAuto.Mobius.VnEqualities
