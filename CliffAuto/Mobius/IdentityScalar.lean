import CliffAuto.Clifford.Basic

/-!
# `lem:identity-scalar`: a matrix inducing the identity Möbius map is scalar

Target: `cliff-revised-revision-01-auto.tex`, `lem:identity-scalar` (L3912-3915), in the
Möbius-transformation subsection (`def:moebius`, L3896; `thm:gm-to-gl2`, L3906).

Sign convention: the paper's `Clf(W,q)` (`v^2 = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`; see `CliffAuto.Clifford.Basic`. The Clifford numbers
`CC_n = Clf(ℝ^{n-1}, y_1^2 + ⋯ + y_{n-1}^2)` (L370-373) are `Clf (cliffordNumbersForm n)`,
and the Clifford vectors `V_n` (L377) are `Vec (cliffordNumbersForm n)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`,
running in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and
proofs in this file are AI-generated. The proofs are checked by the Lean kernel; the
fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Mobius

open CliffordAlgebra CliffAuto.Clifford

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-- An element commuting with every Clifford vector is central: the Clifford vectors
generate `Clf(W,q)` as an algebra (proof of `lem:identity-scalar`, last sentence). -/
theorem mem_center_of_commute_Vec {a : Clf q} (h : ∀ x ∈ Vec q, a * x = x * a) :
    a ∈ Subalgebra.center R (Clf q) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using CliffordAlgebra.induction with
  | algebraMap r => exact (h _ (algebraMap_mem_Vec q r)).symm
  | ι w => exact (h _ (clfι_mem_Vec q w)).symm
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

/-- Core of `lem:identity-scalar` (L3912-3921), over any commutative ring `R` in which `2`
is a unit: if `a x + b = x (c x + d)` for every Clifford vector `x`, then `b = c = 0`,
`a = d`, and `a` is central. Only the values at `x = 0, 1, -1` and the commutation
`a x = x a` are used; the value at `∞` is not needed. -/
theorem identity_scalar_core (h2 : IsUnit (2 : R)) {a b c d : Clf q}
    (h : ∀ x ∈ Vec q, a * x + b = x * (c * x + d)) :
    b = 0 ∧ c = 0 ∧ a = d ∧ a ∈ Subalgebra.center R (Clf q) := by
  have h1 : (1 : Clf q) ∈ Vec q := by simpa using algebraMap_mem_Vec q 1
  have h0 := h 0 (Submodule.zero_mem _)
  simp only [mul_zero, zero_add, zero_mul] at h0
  have hp := h 1 h1
  have hm := h (-1) (Submodule.neg_mem _ h1)
  simp only [h0, add_zero, mul_one, one_mul, mul_neg, neg_mul] at hp hm
  have h2c : (2 : R) • c = 0 := by
    rw [two_smul]
    have := congrArg (· + a) hm
    simp only [neg_add_cancel, neg_add_rev, neg_neg] at this
    rw [this, hp]; abel
  have hc : c = 0 := by
    obtain ⟨u, hu⟩ := h2
    have := congrArg (fun z => (↑u⁻¹ : R) • z) h2c
    simpa [← hu, smul_smul] using this
  have had : a = d := by rw [hp, hc, zero_add]
  refine ⟨h0, hc, had, mem_center_of_commute_Vec q fun x hx => ?_⟩
  have := h x hx
  rw [h0, hc, ← had, zero_mul, zero_add, add_zero] at this
  exact this

/-- The quadratic form `f_{n-1} = y_1^2 + ⋯ + y_{n-1}^2` on `ℝ^{n-1}` (L370-371), so that
`CC_n = Clf (cliffordNumbersForm n)` with `i_a^2 = -1`. -/
noncomputable abbrev cliffordNumbersForm (n : ℕ) : QuadraticForm ℝ (Fin (n - 1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ => (1 : ℝ))

/-- `lem:identity-scalar` (`cliff-revised-revision-01-auto.tex`, L3912-3915):
"If for all `x ∈ S^n = V_n ∪ {∞}` we have `(ax+b)(cx+d)^{-1} = x`, then
`(a b; c d) = (z 0; 0 z)` for some `z ∈ Z(CC_n)`."

Formalization: `CC_n = Clf (cliffordNumbersForm n)`, `V_n = Vec (cliffordNumbersForm n)`,
`Z(CC_n) = Subalgebra.center ℝ CC_n`; the hypothesis at `x ∈ V_n` is read as
"`cx+d` is invertible and `(ax+b)(cx+d)^{-1} = x`" (`Ring.inverse`).

Divergences (all strengthen the lemma):
* the hypothesis at `x = ∞` is dropped: the conclusion follows from the hypothesis on
  `V_n` alone (the paper uses `∞` only to get `c = 0`, which we get from `x = ±1`);
* `identity_scalar_core` proves the same conclusion from the weaker hypothesis
  `ax + b = x(cx+d)` on `V_n`, over any commutative ring with `2` a unit and any `(W,q)`. -/
theorem identity_scalar (n : ℕ) {a b c d : Clf (cliffordNumbersForm n)}
    (h : ∀ x ∈ Vec (cliffordNumbersForm n),
      IsUnit (c * x + d) ∧ (a * x + b) * Ring.inverse (c * x + d) = x) :
    ∃ z ∈ Subalgebra.center ℝ (Clf (cliffordNumbersForm n)),
      !![a, b; c, d] = !![z, 0; 0, z] := by
  have h' : ∀ x ∈ Vec (cliffordNumbersForm n), a * x + b = x * (c * x + d) := by
    intro x hx
    obtain ⟨hu, he⟩ := h x hx
    obtain ⟨u, hu⟩ := hu
    rw [← hu, Ring.inverse_unit] at he
    calc a * x + b = (a * x + b) * ↑u⁻¹ * u := by rw [Units.inv_mul_cancel_right]
      _ = x * u := by rw [he]
      _ = x * (c * x + d) := by rw [hu]
  obtain ⟨hb, hc, had, hz⟩ :=
    identity_scalar_core _ (isUnit_iff_ne_zero.mpr two_ne_zero) h'
  exact ⟨a, hz, by rw [hb, hc, ← had]⟩

end CliffAuto.Mobius
