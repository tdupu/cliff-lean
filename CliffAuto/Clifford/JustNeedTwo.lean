import CliffAuto.Clifford.GL2
import CliffAuto.Orders.NoZeroDivisors

/-!
# `lem:just-need-two`: two vector ratios suffice for `SL_2(O)`

Manuscript: `cliff-revised-revision-01-auto.tex`, `lem:just-need-two` (lines 3247-3257).
It uses `thm:gl2-short` (L1878-1890, description `eqn:simple-defn` of `GL_2(C)`) and the
definition of the Clifford-Bianchi group `SL_2(O) = SL_2(ℂ_n) ∩ M_2(O)` (L464).

Sign convention: the paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`;
see `CliffAuto.Clifford.Basic`.

## Proof used

The printed proof derives `b a^* ∈ V_n` from `(a⁻¹b)^* ∈ V_n` with the Useful Lemma
(`lem:useful`). Here a shorter route is used, needing only the definition of the Clifford
monoid: with `v = a⁻¹ b ∈ Vec`, `a b^* = a v^* a^*`, and `a Vec a^* ⊆ Vec` because
`a ∈ C^mon`. Likewise `d c^* = c w^* c^*` with `w = c⁻¹ d`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor
Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel; the
fidelity of the statement to the manuscript has NOT been reviewed by a human. Responsibility
for the mathematics stays with the human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

/-- The Clifford-Bianchi group `SL_2(O)` (L464), written with the description
`eqn:simple-defn` of `thm:gl2-short` (L1878-1890) at `Δ = 1`: the matrix has entries in `O`
and in the Clifford monoid `C^mon`, `Δ(g) = a d^* - b c^* = 1`, and `a b^*, d c^* ∈ Vec`.
Entries are `a = g 0 0`, `b = g 0 1`, `c = g 1 0`, `d = g 1 1`. -/
def InSL2 (O : Subring (Clf q)) (g : Matrix (Fin 2) (Fin 2) (Clf q)) : Prop :=
  (∀ i j, g i j ∈ O) ∧ (∀ i j, g i j ∈ cliffordMonoid q) ∧ pseudodet q g = 1 ∧
    g 0 0 * transpose q (g 0 1) ∈ Vec q ∧ g 1 1 * transpose q (g 1 0) ∈ Vec q

/-- If `x ∈ C^mon` is invertible and `x⁻¹ y ∈ Vec`, then `x y^* ∈ Vec`. Over any
commutative ring. -/
theorem mul_transpose_mem_Vec_of_inv_mul {R : Type*} [CommRing R] {W : Type*}
    [AddCommGroup W] [Module R W] (q : QuadraticForm R W) {x y : Clf q}
    (hx : x ∈ cliffordMonoid q) (hxu : IsUnit x) (hv : Ring.inverse x * y ∈ Vec q) :
    x * transpose q y ∈ Vec q := by
  have hy : x * (Ring.inverse x * y) = y := Ring.mul_inverse_cancel_left x y hxu
  rw [← hy, transpose_mul, ← mul_assoc]
  exact hx.2 _ (transpose_mem_Vec q hv)

/-- Over a field, with `Clf(q)` finite and `(W,q)` strongly anisotropic, a nonzero element
of the Clifford monoid is invertible (the fact the paper uses through
`cor:no-zero-divisors`, L2942-2954, as "`a ≠ 0`, so `a⁻¹` exists"). -/
theorem isUnit_of_mem_cliffordMonoid [Module.Finite F (Clf q)] (ρ : Clf q →ₗ[F] F)
    (_hρ : ρ 1 = 1) (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ) {x : Clf q}
    (hx : x ∈ cliffordMonoid q) (hx0 : x ≠ 0) : IsUnit x := by
  obtain ⟨⟨r, hr⟩, -⟩ := hx
  have hr0 : r ≠ 0 := by
    intro h0
    apply hx0
    apply hq
    rw [CliffAuto.Orders.bigForm_apply]
    change ρ (nrd q x) = 0
    rw [hr, h0, map_zero, map_zero]
  obtain ⟨hu, -⟩ := conjugations_1 q (a := x) ⟨Units.mk0 r hr0, by simpa using hr⟩
  exact hu

/-- `lem:just-need-two` (`cliff-revised-revision-01-auto.tex`, lines 3247-3251):

"Let `O` be a `*`-stable order and let `g = (a b; c d) ∈ M_2(O)` with
`a,b,c,d ∈ O^mon`, `Δ = ad^* - bc^* = 1`. If `a,c ≠ 0` and `a⁻¹b, c⁻¹d ∈ V_n` then
`g ∈ SL_2(O)`."

Divergences (all recorded here):
* `SL_2(O)` is `InSL2`, i.e. `SL_2(ℂ_n) ∩ M_2(O)` (L464) with `SL_2` given by the
  description `eqn:simple-defn` of `thm:gl2-short` at `Δ = 1`. `def:gl2` itself and
  `thm:gl2-short` are not formalized (only their computational cores, in
  `CliffAuto.Clifford.GL2`); the printed proof also goes through `thm:gl2-short`.
* The ambient algebra is `K = Clf(W,q)` over an arbitrary field `F` (the paper: `K` over
  `ℚ` for a positive definite rational form, inside `ℂ_n`). Positive definiteness is replaced
  by strong anisotropy (`def:strongly-anisotropic`, with the scalar-part functional `ρ` as
  in `CliffAuto.Orders.NoZeroDivisors`) and `[Module.Finite F (Clf q)]`; these are used only
  to invert `a` and `c` from `a, c ≠ 0`.
* `V_n` is replaced by `Vec(K)`: since `a⁻¹b, c⁻¹d ∈ K`, membership in `V_n` is membership
  in `Vec(K) = K ∩ V_n` (L473). `a⁻¹` is `Ring.inverse a`.
* "Order" is weakened to any subring `O` of `K`; `O^mon` is `O ∩ K^mon`. The hypotheses
  "`*`-stable" (`hO`) and `b, d ∈ C^mon` are kept for fidelity; `hO` is unused.
* The proof does not use the Useful Lemma (see the module docstring). -/
theorem just_need_two [Module.Finite F (Clf q)] (ρ : Clf q →ₗ[F] F) (hρ : ρ 1 = 1)
    (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ) (O : Subring (Clf q))
    (_hO : ∀ x ∈ O, transpose q x ∈ O) (g : Matrix (Fin 2) (Fin 2) (Clf q))
    (hgO : ∀ i j, g i j ∈ O) (hgmon : ∀ i j, g i j ∈ cliffordMonoid q)
    (hΔ : pseudodet q g = 1) (ha0 : g 0 0 ≠ 0) (hc0 : g 1 0 ≠ 0)
    (hab : Ring.inverse (g 0 0) * g 0 1 ∈ Vec q)
    (hcd : Ring.inverse (g 1 0) * g 1 1 ∈ Vec q) :
    InSL2 q O g := by
  refine ⟨hgO, hgmon, hΔ, ?_, ?_⟩
  · exact mul_transpose_mem_Vec_of_inv_mul q (hgmon 0 0)
      (isUnit_of_mem_cliffordMonoid q ρ hρ hq (hgmon 0 0) ha0) hab
  · -- `c d^* ∈ Vec`, then `d c^* = (c d^*)^*`
    have h := mul_transpose_mem_Vec_of_inv_mul q (hgmon 1 0)
      (isUnit_of_mem_cliffordMonoid q ρ hρ hq (hgmon 1 0) hc0) hcd
    have := transpose_mem_Vec q h
    rwa [transpose_mul, transpose_transpose] at this

end CliffAuto.Clifford
