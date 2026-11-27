import CliffAuto.Clifford.Conjugations

/-!
# No zero-divisors in the Clifford monoid of a strongly anisotropic space

Manuscript: `cliff-revised-revision-01-auto.tex`, `cor:no-zero-divisors` (lines 2942–2946),
using the big form (definition before `def:strongly-anisotropic`, lines 1536–1547) and
`def:strongly-anisotropic` (lines 1551–1554).

Sign convention: the paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`;
see `CliffAuto.Clifford.Basic`.

## The big form

The paper defines `q̂(a)` as the `γ_∅`-coordinate of `a ā`, for the basis `γ_S` of `Clf(W,q)`
built from a basis of the free module `W`. Mathlib does not provide the basis `γ_S` over a
general commutative ring (the free-basis theorem without `2` invertible), so here the
`γ_∅`-coordinate is replaced by an arbitrary `R`-linear "scalar part" `ρ : Clf(W,q) → R` with
`ρ(1) = 1` (`bigForm q ρ`, `IsStronglyAnisotropic q ρ`). The `γ_∅`-coordinate is such a `ρ`, so
the theorem below implies the printed statement for the paper's `q̂`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent of a Claude Code / Claude Agent SDK workflow) for Taylor Dupuy on 2026-11-09.
The Lean statement is an AI translation of the manuscript statement; the proof was produced
by the agent and is checked by Lean. No human has reviewed this file yet. Responsibility for
the mathematics remains with the human authors of the manuscript.
-/

namespace CliffAuto.Orders

open CliffAuto.Clifford

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-- The big form `q̂(a) = ρ(a ā)` (definition before `def:strongly-anisotropic`, lines
1536–1547), where `ρ : Clf(W,q) → R` plays the role of the `γ_∅`-coordinate. It is the
quadratic form of the bilinear form `(a, b) ↦ ρ(a b̄)`. -/
def bigForm (ρ : Clf q →ₗ[R] R) : QuadraticForm R (Clf q) :=
  LinearMap.BilinMap.toQuadraticMap (((LinearMap.mul R (Clf q)).compl₂ (bar q)).compr₂ ρ)

theorem bigForm_apply (ρ : Clf q →ₗ[R] R) (a : Clf q) : bigForm q ρ a = ρ (a * bar q a) :=
  rfl

/-- `def:strongly-anisotropic` (lines 1551–1554): `(W,q)` is strongly anisotropic if the big
form `q̂` on `Clf(W,q)` is anisotropic. The scalar-part functional `ρ` is a parameter (see the
module docstring). -/
def IsStronglyAnisotropic (ρ : Clf q →ₗ[R] R) : Prop :=
  (bigForm q ρ).Anisotropic

/-- `cor:no-zero-divisors` (`cliff-revised-revision-01-auto.tex`, lines 2942–2946):

"Let `R` be an integral domain, let `W` be a free `R`-module, and let `(W,q)` be a strongly
anisotropic quadratic space. Then no nonzero element of `Clf(q)^mon` is a left or right
zero-divisor."

Formalized as: for `v ≠ 0` in the Clifford monoid, `a v = 0 → a = 0` (not a right
zero-divisor) and `v a = 0 → a = 0` (not a left zero-divisor).

Divergences:
* The big form is taken with respect to any `R`-linear `ρ : Clf(W,q) → R` with `ρ 1 = 1`
  instead of the `γ_∅`-coordinate of the basis `γ_S` (not available in Mathlib over a general
  ring). The `γ_∅`-coordinate is such a `ρ`, so this is a generalization.
* Added hypotheses `[Module.Free R (Clf q)] [Module.Finite R (Clf q)]`: the paper's proof uses
  that `Clf(q)` is free, and in the paper this (with finite rank) follows from `W` free of
  finite rank (the basis `γ_S` of `def:strongly-anisotropic`), which Mathlib lacks. Finiteness
  replaces the paper's passage to the fraction field to show `v̄ v = v v̄`: here the left case
  uses `det(L_v) det(L_v̄) = r^N ≠ 0`. `[Module.Free R W]` is kept for fidelity but unused.
* The right case does not use freeness: `r • a = 0` with `r ≠ 0` forces `q̂(a) = 0`. -/
theorem no_zero_divisors [IsDomain R] [Module.Free R W] [Module.Free R (Clf q)]
    [Module.Finite R (Clf q)] (ρ : Clf q →ₗ[R] R) (hρ : ρ 1 = 1)
    (hq : IsStronglyAnisotropic q ρ) {v : Clf q} (hv : v ∈ cliffordMonoid q) (hv0 : v ≠ 0) :
    (∀ a : Clf q, a * v = 0 → a = 0) ∧ (∀ a : Clf q, v * a = 0 → a = 0) := by
  obtain ⟨⟨r, hr⟩, -⟩ := hv
  have hρr : ∀ s : R, ρ (algebraMap R (Clf q) s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul, mul_one]
  -- `q̂(v) = r`, so `r ≠ 0`
  have hr0 : r ≠ 0 := by
    intro h0
    apply hv0
    apply hq
    rw [bigForm_apply]
    change ρ (nrd q v) = 0
    rw [hr, hρr, h0]
  -- multiplication by `r` is injective on `Clf(q)`
  have tors : ∀ a : Clf q, r • a = 0 → a = 0 := by
    intro a ha
    apply hq
    rw [bigForm_apply]
    have : r * ρ (a * bar q a) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ha, zero_mul, map_zero]
    exact (mul_eq_zero.mp this).resolve_left hr0
  refine ⟨fun a ha => tors a ?_, fun a ha => ?_⟩
  · have : a * (v * bar q v) = 0 := by rw [← mul_assoc, ha, zero_mul]
    change a * nrd q v = 0 at this
    rwa [hr, ← Algebra.commutes, ← Algebra.smul_def] at this
  · -- `L_v ∘ L_v̄ = r • id`, so `det L_v ≠ 0`
    have hcomp : LinearMap.mulLeft R v ∘ₗ LinearMap.mulLeft R (bar q v) =
        r • LinearMap.id := by
      ext x
      change v * (bar q v * x) = r • x
      rw [← mul_assoc]
      change nrd q v * x = _
      rw [hr, ← Algebra.smul_def]
    have hdet : LinearMap.det (LinearMap.mulLeft R v) ≠ 0 := by
      intro h0
      have := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_smul, LinearMap.det_id,
        mul_one] at this
      exact pow_ne_zero _ hr0 this.symm
    let b := Module.Free.chooseBasis R (Clf q)
    have hinj := Matrix.mulVec_injective_of_det_ne_zero
      (M := LinearMap.toMatrix b b (LinearMap.mulLeft R v))
      (by rwa [LinearMap.det_toMatrix])
    have h1 : (LinearMap.toMatrix b b (LinearMap.mulLeft R v)).mulVec (b.repr a) =
        (LinearMap.toMatrix b b (LinearMap.mulLeft R v)).mulVec (b.repr 0) := by
      rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr]
      simp [ha]
    have h2 : b.repr a = b.repr 0 := by
      ext i
      exact congrFun (hinj h1) i
    exact b.repr.injective h2

end CliffAuto.Orders
