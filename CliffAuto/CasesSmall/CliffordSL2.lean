import Mathlib

/-!
# Clifford-algebraic `SL₂` conditions for quaternion models

Shared definitions for the formalization of Sections 10–12 of
`cliff-revised.tex` ("The Basic Theory of Clifford-Bianchi Groups"),
lines 5899–6478: the cases `ℚ`, `ℚ(i)`, `ℚ(√-19)`, `(-1,-1/ℚ)` and
`(-1,-3/ℚ)`.

## AI statement

This file was written by an AI agent (Claude, Anthropic), working for
Taylor Dupuy, as part of an automated formalization workflow. The Lean
statements were chosen by the agent from the referee review
`ai/2026-11-08-referee-cliff-revised/sec-10-12-cases-small.md`; they have
not been reviewed by a human. The Lean kernel checks the proofs; whether
the statements faithfully render the manuscript is the agent's reading
and must be checked by a human.

## Conventions

Mathlib's Clifford algebras satisfy `ι(m)^2 = +Q(m)`. The manuscript uses
`v^2 = -q(v)`, so the manuscript's `Clf(W,q)` is Mathlib's
`CliffordAlgebra (-q)`.

For the quaternion cases the manuscript's `C_3 = Clf(W, q)` with
`W = ℚ²`, `q(x,y) = a x² + b y²` (so `i₁² = -a`, `i₂² = -b`) is Mathlib's
`CliffordAlgebra (CliffordAlgebraQuaternion.Q (-a) (-b))`, which is
`CliffordAlgebra (-q)`, and Mathlib identifies it with the quaternion
algebra `ℍ[R,-a,0,-b]` (`CliffordAlgebraQuaternion.equiv`). We do all
computations in that concrete quaternion model, with `i₁ = i`, `i₂ = j`
and `i₁ i₂ = k`.

* `V_3 = R + R i₁ + R i₂` is `{x | x.imK = 0}` (`IsVec`).
* The manuscript's transpose involution `*` (reversion) fixes `1, i, j` and
  sends `k = ij ↦ ji = -k`. That is `rev`. We prove
  `toQuaternion_reverse`: under Mathlib's isomorphism,
  `CliffordAlgebra.reverse` is `rev`.
* The pseudo-determinant is `Δ = a d^* - b c^*`, and the manuscript's
  conditions (eqn:clifford-algebraic, l. 397–401) include
  `Δ = 1`, `a^* c ∈ V`, `b^* d ∈ V`. `IsCliffordSL2` records these three.
  It does not record the condition `a, b, c, d ∈ C_n^×` (Clifford group,
  or zero); this is a divergence recorded in the report.
* Equality in `PSL₂` is encoded as `A = B ∨ A = -B` (`PSLEq`).
-/

namespace CasesSmall

open Matrix
open scoped Quaternion

variable {R : Type*} [CommRing R] {c₁ c₃ : R}

/-- The manuscript's transpose involution `x ↦ x^*` (reversion) on the
quaternion model `ℍ[R,c₁,0,c₃]` of the Clifford algebra `C_3`. It fixes
`1, i₁ = i, i₂ = j` and sends `i₁ i₂ = k ↦ -k`.
(Manuscript `*`, `cliff-revised.tex` §`sec:involutions`; used in l. 397–401.) -/
def rev (x : ℍ[R,c₁,0,c₃]) : ℍ[R,c₁,0,c₃] := ⟨x.re, x.imI, x.imJ, -x.imK⟩

@[simp] theorem rev_mk (a b c d : R) :
    rev (⟨a, b, c, d⟩ : ℍ[R,c₁,0,c₃]) = ⟨a, b, c, -d⟩ := rfl

theorem rev_mul (x y : ℍ[R,c₁,0,c₃]) : rev (x * y) = rev y * rev x := by
  ext <;> simp [rev] <;> ring

theorem rev_add (x y : ℍ[R,c₁,0,c₃]) : rev (x + y) = rev x + rev y := by
  ext <;> simp [rev]; ring

theorem rev_rev (x : ℍ[R,c₁,0,c₃]) : rev (rev x) = x := by
  ext <;> simp only [rev, neg_neg]

open CliffordAlgebraQuaternion in
/-- The concrete `rev` is Mathlib's `CliffordAlgebra.reverse` transported
along `toQuaternion : CliffordAlgebra (Q c₁ c₃) → ℍ[R,c₁,0,c₃]`.
(Recall `CliffordAlgebra (Q c₁ c₃)` is the manuscript's `Clf(W, q)` with
`q = -Q c₁ c₃`.) -/
theorem toQuaternion_reverse (x : CliffordAlgebra (Q c₁ c₃)) :
    toQuaternion (CliffordAlgebra.reverse x) = rev (toQuaternion x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes]
      ext <;> simp [rev, QuaternionAlgebra.algebraMap_eq]
  | ι x => rw [CliffordAlgebra.reverse_ι]; simp [rev]
  | mul x₁ x₂ hx₁ hx₂ =>
      rw [CliffordAlgebra.reverse.map_mul, map_mul, map_mul, hx₁, hx₂, rev_mul]
  | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, map_add, hx₁, hx₂, rev_add]

/-- The model satisfies the Clifford relation of `Clf(W, q)`: a vector
`v = x i₁ + y i₂` squares to `c₁ x² + c₃ y² = Q c₁ c₃ (x, y)`, i.e. to `-q(v)` for
the manuscript's `q = -Q c₁ c₃` (Mathlib's convention `ι(v)^2 = Q(v)`), and
`i₁ i₂ = -i₂ i₁`. -/
theorem clifford_relations (x y : R) :
    (⟨0, x, y, 0⟩ : ℍ[R,c₁,0,c₃]) * ⟨0, x, y, 0⟩ = ⟨c₁ * x ^ 2 + c₃ * y ^ 2, 0, 0, 0⟩ ∧
      (⟨0, 1, 0, 0⟩ : ℍ[R,c₁,0,c₃]) * ⟨0, 0, 1, 0⟩ = -((⟨0, 0, 1, 0⟩ : ℍ[R,c₁,0,c₃]) * ⟨0, 1, 0, 0⟩) := by
  simp only [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.neg_mk]
  constructor <;> ext <;> ring

/-- Membership in the space of Clifford vectors `V_3 = R + R i₁ + R i₂`. -/
def IsVec (x : ℍ[R,c₁,0,c₃]) : Prop := x.imK = 0

/-- The pseudo-determinant `Δ = a d^* - b c^*` (manuscript l. 399–401). -/
def delta (A : Matrix (Fin 2) (Fin 2) ℍ[R,c₁,0,c₃]) : ℍ[R,c₁,0,c₃] :=
  A 0 0 * rev (A 1 1) - A 0 1 * rev (A 1 0)

/-- The Clifford-algebraic conditions `Δ = 1`, `a^* c ∈ V`, `b^* d ∈ V` of
eqn:clifford-algebraic (`cliff-revised.tex` l. 397–401). The condition
`a, b, c, d ∈ C_n^×` is not included. -/
structure IsCliffordSL2 (A : Matrix (Fin 2) (Fin 2) ℍ[R,c₁,0,c₃]) : Prop where
  delta_eq : delta A = 1
  ac_vec : IsVec (rev (A 0 0) * A 1 0)
  bd_vec : IsVec (rev (A 0 1) * A 1 1)

/-- Equality in `PSL₂`: `A = B` up to sign. -/
def PSLEq {α : Type*} [Ring α] (A B : Matrix (Fin 2) (Fin 2) α) : Prop :=
  A = B ∨ A = -B

/-! ### Computation lemmas for `2 × 2` matrices -/

section Fin2

variable {α : Type*}

theorem fin_two_eq_iff (a b c d a' b' c' d' : α) :
    !![a, b; c, d] = !![a', b'; c', d'] ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    refine ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
      congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem neg_fin_two [Neg α] (a b c d : α) :
    -!![a, b; c, d] = !![-a, -b; -c, -d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem fin_two_eq_one_iff [Zero α] [One α] (a b c d : α) :
    !![a, b; c, d] = 1 ↔ a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  rw [Matrix.one_fin_two, fin_two_eq_iff]

theorem fin_two_eq_neg_one_iff [Ring α] (a b c d : α) :
    !![a, b; c, d] = -1 ↔ a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1 := by
  rw [Matrix.one_fin_two, neg_fin_two, fin_two_eq_iff, neg_zero]

end Fin2

theorem quat_mk_eq_one_iff (a b c d : R) :
    (⟨a, b, c, d⟩ : ℍ[R,c₁,0,c₃]) = 1 ↔ a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [QuaternionAlgebra.ext_iff]; simp

theorem quat_mk_eq_neg_one_iff (a b c d : R) :
    (⟨a, b, c, d⟩ : ℍ[R,c₁,0,c₃]) = -1 ↔ a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [QuaternionAlgebra.ext_iff]; simp

theorem quat_mk_eq_zero_iff (a b c d : R) :
    (⟨a, b, c, d⟩ : ℍ[R,c₁,0,c₃]) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [QuaternionAlgebra.ext_iff]; simp

theorem quat_one_eq_mk : (1 : ℍ[R,c₁,0,c₃]) = ⟨1, 0, 0, 0⟩ := rfl

theorem quat_zero_eq_mk : (0 : ℍ[R,c₁,0,c₃]) = ⟨0, 0, 0, 0⟩ := rfl

end CasesSmall

/-- Expand products of explicit `2 × 2` matrices of explicit quaternions
(`!![⟨…⟩, …]`) bottom-up, normalising the rational arithmetic at every step,
and close the resulting finite identity. The argument list unfolds the
caller's named matrices and quaternions. -/
macro "quat_mat" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ts,*, pow_succ, pow_zero, Matrix.one_fin_two, CasesSmall.PSLEq,
    CasesSmall.quat_one_eq_mk, CasesSmall.quat_zero_eq_mk, CasesSmall.delta,
    CasesSmall.IsVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
  norm_num only [Matrix.mul_fin_two, CasesSmall.neg_fin_two, sub_eq_add_neg,
    QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_add_mk, QuaternionAlgebra.neg_mk,
    QuaternionAlgebra.mk_sub_mk, CasesSmall.rev_mk, CasesSmall.fin_two_eq_iff,
    QuaternionAlgebra.mk.injEq, and_true, true_and, and_false, false_and, or_true, true_or,
    or_false, false_or, and_self, not_false_eq_true, not_true_eq_false, ne_eq]))
