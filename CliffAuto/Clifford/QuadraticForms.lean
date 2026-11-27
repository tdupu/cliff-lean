import Mathlib

/-!
# Section 2 of `cliff-revised.tex`: quadratic forms over a commutative ring

* `def:quadratic-form` (L988-997) and the nLab reformulation (L999-1004):
  `IsPaperQuadraticForm`, `isPaperQuadraticForm_iff_exists`, `isPaperQuadraticForm_iff_nLab`;
* `def:bilinear-forms` (L1007-1013) and the remarks after it (L1015-1022):
  `ArisesFrom`, `arisesFrom_toQuadraticMap`, `two_smul_arisesFrom_polar`,
  `arisesFrom_of_invertible_two`, `isUnit_two_of_xy_arisesFrom`;
* `def:orth-complement` (L1845-1849), in the form corrected by referee finding S02-19,
  and `prop:complement-is-sub` (L1851-1867): `orthComplement`, `complement_is_sub`.

No Clifford algebra appears here, so no sign convention is involved. (For the record:
the paper's `Clf(W,q)` is Mathlib's `CliffordAlgebra (-q)`; see `CliffAuto.Clifford.Basic`.)

The typo of referee finding S02-21 (`q(tw) = t^2 w`, should be `t^2 q(w)`) is corrected.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`,
running in Claude Code under a workflow orchestration script) on 2026-11-08, working
for Taylor Dupuy. All Lean statements and proofs in this file are AI-generated, following
the AI referee review `ai/2026-11-08-referee-cliff-revised/sec-02-clifford.md`. The
proofs are checked by the Lean kernel; the fidelity of each statement to the manuscript
has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Clifford

open QuadraticMap

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

/-! ### `def:quadratic-form` -/

/-- `def:quadratic-form` (L988-997, cf. EKM Def. 7.1): `q : W → R` with
`q(tw) = t^2 q(w)` (typo S02-21 corrected) such that
`φ(u,v) = q(u+v) - q(u) - q(v)` satisfies `φ(u, tv + w) = t φ(u,v) + φ(u,w)`.
Here `φ` is Mathlib's `QuadraticMap.polar q`. -/
structure IsPaperQuadraticForm (q : W → R) : Prop where
  smul : ∀ (t : R) (w : W), q (t • w) = t ^ 2 * q w
  polar_linear : ∀ (u v w : W) (t : R), polar q u (t • v + w) = t * polar q u v + polar q u w

/-- `def:quadratic-form` agrees with Mathlib's `QuadraticForm R W`: a function is a quadratic
form in the paper's sense iff it is (the underlying function of) a Mathlib quadratic form. -/
theorem isPaperQuadraticForm_iff_exists (q : W → R) :
    IsPaperQuadraticForm q ↔ ∃ Q : QuadraticForm R W, ⇑Q = q := by
  constructor
  · intro h
    have hadd : ∀ u v w : W, polar q u (v + w) = polar q u v + polar q u w := by
      intro u v w; simpa using h.polar_linear u v w 1
    have hsm : ∀ (t : R) (u v : W), polar q u (t • v) = t * polar q u v := by
      intro t u v
      have := h.polar_linear u v 0 t
      have h0 : polar q u 0 = 0 := by
        have := h.smul 0 0
        simp only [zero_smul, zero_pow two_ne_zero, zero_mul] at this
        simp [polar, this]
      simpa [h0] using this
    let B : LinearMap.BilinMap R W R :=
      LinearMap.mk₂ R (polar q)
        (fun m₁ m₂ n => by rw [polar_comm, hadd, polar_comm q n, polar_comm q n])
        (fun c m n => by rw [polar_comm, hsm, polar_comm, smul_eq_mul])
        (fun m n₁ n₂ => hadd m n₁ n₂)
        (fun c m n => by rw [hsm, smul_eq_mul])
    refine ⟨⟨q, fun a x => by rw [h.smul, smul_eq_mul, _root_.sq], ⟨B, fun x y => ?_⟩⟩, rfl⟩
    simp only [B, LinearMap.mk₂_apply, polar]
    abel
  · rintro ⟨Q, rfl⟩
    refine ⟨fun t w => by rw [QuadraticMap.map_smul, smul_eq_mul, _root_.sq], fun u v w t => ?_⟩
    rw [polar_add_right, polar_smul_right, smul_eq_mul]

/-- The reformulation of `def:quadratic-form` from nLab (L999-1004): `q` is a quadratic form
iff `q(tw) = t^2 q(w)`,
`q(tv+w) + t q(v) + t q(w) = t q(v+w) + t^2 q(v) + q(w)` and
`q(u+v+w) + q(u) + q(v) + q(w) = q(u+v) + q(u+w) + q(v+w)`. -/
theorem isPaperQuadraticForm_iff_nLab (q : W → R) :
    IsPaperQuadraticForm q ↔
      (∀ (t : R) (w : W), q (t • w) = t ^ 2 * q w) ∧
      (∀ (t : R) (v w : W), q (t • v + w) + t * q v + t * q w = t * q (v + w) + t ^ 2 * q v + q w) ∧
      (∀ u v w : W, q (u + v + w) + q u + q v + q w = q (u + v) + q (u + w) + q (v + w)) := by
  constructor
  · intro h
    obtain ⟨Q, rfl⟩ := (isPaperQuadraticForm_iff_exists q).mp h
    refine ⟨h.smul, fun t v w => ?_, fun u v w => ?_⟩
    · have h1 := polar_smul_left Q t v w
      simp only [polar, smul_eq_mul, QuadraticMap.map_smul] at h1
      linear_combination h1
    · have h1 := polar_add_right Q u v w
      simp only [polar] at h1
      rw [← add_assoc] at h1
      linear_combination h1
  · rintro ⟨hs, hi, hii⟩
    have hadd : ∀ u v w : W, polar q u (v + w) = polar q u v + polar q u w := by
      intro u v w
      simp only [polar, ← add_assoc]
      linear_combination hii u v w
    have hsl : ∀ (t : R) (v w : W), polar q (t • v) w = t * polar q v w := by
      intro t v w
      simp only [polar, hs]
      linear_combination hi t v w
    refine ⟨hs, fun u v w t => ?_⟩
    rw [hadd, polar_comm q u (t • v), hsl, polar_comm q v u]

/-! ### `def:bilinear-forms` and the remarks after it -/

/-- `def:bilinear-forms` (L1007-1013, cf. EKM Def. 1.1): `q` *arises from* the symmetric
bilinear form `B` if `B` is symmetric and `q(w) = B(w,w)`. -/
def ArisesFrom (q : W → R) (B : LinearMap.BilinForm R W) : Prop :=
  B.IsSymm ∧ ∀ w, q w = B w w

/-- `def:bilinear-forms`: a symmetric bilinear form `B` gives the quadratic form
`q(w) = B(w,w)`, which arises from `B`. -/
theorem arisesFrom_toQuadraticMap (B : LinearMap.BilinForm R W) (hB : B.IsSymm) :
    ArisesFrom (B.toQuadraticMap : W → R) B :=
  ⟨hB, fun _ => rfl⟩

/-- Remark after `def:bilinear-forms` (L1015-1016): for a quadratic form `q`, the form `2q`
arises from the symmetric bilinear form `q(u+v) - q(u) - q(v)` (the polar form). -/
theorem two_smul_arisesFrom_polar (Q : QuadraticForm R W) :
    ArisesFrom (fun w => 2 * Q w) (QuadraticMap.polarBilin Q) := by
  refine ⟨⟨fun x y => ?_⟩, fun w => ?_⟩
  · simp only [polarBilin_apply_apply]; exact polar_comm _ x y
  · simp [polar_self, two_smul, two_mul]

/-- Remark after `def:bilinear-forms` (L1017-1019): if `2` is invertible in `R`, every
quadratic form arises from a symmetric bilinear form. -/
theorem arisesFrom_of_invertible_two [Invertible (2 : R)] (Q : QuadraticForm R W) :
    ∃ B : LinearMap.BilinForm R W, ArisesFrom (Q : W → R) B :=
  ⟨QuadraticMap.associatedHom R Q, ⟨fun x y => QuadraticMap.associated_isSymm R Q x y⟩,
    fun w => (QuadraticMap.associated_eq_self_apply R Q w).symm⟩

/-- Remark after `def:bilinear-forms` (L1019-1022): if the form `q(x,y) = xy` on `R^2`
arises from a symmetric bilinear form, then `2` is a unit of `R`. Equivalently: when `2`
is not invertible in `R`, `xy` does not arise from a symmetric bilinear form. -/
theorem isUnit_two_of_xy_arisesFrom (B : LinearMap.BilinForm R (R × R))
    (hB : ArisesFrom (fun p : R × R => p.1 * p.2) B) : IsUnit (2 : R) := by
  obtain ⟨hsymm, hq⟩ := hB
  have h1 := hq (1, 0)
  have h2 := hq (0, 1)
  have h3 := hq (1, 1)
  have hs : B (0, 1) (1, 0) = B (1, 0) (0, 1) := hsymm.eq (1, 0) (0, 1) ▸ rfl
  have e : ((1 : R), (1 : R)) = (1, 0) + (0, 1) := by simp
  rw [e] at h3
  simp only [map_add, LinearMap.add_apply] at h3
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, mul_zero, mul_one] at h1 h2 h3
  refine IsUnit.of_mul_eq_one (B (1, 0) (0, 1)) ?_
  linear_combination -h3 + h1 + h2 - hs

/-! ### Orthogonal complements: `def:orth-complement`, `prop:complement-is-sub` -/

/-- `def:orth-complement` (L1845-1849) **as corrected by referee finding S02-19**:
`U^⊥ = {w ∈ W : q(u + w) = q(u) + q(w) for all u ∈ U}`. (The manuscript's literal
`q(u+w) = q(u)` forces `q(w) = 0` and makes `prop:complement-is-sub` false.) -/
def orthComplementSet (Q : QuadraticForm R W) (U : Submodule R W) : Set W :=
  {w | ∀ u ∈ U, Q (u + w) = Q u + Q w}

/-- `prop:complement-is-sub` (L1851-1867): the orthogonal complement (S02-19 corrected
definition) contains `0` and is closed under addition and scalar multiplication. -/
theorem complement_is_sub (Q : QuadraticForm R W) (U : Submodule R W) :
    (0 : W) ∈ orthComplementSet Q U ∧
    (∀ v v', v ∈ orthComplementSet Q U → v' ∈ orthComplementSet Q U →
      v + v' ∈ orthComplementSet Q U) ∧
    (∀ (t : R) v, v ∈ orthComplementSet Q U → t • v ∈ orthComplementSet Q U) := by
  have key : ∀ w, w ∈ orthComplementSet Q U ↔ ∀ u ∈ U, polar Q u w = 0 := by
    intro w
    refine forall₂_congr fun u _ => ?_
    simp only [polar, sub_sub, sub_eq_zero]
  refine ⟨?_, fun v v' hv hv' => ?_, fun t v hv => ?_⟩
  · exact (key 0).mpr fun u _ => by simp
  · rw [key] at hv hv' ⊢
    intro u hu
    rw [polar_add_right, hv u hu, hv' u hu, add_zero]
  · rw [key] at hv ⊢
    intro u hu
    rw [polar_smul_right, hv u hu, smul_zero]

/-- The orthogonal complement as a submodule (`prop:complement-is-sub`), with the S02-19
corrected definition. -/
def orthComplement (Q : QuadraticForm R W) (U : Submodule R W) : Submodule R W where
  carrier := orthComplementSet Q U
  zero_mem' := (complement_is_sub Q U).1
  add_mem' := (complement_is_sub Q U).2.1 _ _
  smul_mem' := (complement_is_sub Q U).2.2

end CliffAuto.Clifford
