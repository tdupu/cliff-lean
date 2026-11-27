import Mathlib
import CliffAuto.Clifford.Basic

/-!
# The Decomposition Lemma (`lem:decomposition`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
definition of `Disc` (L2051-2058) and `lem:decomposition` (L2098-2106).

Sign convention: the paper's `Clf(W,q)` (with `v^2 = -q(v)`) is Mathlib's
`CliffordAlgebra (-q)`, written `Clf q` (see `CliffAuto.Clifford.Basic`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`,
running in Claude Code) on 2026-11-09, working for Taylor Dupuy. All Lean statements and
proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity of the
statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Clifford.Decomposition

open CliffordAlgebra QuadraticMap Module TensorProduct

variable {R : Type*} [CommRing R]

/-! ### The discriminant (definition before `lem:decomposition`, L2051-2058) -/

section Disc

variable {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `φ(e_i, e_j)` of the polar form of `Q` in the basis `b`. -/
noncomputable def polarMatrix (Q : QuadraticForm R M) (b : Basis ι R M) : Matrix ι ι R :=
  LinearMap.BilinForm.toMatrix b Q.polarBilin

theorem polarMatrix_apply (Q : QuadraticForm R M) (b : Basis ι R M) (i j : ι) :
    polarMatrix Q b i j = polar Q (b i) (b j) := by
  simp [polarMatrix, LinearMap.BilinForm.toMatrix_apply]

/-- The representative `(-1)^{n(n-1)/2} det φ(e_i,e_j)` of the discriminant `Disc q`
(definition at L2051-2058, even-rank case). Only the even-rank case is formalized; the
odd-rank representative `(-1)^{n(n-1)/2} (1/2) det φ(e_i,e_j)` is not needed for
`lem:decomposition`, where `U` has rank `2`. -/
noncomputable def discRep (Q : QuadraticForm R M) (b : Basis ι R M) : R :=
  (-1) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) * (polarMatrix Q b).det

/-- Change of basis multiplies the representative by `det(P)^2` (L2061). -/
theorem discRep_basis_change (Q : QuadraticForm R M) (b c : Basis ι R M) :
    discRep Q c = (b.toMatrix c).det ^ 2 * discRep Q b := by
  rw [discRep, discRep, polarMatrix, polarMatrix,
    ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

theorem isUnit_det_toMatrix (b c : Basis ι R M) : IsUnit (b.toMatrix c).det :=
  IsUnit.of_mul_eq_one (c.toMatrix b).det (by
    rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one])

/-- So `Disc q ∈ R / (R^×)^2` is well defined, and in particular whether it is invertible
does not depend on the basis. -/
theorem isUnit_discRep_iff (Q : QuadraticForm R M) (b c : Basis ι R M) :
    IsUnit (discRep Q c) ↔ IsUnit (discRep Q b) := by
  rw [discRep_basis_change Q b c, IsUnit.mul_iff]
  simp [(isUnit_det_toMatrix b c).pow 2]

/-- The example after the definition (L2062): for a basis `e₁, e₂`,
`Disc = φ(e₁,e₂)^2 - 4 q(e₁) q(e₂)`. -/
theorem discRep_fin_two (Q : QuadraticForm R M) (b : Basis (Fin 2) R M) :
    discRep Q b = polar Q (b 0) (b 1) ^ 2 - 4 * Q (b 0) * Q (b 1) := by
  simp only [discRep, Fintype.card_fin, Matrix.det_fin_two, polarMatrix_apply,
    QuadraticMap.polar_self, QuadraticMap.polar_comm Q (b 1) (b 0)]
  norm_num
  ring

end Disc

/-! ### The element `d = e₁e₂ - e₂e₁` in an algebra receiving `U` -/

section Gen

variable {M : Type*} [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)
  {A : Type*} [Ring A] [Algebra R A] (j : M →ₗ[R] A) (b : Basis (Fin 2) R M)

/-- `d = e₁e₂ - e₂e₁` (proof of `lem:decomposition`). -/
noncomputable def dElt : A := j (b 0) * j (b 1) - j (b 1) * j (b 0)

theorem map_dElt {B : Type*} [Ring B] [Algebra R B] (F : A →ₐ[R] B) :
    F (dElt j b) = dElt (F.toLinearMap ∘ₗ j) b := by
  simp [dElt]

variable {Q j}

theorem dElt_mul_basis (hj : ∀ m, j m * j m = algebraMap R A ((-Q) m)) (i : Fin 2) :
    dElt j b * j (b i) = -(j (b i) * dElt j b) := by
  rw [eq_neg_iff_add_eq_zero]
  fin_cases i
  · have h0 := hj (b 0)
    have : dElt j b * j (b 0) + j (b 0) * dElt j b =
        (j (b 0) * j (b 0)) * j (b 1) - j (b 1) * (j (b 0) * j (b 0)) := by
      simp only [dElt]; noncomm_ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [this, h0, Algebra.commutes, sub_self]
  · have h1 := hj (b 1)
    have : dElt j b * j (b 1) + j (b 1) * dElt j b =
        j (b 0) * (j (b 1) * j (b 1)) - (j (b 1) * j (b 1)) * j (b 0) := by
      simp only [dElt]; noncomm_ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [this, h1, Algebra.commutes, sub_self]

/-- `d` anticommutes with every vector of `U`. -/
theorem dElt_anticomm (hj : ∀ m, j m * j m = algebraMap R A ((-Q) m)) (m : M) :
    dElt j b * j m = -(j m * dElt j b) := by
  rw [← b.sum_repr m, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, dElt_mul_basis b hj, smul_neg]

/-- `d^2 = δ` (proof of `lem:decomposition`). -/
theorem dElt_sq (hj : ∀ m, j m * j m = algebraMap R A ((-Q) m)) :
    dElt j b * dElt j b = algebraMap R A (discRep Q b) := by
  set E0 := j (b 0)
  set E1 := j (b 1)
  set P := polar (⇑(-Q)) (b 0) (b 1)
  have h00 : E0 * E0 = (-Q (b 0)) • (1 : A) := by
    rw [hj, Algebra.algebraMap_eq_smul_one]; rfl
  have h11 : E1 * E1 = (-Q (b 1)) • (1 : A) := by
    rw [hj, Algebra.algebraMap_eq_smul_one]; rfl
  have h01 : E1 * E0 = P • (1 : A) - E0 * E1 := by
    rw [eq_sub_iff_add_eq, add_comm, ← Algebra.algebraMap_eq_smul_one]
    exact mul_add_swap_eq_polar_of_forall_mul_self_eq j hj _ _
  have hP : P = -polar Q (b 0) (b 1) := by
    simp only [P]; rw [FunLike.coe_neg, QuadraticMap.polar_neg]
  have hss : E0 * E1 * (E0 * E1) = P • (E0 * E1) - (Q (b 0) * Q (b 1)) • (1 : A) := by
    calc E0 * E1 * (E0 * E1) = E0 * (E1 * E0) * E1 := by noncomm_ring
      _ = P • (E0 * E1) - (E0 * E0) * (E1 * E1) := by
        rw [h01]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          mul_assoc]
      _ = _ := by rw [h00, h11, smul_mul_smul_comm, one_mul, neg_mul_neg]
  have htt : E1 * E0 * (E1 * E0) = P • (E1 * E0) - (Q (b 0) * Q (b 1)) • (1 : A) := by
    calc E1 * E0 * (E1 * E0) = E1 * (E0 * E1) * E0 := by noncomm_ring
      _ = E1 * (P • (1 : A) - E1 * E0) * E0 := by rw [h01]; abel_nf
      _ = P • (E1 * E0) - (E1 * E1) * (E0 * E0) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = _ := by rw [h00, h11, smul_mul_smul_comm, one_mul, neg_mul_neg, mul_comm]
  have hst : E0 * E1 * (E1 * E0) = (Q (b 0) * Q (b 1)) • (1 : A) := by
    calc E0 * E1 * (E1 * E0) = E0 * (E1 * E1) * E0 := by noncomm_ring
      _ = _ := by
        rw [h11, mul_smul_comm, mul_one, smul_mul_assoc, h00, smul_smul, neg_mul_neg,
          mul_comm]
  have hts : E1 * E0 * (E0 * E1) = (Q (b 0) * Q (b 1)) • (1 : A) := by
    calc E1 * E0 * (E0 * E1) = E1 * (E0 * E0) * E1 := by noncomm_ring
      _ = _ := by
        rw [h00, mul_smul_comm, mul_one, smul_mul_assoc, h11, smul_smul, neg_mul_neg]
  have hexp : dElt j b * dElt j b = E0 * E1 * (E0 * E1) - E0 * E1 * (E1 * E0)
      - E1 * E0 * (E0 * E1) + E1 * E0 * (E1 * E0) := by
    simp only [dElt]; noncomm_ring
  rw [hexp, hss, htt, hst, hts, h01, discRep_fin_two, Algebra.algebraMap_eq_smul_one]
  have : polar Q (b 0) (b 1) ^ 2 = P * P := by rw [hP]; ring
  rw [this]
  module

end Gen

/-! ### Two anticommuting elements commute with a commutator -/

theorem commutator_comm {A : Type*} [Ring A] {a c x : A} (ha : a * x = -(x * a))
    (hc : c * x = -(x * c)) : (a * c - c * a) * x = x * (a * c - c * a) := by
  calc (a * c - c * a) * x = a * (c * x) - c * (a * x) := by noncomm_ring
    _ = a * (-(x * c)) - c * (-(x * a)) := by rw [hc, ha]
    _ = -((a * x) * c) + (c * x) * a := by noncomm_ring
    _ = -((-(x * a)) * c) + (-(x * c)) * a := by rw [ha, hc]
    _ = x * (a * c - c * a) := by noncomm_ring

/-! ### The Decomposition Lemma -/

section Main

variable {W : Type*} [AddCommGroup W] [Module R W] (q : QuadraticForm R W)
  (U V : Submodule R W)

/-- `q|_U`. -/
abbrev qU : QuadraticForm R U := q.comp U.subtype

/-- `U → Clf(q)`, `u ↦ u`. -/
noncomputable abbrev jU : U →ₗ[R] Clf q := clfι q ∘ₗ U.subtype

theorem jU_sq (u : U) : jU q U u * jU q U u = algebraMap R (Clf q) ((-(qU q U)) u) := by
  simp only [jU, LinearMap.comp_apply, clfι, ι_sq_scalar]; rfl

variable {q U V}

theorem clfι_anticomm (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (u : U) (v : V) :
    clfι q v * clfι q u = -(clfι q u * clfι q v) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, clfι, ι_mul_ι_add_swap]
  have : polar (⇑(-q)) (u : W) (v : W) = 0 := by
    simp only [QuadraticMap.polar, neg_apply, horth u u.2 v v.2]
    ring
  rw [this, map_zero]

theorem clfι_anticomm' (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (u : U) (v : V) :
    clfι q u * clfι q v = -(clfι q v * clfι q u) := by
  rw [clfι_anticomm horth, neg_neg]

variable (b : Basis (Fin 2) R U)

/-- `d = e₁e₂ - e₂e₁ ∈ Clf(q)`. -/
noncomputable abbrev dW : Clf q := dElt (jU q U) b

theorem dW_comm (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (v : V) :
    dW b * clfι q v = clfι q v * dW b :=
  commutator_comm (clfι_anticomm' horth (b 0) v) (clfι_anticomm' horth (b 1) v)

/-- `δ q|_V`. -/
abbrev qVδ (q : QuadraticForm R W) (V : Submodule R W) (δ : R) :
    QuadraticForm R V :=
  δ • q.comp V.subtype

theorem gV_sq (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (v : V) :
    (dW b * clfι q v) * (dW b * clfι q v) =
      algebraMap R (Clf q) ((-(qVδ q V (discRep (qU q U) b))) v) := by
  have h1 : (dW b * clfι q v) * (dW b * clfι q v) =
      (dW b * dW b) * (clfι q v * clfι q v) := by
    rw [mul_assoc, ← mul_assoc (clfι q v), ← dW_comm b horth v]; noncomm_ring
  rw [h1, dElt_sq b (jU_sq q U), clfι_sq, mul_neg, ← map_mul]
  simp [qVδ]

variable (q U) in
/-- `f : Clf(q|_U) → Clf(q)`, `e_i ↦ e_i`. -/
noncomputable def fU : Clf (qU q U) →ₐ[R] Clf q := lift _ ⟨jU q U, jU_sq q U⟩

/-- `g : Clf(δ q|_V) → Clf(q)`, `f_v ↦ d g_v`. -/
noncomputable def gV (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) :
    Clf (qVδ q V (discRep (qU q U) b)) →ₐ[R] Clf q :=
  lift _ ⟨LinearMap.mulLeft R (dW b) ∘ₗ clfι q ∘ₗ V.subtype, gV_sq b horth⟩

theorem fU_ι (u : U) : fU q U (clfι (qU q U) u) = clfι q u := by
  simp [fU, clfι]

theorem gV_ι (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (v : V) :
    gV b horth (clfι _ v) = dW b * clfι q v := by
  rw [gV]; exact lift_ι_apply _ _ _

theorem fU_dU : fU q U (dElt (clfι (qU q U)) b) = dW b := by
  rw [map_dElt]; congr 1; ext u; simp [fU_ι]

theorem fU_gV_comm (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (x y) :
    Commute (fU q U x) (gV b horth y) := by
  have h1 : ∀ (u : U) y, Commute (clfι q u) (gV b horth y) := by
    intro u y
    induction y using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | ι v =>
      rw [gV_ι]
      change clfι q u * (dW b * clfι q v) = dW b * clfι q v * clfι q u
      have hd := dElt_anticomm b (jU_sq q U) u
      simp only [jU, LinearMap.comp_apply, Submodule.subtype_apply] at hd
      calc clfι q u * (dW b * clfι q v) = -(dW b * clfι q u) * clfι q v := by
              rw [hd, neg_neg, mul_assoc]
        _ = dW b * (-(clfι q u * clfι q v)) := by noncomm_ring
        _ = _ := by rw [← clfι_anticomm horth u v, mul_assoc]
    | mul a c ha hc => rw [map_mul]; exact ha.mul_right hc
    | add a c ha hc => rw [map_add]; exact ha.add_right hc
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | ι u => rw [fU_ι]; exact h1 u y
  | mul a c ha hc => rw [map_mul]; exact ha.mul_left hc
  | add a c ha hc => rw [map_add]; exact ha.add_left hc

/-- The map `φ : Clf(q|_U) ⊗ Clf(δ q|_V) → Clf(q)` of the proof. -/
noncomputable def phi (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) :
    Clf (qU q U) ⊗[R] Clf (qVδ q V (discRep (qU q U) b)) →ₐ[R] Clf q :=
  Algebra.TensorProduct.lift (fU q U) (gV b horth) (fU_gV_comm b horth)

variable (hUV : IsCompl U V) (hδ : IsUnit (discRep (qU q U) b))

/-- `δ⁻¹ d ∈ Clf(q|_U)`. -/
noncomputable abbrev eU : Clf (qU q U) :=
  (↑hδ.unit⁻¹ : R) • dElt (clfι (qU q U)) b

open TensorProduct in
/-- The linear map `W → Clf(q|_U) ⊗ Clf(δ q|_V)`, `u + v ↦ e_u ⊗ 1 + δ⁻¹ d ⊗ f_v`. -/
noncomputable def psiLin :
    W →ₗ[R] Clf (qU q U) ⊗[R] Clf (qVδ q V (discRep (qU q U) b)) :=
  (Algebra.TensorProduct.includeLeft : Clf (qU q U) →ₐ[R] _).toLinearMap ∘ₗ
      clfι (qU q U) ∘ₗ U.projectionOnto V hUV +
    TensorProduct.mk R _ _ (eU b hδ) ∘ₗ clfι _ ∘ₗ V.projectionOnto U hUV.symm

theorem psiLin_apply (w : W) : psiLin b hUV hδ w =
    clfι (qU q U) (U.projectionOnto V hUV w) ⊗ₜ 1 +
      eU b hδ ⊗ₜ clfι _ (V.projectionOnto U hUV.symm w) := by
  simp only [psiLin, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply, TensorProduct.mk_apply]

theorem psiLin_sq (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (w : W) :
    psiLin b hUV hδ w * psiLin b hUV hδ w =
      algebraMap R (Clf (qU q U) ⊗[R] Clf (qVδ q V (discRep (qU q U) b))) ((-q) w) := by
  have hinv : (↑hδ.unit⁻¹ : R) * discRep (qU q U) b = 1 := hδ.val_inv_mul
  set u := U.projectionOnto V hUV w
  set v := V.projectionOnto U hUV.symm w
  have hw : q w = q u + q v := by
    rw [← horth u u.2 v v.2]; congr 1
    exact (U.projection_add_projection_eq_self hUV w).symm
  rw [psiLin_apply]
  set X := clfι (qU q U) u
  set Y := clfι (qVδ q V (discRep (qU q U) b)) v
  have hX : X * X = (-q u) • (1 : Clf (qU q U)) := by
    rw [clfι_sq, Algebra.algebraMap_eq_smul_one, ← neg_smul]; rfl
  have hY : Y * Y =
      (-(discRep (qU q U) b * q v)) • (1 : Clf (qVδ q V (discRep (qU q U) b))) := by
    rw [clfι_sq, Algebra.algebraMap_eq_smul_one, ← neg_smul]; rfl
  have hD := dElt_sq b (Q := qU q U) (j := clfι (qU q U)) (by intro m; rw [clfι, ι_sq_scalar])
  have hanti := dElt_anticomm b (Q := qU q U) (j := clfι (qU q U))
    (by intro m; rw [clfι, ι_sq_scalar]) u
  have hXe : X * eU b hδ + eU b hδ * X = 0 := by
    simp only [eU, mul_smul_comm, smul_mul_assoc, X, hanti, smul_neg, add_neg_cancel]
  have hee : eU b hδ * eU b hδ = (↑hδ.unit⁻¹ : R) • (1 : Clf (qU q U)) := by
    simp only [eU, mul_smul_comm, smul_mul_assoc, smul_smul, hD, Algebra.algebraMap_eq_smul_one]
    rw [hinv, mul_one]
  have hexp : (X ⊗ₜ[R] (1 : Clf (qVδ q V (discRep (qU q U) b))) + eU b hδ ⊗ₜ Y) *
      (X ⊗ₜ 1 + eU b hδ ⊗ₜ Y) =
      (X * X) ⊗ₜ 1 + (X * eU b hδ + eU b hδ * X) ⊗ₜ Y +
        (eU b hδ * eU b hδ) ⊗ₜ (Y * Y) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.add_tmul]
    abel
  rw [hexp, hXe, TensorProduct.zero_tmul, add_zero, hX, hee, hY,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul', smul_smul, ← add_smul]
  congr 1
  rw [neg_apply, hw]
  linear_combination (-(q v)) * hinv

/-- The inverse `ψ : Clf(q) → Clf(q|_U) ⊗ Clf(δ q|_V)` of the proof. -/
noncomputable def psi (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) :
    Clf q →ₐ[R] Clf (qU q U) ⊗[R] Clf (qVδ q V (discRep (qU q U) b)) :=
  lift _ ⟨psiLin b hUV hδ, psiLin_sq b hUV hδ horth⟩

theorem psi_ι (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (w : W) :
    psi b hUV hδ horth (clfι q w) = psiLin b hUV hδ w := by
  rw [psi]; exact lift_ι_apply _ _ _

theorem psi_jU (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (u : U) :
    psi b hUV hδ horth (clfι q u) = clfι (qU q U) u ⊗ₜ 1 := by
  rw [psi_ι, psiLin_apply, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_of_mem_right hUV.symm u.2, map_zero,
    TensorProduct.tmul_zero, add_zero]

theorem psi_dW (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) :
    psi b hUV hδ horth (dW b) = dElt (clfι (qU q U)) b ⊗ₜ 1 := by
  rw [map_dElt]
  have : (psi b hUV hδ horth).toLinearMap ∘ₗ jU q U =
      (Algebra.TensorProduct.includeLeft : Clf (qU q U) →ₐ[R]
        Clf (qU q U) ⊗[R] Clf (qVδ q V (discRep (qU q U) b))).toLinearMap ∘ₗ
        clfι (qU q U) := by
    ext u; simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply,
      Algebra.TensorProduct.includeLeft_apply, psi_jU]
  rw [this, ← map_dElt, Algebra.TensorProduct.includeLeft_apply]

theorem psi_phi_left (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (u : U) :
    psi b hUV hδ horth (phi b horth (clfι (qU q U) u ⊗ₜ 1)) = clfι (qU q U) u ⊗ₜ 1 := by
  rw [phi, Algebra.TensorProduct.lift_tmul, map_one, mul_one, fU_ι, psi_jU]

theorem psi_phi_right (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (v : V) :
    psi b hUV hδ horth (phi b horth (1 ⊗ₜ clfι _ v)) = 1 ⊗ₜ clfι _ v := by
  rw [phi, Algebra.TensorProduct.lift_tmul, map_one, one_mul, gV_ι, map_mul, psi_dW, psi_ι,
    psiLin_apply, Submodule.projectionOnto_apply_of_mem_right hUV v.2,
    Submodule.projectionOnto_apply_left, map_zero, TensorProduct.zero_tmul, zero_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, eU, mul_smul_comm,
    dElt_sq b (Q := qU q U) (j := clfι (qU q U)) (by intro m; rw [clfι, ι_sq_scalar]),
    Algebra.algebraMap_eq_smul_one, smul_smul, hδ.val_inv_mul, one_smul]

theorem phi_psi_ι (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) (w : W) :
    phi b horth (psi b hUV hδ horth (clfι q w)) = clfι q w := by
  rw [psi_ι, psiLin_apply, map_add, phi, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, fU_ι, gV_ι, eU, map_smul, fU_dU,
    smul_mul_assoc, ← mul_assoc,
    dElt_sq b (Q := qU q U) (j := jU q U) (jU_sq q U), ← Algebra.smul_def, smul_smul,
    hδ.val_inv_mul, one_smul, ← map_add]
  congr 1
  exact U.projection_add_projection_eq_self hUV w

/-- The isomorphism `Clf(q|_U) ⊗_R Clf(δ q|_V) ≃ Clf(q)` of `lem:decomposition`. -/
noncomputable def decompositionEquiv (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v) :
    Clf (qU q U) ⊗[R] Clf (qVδ q V (discRep (qU q U) b)) ≃ₐ[R] Clf q :=
  AlgEquiv.ofAlgHom (phi b horth) (psi b hUV hδ horth)
    (by
      apply CliffordAlgebra.hom_ext; ext w
      simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.comp_apply,
        AlgHom.id_apply]
      exact phi_psi_ι b hUV hδ horth w)
    (by
      ext u
      · simpa using psi_phi_left b hUV hδ horth u
      · simpa using psi_phi_right b hUV hδ horth u)

end Main

/-- **Decomposition Lemma** (`lem:decomposition`, auto tex L2098-2106).

"Let `(W,q)` be a quadratic space over `R`. Suppose given a decomposition `W = U ⊕ V` where
`U` is free of rank `2` and `V` is finitely generated and such that `q(u+v) = q(u)+q(v)` for
all `u ∈ U, v ∈ V`. If `δ = Disc(U,q|_U)` is invertible, then
`Clf(q) ≅ Clf(q|_U) ⊗_R Clf(δ q|_V)`."

Formalization:
* `W = U ⊕ V` is an internal direct sum: `U V : Submodule R W` with `IsCompl U V`;
* "`U` free of rank 2" is the datum of a basis `b : Basis (Fin 2) R U`;
* `δ` is the representative `discRep (q|_U) b = φ(e₁,e₂)^2 - 4 q(e₁) q(e₂)` (L2062,
  `discRep_fin_two`) of `Disc(U, q|_U)` in that basis. Its invertibility does not depend on
  the basis (`isUnit_discRep_iff`), and the algebra `Clf(δ q|_V)` is formed with this
  representative, as in the proof;
* `Clf(q)` is `CliffAuto.Clifford.Clf q = CliffordAlgebra (-q)` (paper sign convention
  `v^2 = -q(v)`), and `⊗_R` is the ordinary (ungraded) tensor product of `R`-algebras.

Divergences: none in the statement. The hypothesis that `V` is finitely generated is kept
(`Module.Finite R V`) but is not used by the proof. The explicit isomorphism is
`decompositionEquiv`, which is the map `φ` of the paper's proof (`e_i ⊗ 1 ↦ e_i`,
`1 ⊗ f_v ↦ d g_v`, `d = e₁e₂ - e₂e₁`). -/
theorem decomposition_lemma {W : Type*} [AddCommGroup W] [Module R W]
    (q : QuadraticForm R W) (U V : Submodule R W) (hUV : IsCompl U V)
    (b : Basis (Fin 2) R U) (_hV : Module.Finite R V)
    (horth : ∀ u ∈ U, ∀ v ∈ V, q (u + v) = q u + q v)
    (hδ : IsUnit (discRep (q.comp U.subtype) b)) :
    Nonempty (Clf q ≃ₐ[R]
      Clf (q.comp U.subtype) ⊗[R] Clf (discRep (q.comp U.subtype) b • q.comp V.subtype)) :=
  ⟨(decompositionEquiv b hUV hδ horth).symm⟩

end CliffAuto.Clifford.Decomposition
