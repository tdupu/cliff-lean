import CliffAuto.Clifford.CSA2
import CliffAuto.CasesSmall.Ex579.Quat

/-!
# Example: `(-2,-3,-5 / ℚ)` is not central (`cliff-revised-revision-01-auto.tex` L1960-1967)

> Consider `A = (-2,-3,-5 / ℚ)`. Then we have
> `(-2,-3,-5/ℚ) ≅ (-2,-3/ℚ) ⊗_ℚ (30/ℚ) ≅ (-2,-3/ℚ) ⊗_ℚ ℚ(√30) ≅ (-2,-3/ℚ(√30))`.
> This implies that `A` is not central over `ℚ`: its center is `ℚ(√30)`.
> If the basis vectors are `γ_1,γ_2,γ_3` with `γ_1^2=-2, γ_2^2=-3, γ_3^2=-5` with
> `γ_iγ_j = -γ_jγ_i` for `i ≠ j`, one can check that the central element `J := γ_1γ_2γ_3`
> satisfies `J^2 = 30`. […] Note that since the rank of `A` is not a square, `A` cannot be a
> central simple algebra over `ℚ`.

## Main declarations
* `A = Clf(ℚ^3, 2x^2+3y^2+5z^2)`, generators `γ i` with `γ_sq` (`γ_i^2 = -d_i`) and
  `γ_anticomm`; `J = γ_1γ_2γ_3`.
* `J_mul_J : J * J = 30` (the sign is as printed), `J_mem_center`, `J_not_mem_range`
  (`J ∉ ℚ`, since `30` is not a rational square), `not_isCentral : ¬ Algebra.IsCentral ℚ A`.
* `center_eq_adjoin` (`Z(A) = ℚ[J]`), `center_toSubmodule` (`Z(A) = ℚ ⊕ ℚJ`),
  `centerEquiv : ℚ[t]/(t^2-30) ≃ₐ[ℚ] Z(A)` (`t ↦ J`), `isField_center` (`Z(A)` is the field
  `ℚ(√30)`), and `isSimpleRing_A`.
* `finrank_A : dim_ℚ A = 8`, `eight_not_square`, `not_centralSimple`.
* `tensorEquiv : (-2,-3/ℚ) ⊗_ℚ Z(A) ≃ₐ[ℚ] A` (`γ_1 ↦ γ_1`, `γ_2 ↦ γ_2`, `z ↦ z`) and
  `baseChangeEquiv : (-2,-3 / Z(A)) ≃ₐ[ℚ] A`, the Clifford algebra of `2x^2+3y^2` base changed to
  the field `Z(A) ≅ ℚ(√30)`.
* Bundled: `exNotCentral`.

## Conventions and divergences
* Paper convention `Clf q = CliffordAlgebra (-q)`, so `(-2,-3,-5/ℚ) = Clf(ℚ^3, 2x^2+3y^2+5z^2)`
  and `γ_i^2 = -2,-3,-5`.
* `ℚ(√30)` is represented by the centre `Z(A)` itself, together with
  `Z(A) ≅ ℚ[t]/(t^2-30)` and `IsField Z(A)`; the middle factor `(30/ℚ) = ℚ[J]` is likewise
  `Z(A)`. `(-2,-3/ℚ(√30))` is `CliffordAlgebra` of the base change of `-(2x^2+3y^2)` to `Z(A)`
  (Mathlib's `QuadraticForm.baseChange`, on `Z(A) ⊗_ℚ ℚ^2`).
* "`A` cannot be central simple" is proved from `¬ IsCentral` (centrality fails); the paper's
  reason, that `dim_ℚ A = 8` is not a square, is recorded (`finrank_A`, `eight_not_square`) but
  the theorem "a central simple algebra has square dimension" is not in Mathlib at this pin and
  is not used.

## AI statement
Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as a
lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. Statements and proofs are
AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.ExNotCentral

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.CSA CliffAuto.Clifford.CSA2
open Polynomial Module
open scoped TensorProduct

/-- The weights `2, 3, 5`. -/
def d : Fin 3 → ℚ := ![2, 3, 5]

/-- The form `2x^2+3y^2+5z^2` on `ℚ^3`. -/
noncomputable abbrev qA : QuadraticForm ℚ (Fin 3 → ℚ) := QuadraticMap.weightedSumSquares ℚ d

/-- `A = (-2,-3,-5 / ℚ) = Clf(ℚ^3, 2x^2+3y^2+5z^2)`. -/
abbrev A : Type := Clf qA

/-- The standard basis of `ℚ^3`. -/
noncomputable abbrev bA : Basis (Fin 3) ℚ (Fin 3 → ℚ) := Pi.basisFun ℚ (Fin 3)

/-- The generators `γ_1, γ_2, γ_3` (indexed `0,1,2`). -/
noncomputable def γ (i : Fin 3) : A := clfι qA (Pi.single i 1)

theorem qA_single (i : Fin 3) : qA (Pi.single i 1) = d i := by
  simp [qA, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem γ_sq (i : Fin 3) : γ i * γ i = algebraMap ℚ A (-d i) := by
  rw [γ, clfι_sq, qA_single, map_neg]

theorem isOrthoBasis : IsOrthoBasis qA bA := by
  intro i j hij
  rw [QuadraticMap.polar]
  simp only [Pi.basisFun_apply, qA, QuadraticMap.weightedSumSquares_apply]
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.single_apply]
  fin_cases i <;> fin_cases j <;> simp_all [d]

theorem hnd : ∀ i, qA (bA i) ≠ 0 := by
  intro i
  rw [Pi.basisFun_apply, qA_single]
  fin_cases i <;> simp [d]

theorem γ_anticomm {i j : Fin 3} (hij : i ≠ j) : γ i * γ j = -(γ j * γ i) := by
  have := anticomm isOrthoBasis hij
  simpa [γ] using this

/-- `J = γ_1γ_2γ_3`. -/
noncomputable def J : A := γ 0 * γ 1 * γ 2

theorem J_eq_Jelt : J = Jelt qA bA := by
  simp [J, Jelt, γ, List.ofFn_succ, mul_assoc]

theorem Jscalar_eq : Jscalar qA bA = 30 := by
  simp only [Jscalar, Pi.basisFun_apply, qA_single, Fin.prod_univ_three]
  norm_num [d]

/-- **`J^2 = 30`** (as printed). -/
theorem J_mul_J : J * J = algebraMap ℚ A 30 := by
  rw [J_eq_Jelt, Jelt_mul_Jelt isOrthoBasis, Jscalar_eq]

/-- **`J` is central.** -/
theorem J_mem_center : J ∈ Subalgebra.center ℚ A := by
  rw [J_eq_Jelt]
  exact Jelt_mem_center isOrthoBasis bA.span_eq (by decide)

/-- `30` is not the square of a rational number. -/
theorem sq_ne_thirty (r : ℚ) : r ^ 2 ≠ 30 := by
  intro h
  obtain ⟨z, rfl⟩ := CliffAuto.CasesSmall.Ex579.int_of_sq_int (n := 30) (by exact_mod_cast h)
  have hz : z ^ 2 = 30 := by exact_mod_cast h
  have h1 : z ≤ 5 := by nlinarith
  have h2 : -5 ≤ z := by nlinarith
  interval_cases z <;> omega

/-- **`J ∉ ℚ`.** -/
theorem J_not_mem_range : J ∉ Set.range (algebraMap ℚ A) := by
  rintro ⟨r, hr⟩
  have h := J_mul_J
  rw [← hr, ← map_mul] at h
  exact sq_ne_thirty r (by rw [sq]; exact (algebraMap ℚ A).injective h)

/-- **`A` is not central over `ℚ`.** -/
theorem not_isCentral : ¬ Algebra.IsCentral ℚ A := by
  intro h
  obtain ⟨r, hr⟩ := h.out J_mem_center
  exact J_not_mem_range ⟨r, hr⟩

/-- **The centre is `ℚ[J]`.** -/
theorem center_eq_adjoin : Subalgebra.center ℚ A = Algebra.adjoin ℚ {J} := by
  rw [J_eq_Jelt]
  exact center_eq_adjoin_Jelt two_ne_zero isOrthoBasis hnd (by decide)

/-- **The centre is `ℚ ⊕ ℚJ`.** -/
theorem center_toSubmodule :
    Subalgebra.toSubmodule (Subalgebra.center ℚ A) = Submodule.span ℚ {1, J} := by
  apply le_antisymm
  · intro x hx
    have hfix := (mem_center_iff_fixed isOrthoBasis hnd x).mp hx
    rw [eq_add_smul_Jelt isOrthoBasis (by decide) (fun S h1 h2' =>
      repr_eq_zero_of_fixed two_ne_zero isOrthoBasis hfix
        (Finset.nonempty_iff_ne_empty.mpr h1) (Or.inl h2')), ← J_eq_Jelt,
      Algebra.algebraMap_eq_smul_one]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact (Subalgebra.center ℚ A).one_mem
    · exact J_mem_center

/-- **`Z(A) ≅ ℚ[t]/(t^2 - 30)`**, `t ↦ J`. -/
noncomputable def centerEquiv : AdjoinRoot (X ^ 2 - C (30 : ℚ)) ≃ₐ[ℚ] Subalgebra.center ℚ A :=
  (AdjoinRoot.algEquivOfEq ℚ _ _ (by rw [Jscalar_eq])).trans
    (centerEquivAdjoinRoot two_ne_zero isOrthoBasis hnd (by decide))

theorem centerEquiv_root : (centerEquiv (AdjoinRoot.root _) : A) = J := by
  rw [centerEquiv, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root,
    centerEquivAdjoinRoot_root, J_eq_Jelt]

/-- **`Z(A)` is a field** (namely `ℚ(√30)`). -/
theorem isField_center : IsField (Subalgebra.center ℚ A) :=
  isField_center_of_odd two_ne_zero isOrthoBasis hnd (by decide)
    (fun s => by rw [Jscalar_eq]; exact sq_ne_thirty s)

theorem isSimpleRing_A : IsSimpleRing A :=
  isSimpleRing_of_odd two_ne_zero isOrthoBasis hnd (by decide)
    (fun s => by rw [Jscalar_eq]; exact sq_ne_thirty s)

/-- `dim_ℚ A = 8`. -/
theorem finrank_A : finrank ℚ A = 8 := by
  rw [finrank_clf qA bA]; rfl

theorem eight_not_square : ¬ ∃ m : ℕ, m * m = 8 := by
  rintro ⟨m, hm⟩
  have : m ≤ 3 := by nlinarith
  interval_cases m <;> omega

/-- **`A` is not a central simple algebra over `ℚ`.** -/
theorem not_centralSimple : ¬ (Algebra.IsCentral ℚ A ∧ IsSimpleRing A) :=
  fun h => not_isCentral h.1

/-! ### `A ≅ (-2,-3/ℚ) ⊗_ℚ ℚ(√30) ≅ (-2,-3/ℚ(√30))` -/

/-- The weights `2, 3`. -/
def d2 : Fin 2 → ℚ := ![2, 3]

/-- The form `2x^2+3y^2` on `ℚ^2`. -/
noncomputable abbrev qB : QuadraticForm ℚ (Fin 2 → ℚ) := QuadraticMap.weightedSumSquares ℚ d2

/-- `(-2,-3/ℚ) = Clf(ℚ^2, 2x^2+3y^2)`. -/
abbrev B : Type := Clf qB

/-- `(a,b) ↦ aγ_1 + bγ_2`. -/
noncomputable def toAlin : (Fin 2 → ℚ) →ₗ[ℚ] A :=
  (LinearMap.proj 0).smulRight (γ 0) + (LinearMap.proj 1).smulRight (γ 1)

theorem toAlin_apply (v : Fin 2 → ℚ) : toAlin v = v 0 • γ 0 + v 1 • γ 1 := rfl

theorem toAlin_sq (v : Fin 2 → ℚ) : toAlin v * toAlin v = algebraMap ℚ A ((-qB) v) := by
  have h10 := γ_anticomm (show (1 : Fin 3) ≠ 0 by decide)
  rw [toAlin_apply]
  simp only [add_mul, mul_add, smul_mul_smul_comm, γ_sq, h10, Algebra.algebraMap_eq_smul_one]
  simp only [neg_apply, qB, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two,
    d2, d, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  module

/-- The algebra map `(-2,-3/ℚ) → A`, `γ_i ↦ γ_i`. -/
noncomputable def fB : B →ₐ[ℚ] A := CliffordAlgebra.lift (-qB) ⟨toAlin, toAlin_sq⟩

theorem fB_ι (v : Fin 2 → ℚ) : fB (clfι qB v) = toAlin v := by
  simp [fB]

/-- The algebra map `(-2,-3/ℚ) ⊗_ℚ Z(A) → A`, `x ⊗ z ↦ x z`. -/
noncomputable def tensorMapA : B ⊗[ℚ] Subalgebra.center ℚ A →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift fB (Subalgebra.center ℚ A).val
    (fun x z => (Subalgebra.mem_center_iff.mp z.2 (fB x)))

theorem tensorMapA_tmul (x : B) (z : Subalgebra.center ℚ A) :
    tensorMapA (x ⊗ₜ z) = fB x * z := rfl

theorem γ01J : γ 0 * γ 1 * J = (-6 : ℚ) • γ 2 := by
  have h10 := γ_anticomm (show (1 : Fin 3) ≠ 0 by decide)
  have : γ 0 * γ 1 * J = γ 0 * (γ 1 * γ 0) * γ 1 * γ 2 := by simp [J, mul_assoc]
  rw [this, h10]
  have h0 := γ_sq 0
  have h1 := γ_sq 1
  calc γ 0 * -(γ 0 * γ 1) * γ 1 * γ 2 = -((γ 0 * γ 0) * (γ 1 * γ 1) * γ 2) := by
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = (-6 : ℚ) • γ 2 := by
        rw [h0, h1, ← map_mul, ← Algebra.smul_def]
        norm_num [d]

theorem tensorMapA_surjective : Function.Surjective tensorMapA := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← CliffordAlgebra.adjoin_range_ι]
  refine Algebra.adjoin_le ?_
  have hγ : ∀ i, γ i ∈ tensorMapA.range := by
    have h0 : γ 0 ∈ tensorMapA.range := ⟨clfι qB (Pi.single 0 1) ⊗ₜ 1, by
      simp [tensorMapA_tmul, fB_ι, toAlin_apply]⟩
    have h1 : γ 1 ∈ tensorMapA.range := ⟨clfι qB (Pi.single 1 1) ⊗ₜ 1, by
      simp [tensorMapA_tmul, fB_ι, toAlin_apply]⟩
    have hJ : J ∈ tensorMapA.range := ⟨1 ⊗ₜ ⟨J, J_mem_center⟩, by simp [tensorMapA_tmul]⟩
    have h2 : γ 2 = (-1 / 6 : ℚ) • (γ 0 * γ 1 * J) := by
      rw [γ01J, smul_smul]; norm_num
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, h2]
      exact Subalgebra.smul_mem _ (mul_mem (mul_mem h0 h1) hJ) _
  rintro _ ⟨v, rfl⟩
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hv]
  simp only [map_add, map_smul]
  exact add_mem (add_mem (Subalgebra.smul_mem _ (hγ 0) _) (Subalgebra.smul_mem _ (hγ 1) _))
    (Subalgebra.smul_mem _ (hγ 2) _)

instance : FiniteDimensional ℚ A := Module.Finite.of_basis (clfBasis qA bA)

instance : FiniteDimensional ℚ B := Module.Finite.of_basis (clfBasis qB (Pi.basisFun ℚ (Fin 2)))

instance : FiniteDimensional ℚ (Subalgebra.center ℚ A) :=
  Module.Finite.of_injective (Subalgebra.center ℚ A).val.toLinearMap Subtype.val_injective

theorem finrank_center : finrank ℚ (Subalgebra.center ℚ A) = 2 := by
  have hf : (X ^ 2 - C (30 : ℚ)) ≠ 0 := (monic_X_pow_sub_C _ two_ne_zero).ne_zero
  rw [← centerEquiv.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

theorem finrank_B : finrank ℚ B = 4 := by
  rw [finrank_clf qB (Pi.basisFun ℚ (Fin 2))]; rfl

/-- **`(-2,-3/ℚ) ⊗_ℚ ℚ(√30) ≅ A`**, with `ℚ(√30) = Z(A) = ℚ[J]`. -/
noncomputable def tensorEquiv : B ⊗[ℚ] Subalgebra.center ℚ A ≃ₐ[ℚ] A :=
  AlgEquiv.ofBijective tensorMapA ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := tensorMapA.toLinearMap) (by
      rw [Module.finrank_tensorProduct, finrank_B, finrank_center, finrank_A])).mpr
      tensorMapA_surjective, tensorMapA_surjective⟩

theorem tensorEquiv_tmul (x : B) (z : Subalgebra.center ℚ A) :
    tensorEquiv (x ⊗ₜ z) = fB x * z := rfl

instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- **`A ≅ (-2,-3 / ℚ(√30))`**: the Clifford algebra of `-(2x^2+3y^2)` base changed to the field
`Z(A) ≅ ℚ(√30)` is isomorphic to `A` (as `ℚ`-algebras). -/
noncomputable def baseChangeEquiv :
    CliffordAlgebra ((-qB).baseChange (Subalgebra.center ℚ A)) ≃ₐ[ℚ] A :=
  (((CliffordAlgebra.equivBaseChange (Subalgebra.center ℚ A) (-qB)).restrictScalars ℚ).trans
    (Algebra.TensorProduct.comm ℚ _ _)).trans tensorEquiv

/-- **Example L1960-1967**, bundled. -/
theorem exNotCentral :
    (∀ i, γ i * γ i = algebraMap ℚ A (-d i)) ∧ (∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) ∧
    J * J = algebraMap ℚ A 30 ∧ J ∈ Subalgebra.center ℚ A ∧
    J ∉ Set.range (algebraMap ℚ A) ∧ ¬ Algebra.IsCentral ℚ A ∧
    Subalgebra.center ℚ A = Algebra.adjoin ℚ {J} ∧
    Subalgebra.toSubmodule (Subalgebra.center ℚ A) = Submodule.span ℚ {1, J} ∧
    Nonempty (AdjoinRoot (X ^ 2 - C (30 : ℚ)) ≃ₐ[ℚ] Subalgebra.center ℚ A) ∧
    IsField (Subalgebra.center ℚ A) ∧
    Nonempty (B ⊗[ℚ] Subalgebra.center ℚ A ≃ₐ[ℚ] A) ∧
    Nonempty (CliffordAlgebra ((-qB).baseChange (Subalgebra.center ℚ A)) ≃ₐ[ℚ] A) ∧
    finrank ℚ A = 8 ∧ (¬ ∃ m : ℕ, m * m = 8) ∧ ¬ (Algebra.IsCentral ℚ A ∧ IsSimpleRing A) :=
  ⟨γ_sq, fun _ _ h => γ_anticomm h, J_mul_J, J_mem_center, J_not_mem_range, not_isCentral,
    center_eq_adjoin, center_toSubmodule, ⟨centerEquiv⟩, isField_center, ⟨tensorEquiv⟩,
    ⟨baseChangeEquiv⟩, finrank_A, eight_not_square, not_centralSimple⟩

end CliffAuto.Clifford.ExNotCentral
