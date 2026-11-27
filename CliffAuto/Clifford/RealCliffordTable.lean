import Mathlib
import CliffAuto.BlackBox.RealCliffordTable
import CliffAuto.Orders.CliffordRealPlace

/-!
# The even-rank classification of real Clifford algebras (NIGHT-QUEUE item 93)

This file proves the black box `CliffAuto.BlackBox.RealClifford.RealCliffordTable`
(`realCliffordTable`): for `n` even and signs `ε : Fin n → SignType`, all nonzero, the real
Clifford algebra `Cl_ε = CliffordAlgebra (weightedSumSquares ℝ (ε ·))` (Mathlib convention
`ι v ^ 2 = Q v`) is `≅ M_k(ℝ)` for some `k` iff `p - q ≡ 0, 2 (mod 8)`, where
`p = #{ε_i = 1}`, `q = #{ε_i = -1}`. It then re-proves the four consumers
`CliffAuto.Orders.CliffordRealPlace.*_table` without the hypothesis `hT : RealCliffordTable`.
The manuscript (auto tex L2678-2682, proof of `prop:maximal-orders-unique` (2)) uses "the
classification of real Clifford algebras" without proof or source; this is a proof of the part
that is used.

## Proof

* `decompEquiv` (splitting off a plane, for `ab ≠ 0`):
  `Cl(⟨a,b⟩ ⊥ Q₂) ≅ Cl⟨a,b⟩ ⊗ Cl((-ab) Q₂)`, by `e_i ⊗ 1 ↦ e_i`, `1 ⊗ w ↦ e₁e₂ w`, with inverse
  `(v, w) ↦ v ⊗ 1 + λ e₁e₂ ⊗ w`, `λ = -(ab)⁻¹`. This is the ℝ-analogue (with the Mathlib sign
  convention and without the factor 4 in the discriminant) of `lem:decomposition`
  (`CliffAuto.Clifford.Decomposition`), proved here directly for an external direct sum.
* Base cases (`split_pp`, `split_pm`, `split_mp`, `quatBase`): `Cl⟨1,1⟩ ≅ Cl⟨1,-1⟩ ≅ Cl⟨-1,1⟩ ≅
  M₂(ℝ)` by explicit `2 × 2` matrices and a dimension count, and `Cl⟨-1,-1⟩ ≅ ℍ`
  (`CliffordAlgebraQuaternion.equiv`); `Cl` of the zero space is `ℝ = M₁(ℝ)` (`split_zero`).
* `isSplit_HH`: `ℍ ⊗ ℍ ≅ Cl(⟨-1,-1⟩ ⊥ ⟨1,1⟩) ≅ Cl(⟨1,1⟩ ⊥ ⟨-1,-1⟩) ≅ M₂(ℝ) ⊗ M₂(ℝ) ≅ M₄(ℝ)`.
* `table_main`: induction on `n`, splitting off `(ε₀, ε₁)`; the tail becomes
  `ε'_i = -ε₀ε₁ ε_{i+2}` and `s = Σ ε_i` changes accordingly. Tensor bookkeeping
  (`IsSplit.tensor`, `IsSplit.tensor_quat`, `quat_of_H_split`, `split_of_H_quat`) gives:
  `Cl_ε ≅ M_k(ℝ)` if `s ≡ 0, 2 (mod 8)` and `Cl_ε ≅ ℍ ⊗ M_k(ℝ)` if `s ≡ 4, 6 (mod 8)`.
* `not_isSplit_and_isQuat` ("only if"): `ℍ ⊗ M_k(ℝ) ≇ M_j(ℝ)` for `k ≠ 0`. If it were, `ℝ^j`
  would be an `ℍ`-vector space on which the matrix units `1 ⊗ E_{ij}` act `ℍ`-linearly, so
  `ℝ^j ≅ (E₁₁ ℝ^j)^k` over `ℍ` and `j = 4kd` (`finrank_eq_of_quat_action`); with `j² = 4k²`
  this forces `4d² = 1`.

The route differs from the one suggested in the queue (Bott periodicity `Cl_{p+1,q+1} ≅
M₂(Cl_{p,q})` and period 8): the plane-splitting step handles all four sign pairs uniformly and
no period-8 isomorphism is needed. The workspace's `Bott1`/`Decomposition` files are not imported
(they use the paper convention `Clf q = CliffordAlgebra (-q)` and internal direct sums).

## Divergences

None from the black-box statement: `realCliffordTable` has exactly the type
`CliffAuto.BlackBox.RealClifford.RealCliffordTable`. As a by-product `table_main` also gives the
quaternionic half (`p - q ≡ 4, 6 (mod 8)` gives `ℍ ⊗ M_k(ℝ)`), stated with `ℍ ⊗ M_k(ℝ)` instead
of `M_k(ℍ)`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. Statements and proofs are AI-generated and kernel-checked;
not reviewed by a human.
-/

namespace CliffAuto.Clifford.RealCliffordTable

open QuadraticMap TensorProduct Module
open scoped Quaternion

/-- `A ≅ M_k(ℝ)` for some `k`. -/
def IsSplit (A : Type*) [Ring A] [Algebra ℝ A] : Prop :=
  ∃ k : ℕ, Nonempty (A ≃ₐ[ℝ] Matrix (Fin k) (Fin k) ℝ)

/-- `A ≅ ℍ ⊗ M_k(ℝ)` (`≅ M_k(ℍ)`) for some `k`. -/
def IsQuat (A : Type*) [Ring A] [Algebra ℝ A] : Prop :=
  ∃ k : ℕ, Nonempty (A ≃ₐ[ℝ] ℍ[ℝ] ⊗[ℝ] Matrix (Fin k) (Fin k) ℝ)

section Tensor

variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

theorem IsSplit.of_equiv (e : A ≃ₐ[ℝ] B) : IsSplit B → IsSplit A
  | ⟨k, ⟨f⟩⟩ => ⟨k, ⟨e.trans f⟩⟩

theorem IsQuat.of_equiv (e : A ≃ₐ[ℝ] B) : IsQuat B → IsQuat A
  | ⟨k, ⟨f⟩⟩ => ⟨k, ⟨e.trans f⟩⟩

/-- `M_a(ℝ) ⊗ M_b(ℝ) ≅ M_{ab}(ℝ)` (Kronecker product). -/
noncomputable def matTensor (a b : ℕ) :
    Matrix (Fin a) (Fin a) ℝ ⊗[ℝ] Matrix (Fin b) (Fin b) ℝ ≃ₐ[ℝ]
      Matrix (Fin (a * b)) (Fin (a * b)) ℝ :=
  (Matrix.kroneckerTMulAlgEquiv (Fin a) (Fin b) ℝ ℝ ℝ ℝ).trans
    ((Algebra.TensorProduct.lid ℝ ℝ).mapMatrix.trans (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv))

theorem IsSplit.tensor (hA : IsSplit A) (hB : IsSplit B) : IsSplit (A ⊗[ℝ] B) := by
  obtain ⟨a, ⟨e⟩⟩ := hA
  obtain ⟨b, ⟨f⟩⟩ := hB
  exact ⟨a * b, ⟨(Algebra.TensorProduct.congr e f).trans (matTensor a b)⟩⟩

theorem IsSplit.tensor_quat (hA : IsSplit A) (hB : IsQuat B) : IsQuat (A ⊗[ℝ] B) := by
  obtain ⟨a, ⟨e⟩⟩ := hA
  obtain ⟨b, ⟨f⟩⟩ := hB
  refine ⟨a * b, ⟨?_⟩⟩
  refine (Algebra.TensorProduct.congr AlgEquiv.refl f).trans ?_
  refine (Algebra.TensorProduct.assoc ℝ ℝ ℝ A ℍ[ℝ] (Matrix (Fin b) (Fin b) ℝ)).symm.trans ?_
  refine (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm ℝ A ℍ[ℝ]) AlgEquiv.refl).trans ?_
  refine (Algebra.TensorProduct.assoc ℝ ℝ ℝ ℍ[ℝ] A (Matrix (Fin b) (Fin b) ℝ)).trans ?_
  exact Algebra.TensorProduct.congr AlgEquiv.refl
    ((Algebra.TensorProduct.congr e AlgEquiv.refl).trans (matTensor a b))

theorem quat_of_H_split (e : A ≃ₐ[ℝ] ℍ[ℝ]) (hB : IsSplit B) : IsQuat (A ⊗[ℝ] B) := by
  obtain ⟨b, ⟨f⟩⟩ := hB
  exact ⟨b, ⟨Algebra.TensorProduct.congr e f⟩⟩

theorem split_of_H_quat (hHH : IsSplit (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ])) (e : A ≃ₐ[ℝ] ℍ[ℝ]) (hB : IsQuat B) :
    IsSplit (A ⊗[ℝ] B) := by
  obtain ⟨b, ⟨f⟩⟩ := hB
  obtain ⟨c, ⟨g⟩⟩ := hHH
  refine ⟨c * b, ⟨?_⟩⟩
  refine (Algebra.TensorProduct.congr e f).trans ?_
  refine (Algebra.TensorProduct.assoc ℝ ℝ ℝ ℍ[ℝ] ℍ[ℝ] (Matrix (Fin b) (Fin b) ℝ)).symm.trans ?_
  exact (Algebra.TensorProduct.congr g AlgEquiv.refl).trans (matTensor c b)

end Tensor

section NotSplit

/-- If `ℍ ⊗ M_k(ℝ)` acts on a finite-dimensional real vector space `V`, then `4k ∣ dim V`:
`V` is an `ℍ`-vector space through `ℍ ⊗ 1`, and the matrix units `1 ⊗ E_{ij}` (which are
`ℍ`-linear) give `V ≅ (E₁₁ V)^k` over `ℍ`. -/
theorem finrank_eq_of_quat_action (k : ℕ) (hk : k ≠ 0) {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V]
    (Ψ : ℍ[ℝ] ⊗[ℝ] Matrix (Fin k) (Fin k) ℝ →ₐ[ℝ] Module.End ℝ V) :
    ∃ d, finrank ℝ V = 4 * (k * d) := by
  let _ : Module ℍ[ℝ] V :=
    Module.compHom V (Ψ.comp (Algebra.TensorProduct.includeLeft (S := ℝ))).toRingHom
  have hsmul : ∀ (h : ℍ[ℝ]) (v : V), h • v = Ψ (h ⊗ₜ 1) v := fun _ _ => rfl
  have : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r h v => by
    rw [hsmul, hsmul, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]⟩
  have hmul : ∀ x y (v : V), Ψ x (Ψ y v) = Ψ (x * y) v := fun x y v => by
    rw [map_mul, Module.End.mul_apply]
  let E : Fin k → Fin k → V →ₗ[ℍ[ℝ]] V := fun i j =>
    { toFun := fun v => Ψ (1 ⊗ₜ Matrix.single i j 1) v
      map_add' := fun v w => map_add _ v w
      map_smul' := fun h v => by
        simp only [RingHom.id_apply, hsmul, hmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one] }
  have hEapp : ∀ i j v, E i j v = Ψ (1 ⊗ₜ Matrix.single i j 1) v := fun _ _ _ => rfl
  have hE : ∀ i j l m (v : V), E i j (E l m v) = if j = l then E i m v else 0 := by
    intro i j l m v
    rw [hEapp, hEapp, hmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    split_ifs with h
    · subst h; rw [Matrix.single_mul_single_same, mul_one, hEapp]
    · rw [Matrix.single_mul_single_of_ne (h := h), TensorProduct.tmul_zero, map_zero,
        LinearMap.zero_apply]
  have hsum : ∀ v : V, ∑ i, E i i v = v := by
    intro v
    simp only [hEapp]
    rw [← LinearMap.sum_apply, ← map_sum, ← TensorProduct.tmul_sum, Matrix.sum_single_one,
      ← Algebra.TensorProduct.one_def, map_one, Module.End.one_apply]
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  let W := LinearMap.range (E i0 i0)
  have hW : ∀ i (v : V), E i0 i v ∈ W := fun i v => ⟨E i0 i v, by rw [hE]; simp⟩
  have hWfix : ∀ w : W, E i0 i0 w = w := by
    rintro ⟨w, u, rfl⟩
    simp [hE]
  let T : V →ₗ[ℍ[ℝ]] (Fin k → W) := LinearMap.pi fun i => (E i0 i).codRestrict W (hW i)
  let S : (Fin k → W) →ₗ[ℍ[ℝ]] V := ∑ i, E i i0 ∘ₗ W.subtype ∘ₗ LinearMap.proj i
  have hST : ∀ v, S (T v) = v := by
    intro v
    simp only [S, T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.pi_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply]
    conv_rhs => rw [← hsum v]
    exact Finset.sum_congr rfl fun i _ => by rw [hE]; simp
  have hTS : ∀ w, T (S w) = w := by
    intro w
    funext l
    apply Subtype.ext
    simp only [S, T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.pi_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply]
    rw [map_sum, Finset.sum_eq_single l]
    · simp only [hE, ↓reduceIte, hWfix]
    · intro i _ hi; simp [hE, Ne.symm hi]
    · simp
  let e : V ≃ₗ[ℍ[ℝ]] (Fin k → W) := LinearEquiv.ofLinearMap T S (LinearMap.ext hTS)
    (LinearMap.ext hST)
  have : Module.Finite ℍ[ℝ] V := Module.Finite.of_restrictScalars_finite ℝ ℍ[ℝ] V
  refine ⟨finrank ℍ[ℝ] W, ?_⟩
  rw [← Module.finrank_mul_finrank ℝ ℍ[ℝ] V, Quaternion.finrank_eq_four, e.finrank_eq,
    Module.finrank_pi_fintype]
  simp

/-- `ℍ ⊗ M_k(ℝ)` is never isomorphic to a matrix algebra `M_j(ℝ)` (unless both are zero). -/
theorem not_isSplit_and_isQuat {A : Type*} [Ring A] [Algebra ℝ A] [Nontrivial A]
    (hS : IsSplit A) (hQ : IsQuat A) : False := by
  obtain ⟨j, ⟨e1⟩⟩ := hS
  obtain ⟨k, ⟨e2⟩⟩ := hQ
  have hk : k ≠ 0 := by
    rintro rfl
    have h10 : (1 : ℍ[ℝ] ⊗[ℝ] Matrix (Fin 0) (Fin 0) ℝ) = 0 := by
      rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℝ) 0,
        TensorProduct.tmul_zero]
    have := subsingleton_of_zero_eq_one h10.symm
    exact not_subsingleton A e2.injective.subsingleton
  let Φ := e2.symm.trans e1
  have hdim := Φ.toLinearEquiv.finrank_eq
  simp only [Module.finrank_tensorProduct, Quaternion.finrank_eq_four, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one] at hdim
  obtain ⟨d, hd⟩ := finrank_eq_of_quat_action k hk
    ((Matrix.toLinAlgEquiv' (n := Fin j) (R := ℝ)).toAlgHom.comp Φ.toAlgHom)
  rw [Module.finrank_fin_fun] at hd
  subst hd
  have hkk : 0 < k * k := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk)
  have h2 : (k * k) * (4 * (d * d)) = (k * k) * 1 := by
    have := hdim; ring_nf at this ⊢; linarith
  have h3 := Nat.eq_of_mul_eq_mul_left hkk h2
  omega

end NotSplit

section RingLemmas

variable {R : Type*} [Ring R]

theorem anti_mul_left {x y : R} (h : x * y = -(y * x)) : x * (x * y) = -((x * y) * x) := by
  rw [mul_assoc, show y * x = -(x * y) by rw [h, neg_neg], mul_neg, neg_neg]

theorem anti_mul_right {x y : R} (h : x * y = -(y * x)) : y * (x * y) = -((x * y) * y) := by
  rw [← mul_assoc, show y * x = -(x * y) by rw [h, neg_neg], neg_mul]

theorem comm_of_anti {a c x : R} (ha : a * x = -(x * a)) (hc : c * x = -(x * c)) :
    (a * c) * x = x * (a * c) := by
  rw [mul_assoc, hc, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]

theorem comm_of_anti' {x d y : R} (hd : x * d = -(d * x)) (hy : x * y = -(y * x)) :
    x * (d * y) = (d * y) * x := by
  rw [← mul_assoc, hd, neg_mul, mul_assoc, hy, mul_neg, neg_neg, mul_assoc]

theorem sq_of_comm {d y : R} (h : d * y = y * d) : (d * y) * (d * y) = (d * d) * (y * y) :=
  calc (d * y) * (d * y) = d * (y * d) * y := by noncomm_ring
    _ = d * (d * y) * y := by rw [h]
    _ = (d * d) * (y * y) := by noncomm_ring

end RingLemmas

/-! ### Splitting off a two-dimensional orthogonal summand -/

section Decomp

open CliffordAlgebra CliffordAlgebraQuaternion

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q₂ : QuadraticForm ℝ M) (a b : ℝ)

/-- `⟨a, b⟩ ⊥ Q₂`. -/
abbrev bigForm : QuadraticForm ℝ ((ℝ × ℝ) × M) := (Q a b).prod Q₂

/-- `d = e₁e₂` in `Cl⟨a,b⟩`. -/
noncomputable abbrev dSmall : CliffordAlgebra (Q a b) := ι (Q a b) (1, 0) * ι (Q a b) (0, 1)

/-- `D = e₁e₂` in `Cl(⟨a,b⟩ ⊥ Q₂)`. -/
noncomputable abbrev dBig : CliffordAlgebra (bigForm Q₂ a b) :=
  ι (bigForm Q₂ a b) ((1, 0), 0) * ι (bigForm Q₂ a b) ((0, 1), 0)

theorem small_anti : ι (Q a b) (1, 0) * ι (Q a b) (0, 1) = -(ι (Q a b) (0, 1) * ι (Q a b) (1, 0)) :=
  ι_mul_ι_comm_of_isOrtho (by simp [isOrtho_def, Q_apply])

theorem ι_small (v : ℝ × ℝ) : ι (Q a b) v = v.1 • ι (Q a b) (1, 0) + v.2 • ι (Q a b) (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

theorem ι_mul_dSmall (v : ℝ × ℝ) : ι (Q a b) v * dSmall a b = -(dSmall a b * ι (Q a b) v) := by
  have h1 := anti_mul_left (small_anti a b)
  have h2 := anti_mul_right (small_anti a b)
  rw [ι_small, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    h1, h2, neg_add, smul_neg, smul_neg]

theorem dSmall_sq : dSmall a b * dSmall a b = algebraMap ℝ _ (-(a * b)) := by
  have h : dSmall a b * dSmall a b = -((ι (Q a b) (1, 0) * ι (Q a b) (1, 0)) *
      (ι (Q a b) (0, 1) * ι (Q a b) (0, 1))) := by
    rw [dSmall, mul_assoc, ← mul_assoc (ι (Q a b) (0, 1)), ← neg_neg (ι (Q a b) (0, 1) * _),
      ← small_anti]
    noncomm_ring
  rw [h, ι_sq_scalar, ι_sq_scalar, ← map_mul, ← map_neg]
  simp [Q_apply]

theorem big_anti_e : ι (bigForm Q₂ a b) ((1, 0), 0) * ι (bigForm Q₂ a b) ((0, 1), 0) =
    -(ι (bigForm Q₂ a b) ((0, 1), 0) * ι (bigForm Q₂ a b) ((1, 0), 0)) :=
  ι_mul_ι_comm_of_isOrtho (by simp [isOrtho_def, Q_apply])

theorem big_anti (v : ℝ × ℝ) (w : M) : ι (bigForm Q₂ a b) (v, 0) * ι (bigForm Q₂ a b) (0, w) =
    -(ι (bigForm Q₂ a b) (0, w) * ι (bigForm Q₂ a b) (v, 0)) :=
  ι_mul_ι_comm_of_isOrtho (by simp [isOrtho_def])

theorem dBig_comm (w : M) : dBig Q₂ a b * ι (bigForm Q₂ a b) (0, w) =
    ι (bigForm Q₂ a b) (0, w) * dBig Q₂ a b :=
  comm_of_anti (big_anti Q₂ a b _ w) (big_anti Q₂ a b _ w)

/-- `f : Cl⟨a,b⟩ → Cl(⟨a,b⟩ ⊥ Q₂)`. -/
noncomputable abbrev fIncl : CliffordAlgebra (Q a b) →ₐ[ℝ] CliffordAlgebra (bigForm Q₂ a b) :=
  CliffordAlgebra.map (QuadraticMap.Isometry.inl (Q a b) Q₂)

theorem fIncl_ι (v : ℝ × ℝ) : fIncl Q₂ a b (ι (Q a b) v) = ι (bigForm Q₂ a b) (v, 0) := by
  simp [fIncl]

theorem fIncl_dSmall : fIncl Q₂ a b (dSmall a b) = dBig Q₂ a b := by
  simp [fIncl, dSmall, dBig]

theorem dBig_sq : dBig Q₂ a b * dBig Q₂ a b = algebraMap ℝ _ (-(a * b)) := by
  rw [← fIncl_dSmall, ← map_mul, dSmall_sq, AlgHom.commutes]

theorem gIncl_sq (w : M) :
    (dBig Q₂ a b * ι (bigForm Q₂ a b) (0, w)) * (dBig Q₂ a b * ι (bigForm Q₂ a b) (0, w)) =
      algebraMap ℝ _ (((-(a * b)) • Q₂) w) := by
  have hd : dBig Q₂ a b * dBig Q₂ a b = algebraMap ℝ _ (-(a * b)) := by
    rw [← fIncl_dSmall, ← map_mul, dSmall_sq, AlgHom.commutes]
  rw [sq_of_comm (dBig_comm Q₂ a b w), hd, ι_sq_scalar, ← map_mul]
  simp

/-- `g : Cl((-ab) Q₂) → Cl(⟨a,b⟩ ⊥ Q₂)`, `w ↦ D w`. -/
noncomputable def gIncl :
    CliffordAlgebra ((-(a * b)) • Q₂) →ₐ[ℝ] CliffordAlgebra (bigForm Q₂ a b) :=
  CliffordAlgebra.lift _ ⟨LinearMap.mulLeft ℝ (dBig Q₂ a b) ∘ₗ ι (bigForm Q₂ a b) ∘ₗ
    LinearMap.inr ℝ _ _, gIncl_sq Q₂ a b⟩

theorem gIncl_ι (w : M) :
    gIncl Q₂ a b (ι _ w) = dBig Q₂ a b * ι (bigForm Q₂ a b) (0, w) := by
  rw [gIncl]; exact lift_ι_apply _ _ _

theorem fg_comm (x y) : Commute (fIncl Q₂ a b x) (gIncl Q₂ a b y) := by
  have h1 : ∀ (v : ℝ × ℝ) y, Commute (ι (bigForm Q₂ a b) (v, 0)) (gIncl Q₂ a b y) := by
    intro v y
    induction y using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | ι w =>
      rw [gIncl_ι]
      refine comm_of_anti' ?_ (big_anti Q₂ a b v w)
      rw [← fIncl_ι, ← fIncl_dSmall, ← map_mul, ι_mul_dSmall, map_neg, map_mul]
    | mul a c ha hc => rw [map_mul]; exact ha.mul_right hc
    | add a c ha hc => rw [map_add]; exact ha.add_right hc
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | ι v => rw [fIncl_ι]; exact h1 v y
  | mul a c ha hc => rw [map_mul]; exact ha.mul_left hc
  | add a c ha hc => rw [map_add]; exact ha.add_left hc

/-- `φ : Cl⟨a,b⟩ ⊗ Cl((-ab) Q₂) → Cl(⟨a,b⟩ ⊥ Q₂)`. -/
noncomputable def phiD : CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂) →ₐ[ℝ]
    CliffordAlgebra (bigForm Q₂ a b) :=
  Algebra.TensorProduct.lift (fIncl Q₂ a b) (gIncl Q₂ a b) (fg_comm Q₂ a b)

/-- `λ = -(ab)⁻¹`. -/
noncomputable def lam : ℝ := -(a * b)⁻¹

/-- `(v, w) ↦ v ⊗ 1 + λ d ⊗ w`. -/
noncomputable def psiLin : (ℝ × ℝ) × M →ₗ[ℝ]
    CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂) :=
  (Algebra.TensorProduct.includeLeft : CliffordAlgebra (Q a b) →ₐ[ℝ]
      CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂)).toLinearMap ∘ₗ
      ι (Q a b) ∘ₗ LinearMap.fst ℝ _ _ +
    TensorProduct.mk ℝ _ _ (lam a b • dSmall a b) ∘ₗ ι _ ∘ₗ LinearMap.snd ℝ _ _

theorem psiLin_apply (x : (ℝ × ℝ) × M) : psiLin Q₂ a b x =
    ι (Q a b) x.1 ⊗ₜ 1 + (lam a b • dSmall a b) ⊗ₜ ι ((-(a * b)) • Q₂) x.2 := by
  simp [psiLin, TensorProduct.smul_tmul']

variable {a b}

theorem lam_mul (hab : a * b ≠ 0) : lam a b * (-(a * b)) = 1 := by
  rw [lam, neg_mul_neg]; exact inv_mul_cancel₀ hab

theorem psiLin_sq (hab : a * b ≠ 0) (x : (ℝ × ℝ) × M) :
    psiLin Q₂ a b x * psiLin Q₂ a b x = algebraMap ℝ _ (bigForm Q₂ a b x) := by
  rw [psiLin_apply]
  set X : CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂) := ι (Q a b) x.1 ⊗ₜ 1
  set Y : CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂) :=
    (lam a b • dSmall a b) ⊗ₜ ι ((-(a * b)) • Q₂) x.2
  have expand : (X + Y) * (X + Y) = X * X + (X * Y + Y * X) + Y * Y := by noncomm_ring
  have hX : X * X = algebraMap ℝ _ (Q a b x.1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar, one_mul]; rfl
  have hXY : X * Y + Y * X = 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, ← TensorProduct.add_tmul, mul_smul_comm, smul_mul_assoc, ι_mul_dSmall, smul_neg,
      neg_add_cancel, TensorProduct.zero_tmul]
  have hY : Y * Y = algebraMap ℝ _ (Q₂ x.2) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_smul_comm, dSmall_sq, ι_sq_scalar,
      Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra (Q a b)),
      Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra ((-(a * b)) • Q₂)), smul_smul,
      TensorProduct.smul_tmul_smul, Algebra.algebraMap_eq_smul_one,
      ← Algebra.TensorProduct.one_def]
    congr 1
    rw [_root_.smul_apply, smul_eq_mul]
    linear_combination (Q₂ x.2 * (lam a b * (-(a * b)) + 1)) * lam_mul hab
  rw [expand, hX, hXY, hY, add_zero, ← map_add]
  simp [QuadraticMap.prod_apply]

/-- `ψ : Cl(⟨a,b⟩ ⊥ Q₂) → Cl⟨a,b⟩ ⊗ Cl((-ab) Q₂)`. -/
noncomputable def psiD (hab : a * b ≠ 0) : CliffordAlgebra (bigForm Q₂ a b) →ₐ[ℝ]
    CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂) :=
  CliffordAlgebra.lift _ ⟨psiLin Q₂ a b, psiLin_sq Q₂ hab⟩

theorem psiD_ι (hab : a * b ≠ 0) (x : (ℝ × ℝ) × M) :
    psiD Q₂ hab (ι _ x) = psiLin Q₂ a b x := by
  rw [psiD]; exact lift_ι_apply _ _ _

theorem psiD_dBig (hab : a * b ≠ 0) : psiD Q₂ hab (dBig Q₂ a b) = dSmall a b ⊗ₜ 1 := by
  simp only [dBig, map_mul, psiD_ι, psiLin_apply, map_zero, TensorProduct.tmul_zero, add_zero,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem phi_psi (hab : a * b ≠ 0) : (phiD Q₂ a b).comp (psiD Q₂ hab) = AlgHom.id ℝ _ := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
  rw [psiD_ι, psiLin_apply, map_add, phiD, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, fIncl_ι, map_smul, fIncl_dSmall, gIncl_ι,
    smul_mul_assoc, ← mul_assoc, dBig_sq, ← Algebra.smul_def, smul_smul, lam_mul hab, one_smul,
    ← map_add]
  simp

theorem psi_phi (hab : a * b ≠ 0) : (psiD Q₂ hab).comp (phiD Q₂ a b) = AlgHom.id ℝ _ := by
  apply Algebra.TensorProduct.ext
  · apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.comp_apply,
      AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
    rw [phiD, Algebra.TensorProduct.lift_tmul, map_one, mul_one, fIncl_ι, psiD_ι, psiLin_apply]
    simp
  · apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro w
    simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.comp_apply,
      AlgHom.id_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
    rw [phiD, Algebra.TensorProduct.lift_tmul, map_one, one_mul, gIncl_ι, map_mul,
      psiD_dBig, psiD_ι, psiLin_apply]
    simp only [map_zero, TensorProduct.zero_tmul, zero_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
    rw [mul_smul_comm, dSmall_sq, Algebra.algebraMap_eq_smul_one, smul_smul, lam_mul hab,
      one_smul]

/-- **Splitting off `⟨a, b⟩`** (`ab ≠ 0`): `Cl(⟨a,b⟩ ⊥ Q₂) ≅ Cl⟨a,b⟩ ⊗ Cl((-ab) Q₂)`. -/
noncomputable def decompEquiv (hab : a * b ≠ 0) : CliffordAlgebra (bigForm Q₂ a b) ≃ₐ[ℝ]
    CliffordAlgebra (Q a b) ⊗[ℝ] CliffordAlgebra ((-(a * b)) • Q₂) :=
  AlgEquiv.ofAlgHom (psiD Q₂ hab) (phiD Q₂ a b) (psi_phi Q₂ hab) (phi_psi Q₂ hab)

end Decomp

/-! ### Base cases -/

section Base

open CliffordAlgebra CliffordAlgebraQuaternion

theorem finrank_clQ (a b : ℝ) : finrank ℝ (CliffordAlgebra (Q a b)) = 4 := by
  rw [(CliffordAlgebraQuaternion.equiv (c₁ := a) (c₂ := b)).toLinearEquiv.finrank_eq,
    QuaternionAlgebra.finrank_eq_four]

/-- `Cl⟨-1,-1⟩ ≅ ℍ` (Mathlib convention `ι v ^ 2 = Q v`). -/
noncomputable def quatBase : CliffordAlgebra (Q (-1 : ℝ) (-1)) ≃ₐ[ℝ] ℍ[ℝ] :=
  CliffordAlgebraQuaternion.equiv

theorem split_base (a b : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A * A = a • 1)
    (hB : B * B = b • 1) (hAB : A * B = -(B * A))
    (hsp : ∀ X, ∃ x y z w : ℝ, X = x • 1 + y • A + z • B + w • (A * B)) :
    IsSplit (CliffordAlgebra (Q a b)) := by
  let f : ℝ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight A + (LinearMap.snd ℝ ℝ ℝ).smulRight B
  have hf : ∀ v, f v = v.1 • A + v.2 • B := fun v => rfl
  have hsq : ∀ v, f v * f v = algebraMap ℝ _ (Q a b v) := by
    intro v
    rw [hf, Q_apply, Algebra.algebraMap_eq_smul_one]
    have hAB' : B * A = -(A * B) := by rw [hAB, neg_neg]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hA, hB, hAB']
    module
  let F := CliffordAlgebra.lift (Q a b) ⟨f, hsq⟩
  have hF : ∀ v, F (ι _ v) = f v := fun v => lift_ι_apply _ _ _
  have hsurj : Function.Surjective F := by
    intro X
    obtain ⟨x, y, z, w, rfl⟩ := hsp X
    refine ⟨algebraMap ℝ _ x + y • ι _ (1, 0) + z • ι _ (0, 1) + w • (ι _ (1, 0) * ι _ (0, 1)),
      ?_⟩
    simp only [map_add, map_smul, map_mul, hF, hf,
      Algebra.algebraMap_eq_smul_one]
    simp
  have : FiniteDimensional ℝ (CliffordAlgebra (Q a b)) :=
    Module.finite_of_finrank_pos (by rw [finrank_clQ]; norm_num)
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap)
      (by rw [finrank_clQ, Module.finrank_matrix]; simp)).mpr hsurj
  exact ⟨2, ⟨AlgEquiv.ofBijective F ⟨hinj, hsurj⟩⟩⟩

theorem split_pp : IsSplit (CliffordAlgebra (Q (1 : ℝ) 1)) :=
  split_base 1 1 !![1, 0; 0, -1] !![0, 1; 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun X => ⟨(X 0 0 + X 1 1) / 2, (X 0 0 - X 1 1) / 2, (X 0 1 + X 1 0) / 2,
      (X 0 1 - X 1 0) / 2, by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring⟩)

theorem split_pm : IsSplit (CliffordAlgebra (Q (1 : ℝ) (-1))) :=
  split_base 1 (-1) !![1, 0; 0, -1] !![0, 1; -1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun X => ⟨(X 0 0 + X 1 1) / 2, (X 0 0 - X 1 1) / 2, (X 0 1 - X 1 0) / 2,
      (X 0 1 + X 1 0) / 2, by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring⟩)

theorem split_mp : IsSplit (CliffordAlgebra (Q (-1 : ℝ) 1)) :=
  split_base (-1) 1 !![0, 1; -1, 0] !![1, 0; 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun X => ⟨(X 0 0 + X 1 1) / 2, (X 0 1 - X 1 0) / 2, (X 0 0 - X 1 1) / 2,
      -(X 0 1 + X 1 0) / 2, by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring⟩)

/-- `ℝ ≅ M_1(ℝ)`. -/
noncomputable def realMatOne : ℝ ≃ₐ[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
  AlgEquiv.ofBijective (Algebra.ofId ℝ _) ⟨(algebraMap ℝ _).injective, fun X =>
    ⟨X 0 0, by
      ext i j; fin_cases i; fin_cases j; simp [Algebra.ofId_apply, Matrix.algebraMap_eq_diagonal]⟩⟩

theorem split_zero (Q : QuadraticForm ℝ (Fin 0 → ℝ)) : IsSplit (CliffordAlgebra Q) := by
  have h0 : ∀ v : Fin 0 → ℝ, v = 0 := fun v => Subsingleton.elim _ _
  let F : CliffordAlgebra Q →ₐ[ℝ] ℝ := CliffordAlgebra.lift Q ⟨0, fun v => by
    rw [h0 v]; simp only [mul_zero, map_zero]⟩
  let e : CliffordAlgebra Q ≃ₐ[ℝ] ℝ := AlgEquiv.ofAlgHom F (Algebra.ofId ℝ _)
    (Subsingleton.elim _ _)
    (by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      rw [h0 v]
      simp only [map_zero])
  exact ⟨1, ⟨e.trans realMatOne⟩⟩

end Base

/-! ### `ℍ ⊗ ℍ ≅ M₄(ℝ)` -/

section HH

open CliffordAlgebra CliffordAlgebraQuaternion

/-- Equal forms have isomorphic Clifford algebras. -/
noncomputable def clEq {V : Type*} [AddCommGroup V] [Module ℝ V] {Q Q' : QuadraticForm ℝ V}
    (h : Q = Q') : CliffordAlgebra Q ≃ₐ[ℝ] CliffordAlgebra Q' := by
  subst h; exact AlgEquiv.refl

/-- `ℍ ⊗ ℍ ≅ Cl(⟨-1,-1⟩ ⊥ ⟨1,1⟩) ≅ Cl(⟨1,1⟩ ⊥ ⟨-1,-1⟩) ≅ M₂(ℝ) ⊗ M₂(ℝ)`. -/
theorem isSplit_HH : IsSplit (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]) := by
  have e1 := decompEquiv (Q (1 : ℝ) 1) (a := -1) (b := -1) (by norm_num)
  have e2 := decompEquiv (Q (-1 : ℝ) (-1)) (a := 1) (b := 1) (by norm_num)
  have h1 : (-((-1 : ℝ) * -1)) • Q (1 : ℝ) 1 = Q (-1) (-1) := by
    ext v; simp [Q_apply]; ring
  have h2 : (-((1 : ℝ) * 1)) • Q (-1 : ℝ) (-1) = Q 1 1 := by
    ext v; simp [Q_apply]; ring
  have iso := CliffordAlgebra.equivOfIsometry
    (QuadraticMap.IsometryEquiv.prodComm (Q (-1 : ℝ) (-1)) (Q 1 1))
  refine IsSplit.of_equiv ?_ (IsSplit.tensor split_pp split_pp)
  exact (Algebra.TensorProduct.congr quatBase.symm (quatBase.symm.trans (clEq h1.symm))).trans
    (e1.symm.trans (iso.trans (e2.trans (Algebra.TensorProduct.congr AlgEquiv.refl (clEq h2)))))

end HH

/-! ### The induction on the rank -/

section Induction

open CliffordAlgebra CliffordAlgebraQuaternion

/-- `Cl(Σ ε_i x_i²)` (Mathlib convention `ι v ^ 2 = Q v`). -/
abbrev ClS {n : ℕ} (ε : Fin n → SignType) : Type :=
  CliffordAlgebra (weightedSumSquares ℝ fun i => (ε i : ℝ))

/-- `Σ ε_i`, which is `p - q` when all `ε_i ≠ 0`. -/
def sgnSum {n : ℕ} (ε : Fin n → SignType) : ℤ := ∑ i, (ε i : ℤ)

theorem card_sub_card_eq_sgnSum {n : ℕ} (ε : Fin n → SignType) :
    ((Finset.univ.filter fun i => ε i = 1).card : ℤ) -
        (Finset.univ.filter fun i => ε i = -1).card = sgnSum ε := by
  have h : ∀ s : SignType, (s : ℤ) = (if s = 1 then 1 else 0) - (if s = -1 then 1 else 0) := by
    intro s; cases s <;> decide
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib, sgnSum]
  exact Finset.sum_congr rfl fun i _ => (h (ε i)).symm

/-- `(Fin (m+2) → ℝ) ≅ (ℝ × ℝ) × (Fin m → ℝ)`. -/
def splitLin (m : ℕ) : (Fin (m + 2) → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × (Fin m → ℝ) where
  toFun x := ((x 0, x 1), fun i => x i.succ.succ)
  invFun p := Fin.cons p.1.1 (Fin.cons p.1.2 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    show Fin.cons (x 0) (Fin.cons (Fin.tail x 0) (Fin.tail (Fin.tail x))) = x
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  right_inv p := rfl

/-- `Σ_{i < m+2} w_i x_i² ≅ ⟨w_0, w_1⟩ ⊥ Σ_{i<m} w_{i+2} x_i²`. -/
def splitIso {m : ℕ} (w : Fin (m + 2) → ℝ) :
    (weightedSumSquares ℝ w).IsometryEquiv
      ((Q (w 0) (w 1)).prod (weightedSumSquares ℝ fun i : Fin m => w i.succ.succ)) where
  toLinearEquiv := splitLin m
  map_app' x := by
    simp only [splitLin, QuadraticMap.prod_apply, Q_apply, weightedSumSquares_apply, smul_eq_mul,
      Fin.sum_univ_succ,
      Fin.succ_zero_eq_one]
    ring

theorem smul_wss {n : ℕ} (c : ℝ) (w : Fin n → ℝ) :
    c • weightedSumSquares ℝ w = weightedSumSquares ℝ fun i => c * w i := by
  ext x
  simp [weightedSumSquares_apply, Finset.mul_sum, mul_assoc]

/-- `Cl_{ε} ≅ Cl⟨ε₀, ε₁⟩ ⊗ Cl_{ε'}` with `ε'_i = -ε₀ε₁ ε_{i+2}`. -/
noncomputable def stepEquiv {m : ℕ} (ε : Fin (m + 2) → SignType)
    (h01 : (ε 0 : ℝ) * ε 1 ≠ 0) :
    ClS ε ≃ₐ[ℝ] CliffordAlgebra (Q (ε 0 : ℝ) (ε 1)) ⊗[ℝ]
      ClS (fun i : Fin m => -(ε 0 * ε 1) * ε i.succ.succ) :=
  (CliffordAlgebra.equivOfIsometry (splitIso _)).trans ((decompEquiv _ h01).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (clEq (by
      rw [smul_wss]; congr 1; funext i; simp [SignType.coe_mul, SignType.coe_neg]))))

theorem sign_cases (s : SignType) (hs : s ≠ 0) : s = 1 ∨ s = -1 := by
  cases s <;> simp_all

theorem coe_ne_zero (s : SignType) (hs : s ≠ 0) : (s : ℝ) ≠ 0 := by
  rcases sign_cases s hs with h | h <;> simp [h]

theorem base_sign (s t : SignType) (hs : s ≠ 0) (ht : t ≠ 0) :
    (s = -1 → t = -1 → Nonempty (CliffordAlgebra (Q (s : ℝ) t) ≃ₐ[ℝ] ℍ[ℝ])) ∧
      (¬ (s = -1 ∧ t = -1) → IsSplit (CliffordAlgebra (Q (s : ℝ) t))) := by
  rcases s with _ | _ | _ <;> rcases t with _ | _ | _
  any_goals first | exact absurd rfl hs | exact absurd rfl ht
  · exact ⟨fun _ _ => ⟨quatBase⟩, fun h => absurd ⟨rfl, rfl⟩ h⟩
  · exact ⟨fun _ h => absurd h (by decide), fun _ => split_mp⟩
  · exact ⟨fun h _ => absurd h (by decide), fun _ => split_pm⟩
  · exact ⟨fun h _ => absurd h (by decide), fun _ => split_pp⟩

/-- **The even-rank real Clifford table, both halves.** For `n` even and all `ε_i ≠ 0`, with
`s = Σ ε_i = p - q`: `s` is even, `Cl_ε ≅ M_k(ℝ)` if `s ≡ 0, 2 (mod 8)`, and
`Cl_ε ≅ ℍ ⊗ M_k(ℝ)` if `s ≡ 4, 6 (mod 8)`. -/
theorem table_main : ∀ (n : ℕ) (ε : Fin n → SignType), Even n → (∀ i, ε i ≠ 0) →
    sgnSum ε % 2 = 0 ∧ (sgnSum ε % 8 = 0 ∨ sgnSum ε % 8 = 2 → IsSplit (ClS ε)) ∧
      (sgnSum ε % 8 = 4 ∨ sgnSum ε % 8 = 6 → IsQuat (ClS ε)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ε hn hε
  rcases n with _ | _ | m
  · have h0 : sgnSum ε = 0 := by simp [sgnSum]
    rw [h0]
    exact ⟨rfl, fun _ => split_zero _, fun h => by omega⟩
  · exact absurd hn (by decide)
  · have hm : Even m := by
      rcases hn with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have hε' : ∀ i : Fin m, -(ε 0 * ε 1) * ε i.succ.succ ≠ 0 := by
      intro i; simp [hε]
    obtain ⟨hp, hS, hQ⟩ := ih m (by omega) _ hm hε'
    have h01 : (ε 0 : ℝ) * ε 1 ≠ 0 := mul_ne_zero (coe_ne_zero _ (hε 0)) (coe_ne_zero _ (hε 1))
    have e := stepEquiv ε h01
    have hs : sgnSum ε = ε 0 + ε 1 + ∑ i : Fin m, (ε i.succ.succ : ℤ) := by
      simp only [sgnSum, Fin.sum_univ_succ, Fin.succ_zero_eq_one]; ring
    have hs' : sgnSum (fun i : Fin m => -(ε 0 * ε 1) * ε i.succ.succ) =
        -((ε 0 : ℤ) * ε 1) * ∑ i : Fin m, (ε i.succ.succ : ℤ) := by
      simp only [sgnSum, SignType.coe_mul, SignType.coe_neg, Finset.mul_sum]
    obtain ⟨hH, hSp⟩ := base_sign (ε 0) (ε 1) (hε 0) (hε 1)
    generalize sgnSum (fun i : Fin m => -(ε 0 * ε 1) * ε i.succ.succ) = s' at hp hS hQ hs'
    generalize ∑ i : Fin m, (ε i.succ.succ : ℤ) = t at hs hs'
    rcases sign_cases (ε 0) (hε 0) with h0 | h0 <;>
      rcases sign_cases (ε 1) (hε 1) with h1 | h1 <;>
      simp only [h0, h1, SignType.coe_one, SignType.coe_neg, neg_neg, mul_one, one_mul,
        mul_neg, neg_mul] at hs hs'
    · have hA := hSp (by simp [h0])
      exact ⟨by omega, fun h => IsSplit.of_equiv e (IsSplit.tensor hA (hS (by omega))),
        fun h => IsQuat.of_equiv e (IsSplit.tensor_quat hA (hQ (by omega)))⟩
    · have hA := hSp (by simp [h0])
      exact ⟨by omega, fun h => IsSplit.of_equiv e (IsSplit.tensor hA (hS (by omega))),
        fun h => IsQuat.of_equiv e (IsSplit.tensor_quat hA (hQ (by omega)))⟩
    · have hA := hSp (by simp [h1])
      exact ⟨by omega, fun h => IsSplit.of_equiv e (IsSplit.tensor hA (hS (by omega))),
        fun h => IsQuat.of_equiv e (IsSplit.tensor_quat hA (hQ (by omega)))⟩
    · obtain ⟨eH⟩ := hH h0 h1
      exact ⟨by omega,
        fun h => IsSplit.of_equiv e (split_of_H_quat isSplit_HH eH (hQ (by omega))),
        fun h => IsQuat.of_equiv e (quat_of_H_split eH (hS (by omega)))⟩

end Induction

/-- **The black box `RealCliffordTable` holds** (NIGHT-QUEUE item 93). -/
theorem realCliffordTable : CliffAuto.BlackBox.RealClifford.RealCliffordTable := by
  intro n ε hn hε
  rw [card_sub_card_eq_sgnSum]
  obtain ⟨hp, hS, hQ⟩ := table_main n ε hn hε
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  refine ⟨fun hsplit => ?_, hS⟩
  by_contra h
  exact not_isSplit_and_isQuat (A := ClS ε) hsplit (hQ (by omega))

/-! ### The consumers without the hypothesis `hT` -/

section Corollaries

open NumberField IsDedekindDomain nonZeroDivisors
open CliffAuto.Clifford CliffAuto.Clifford.CSA
open CliffAuto.BlackBox.Reiner CliffAuto.BlackBox.ReinerLocal
open CliffAuto.BlackBox.ReinerLocalGlobal CliffAuto.BlackBox.ReinerLocalRamified
open CliffAuto.Orders CliffAuto.Orders.MaximalOrdersGC
open CliffAuto.Orders.MaximalOrdersInner (innerAut)

variable {W : Type} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W} {r : ℕ}
  {b : Module.Basis (Fin r) ℚ W} {K : Type} [Field K] [NumberField K]

/-- **`prop:maximal-orders-unique` (2), bijection (tex L2622)**:
`CliffordRealPlace.maximal_orders_unique_part2_table` with the black box
`RealCliffordTable` discharged by `realCliffordTable`. -/
theorem maximal_orders_unique_part2 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    ∃ (n : ℕ) (nrd : Clf q → K), Module.finrank K (Clf q) = n ^ 2 ∧ IsReducedNorm K n nrd ∧
      ∃ d : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'} → GC q b K,
        (∀ (Λ' : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'}) (M : AddSubgroup (Clf q))
          (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), IsConnecting K Λ Λ'.1 M →
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = latticeNrd nrd M →
          d Λ' = gcMk q b K I) ∧
        (∀ Λ₁ Λ₂ : {Λ' : Subring (Clf q) // IsMaximalOrder Λ'},
          d Λ₁ = d Λ₂ ↔ ∃ w : (Clf q)ˣ, Λ₂.1 = Λ₁.1.map (innerAut w : Clf q →+* Clf q)) ∧
        Function.Surjective d :=
  CliffordRealPlace.maximal_orders_unique_part2_table hRN hCE hWD hMul hE hS hLD hLB
    realCliffordTable hb hnd hr hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (2), "in particular" (tex L2623)**:
`CliffordRealPlace.maximal_orders_conj_iff_odd_table` with the
black box `RealCliffordTable` discharged by `realCliffordTable`. -/
theorem maximal_orders_conj_iff_odd (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)]
    (Λ : Subring (Clf q)) (hΛ : IsMaximalOrder Λ) :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      Odd (Nat.card (ClC q b K)) :=
  CliffordRealPlace.maximal_orders_conj_iff_odd_table hRN hCE hWD hMul hE hS hLD hLB
    realCliffordTable hb hnd hr hr3 hδ Λ hΛ

/-- **`prop:maximal-orders-unique` (3) (tex L2624)**:
`CliffordRealPlace.maximal_orders_unique_part3_table` with the black box
`RealCliffordTable` discharged by `realCliffordTable`. -/
theorem maximal_orders_unique_part3 (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hSL : NrdClassSemilinear.{0, 0})
    (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    2 * Nat.card (Quotient (ringIsoSetoid (Clf q))) =
      Nat.card (GC q b K) + Nat.card {x : GC q b K // x ^ 2 = 1} :=
  CliffordRealPlace.maximal_orders_unique_part3_table hRN hCE hWD hMul hE hS hLD hLB
    realCliffordTable hSL hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

/-- **`prop:maximal-orders-unique` (3), "in particular" (tex L2625)**:
`CliffordRealPlace.iso_implies_conj_iff_table` with the black box
`RealCliffordTable` discharged by `realCliffordTable`. -/
theorem iso_implies_conj_iff (hRN : ReducedNormExists.{0, 0})
    (hCE : ConnectingLatticeExists.{0, 0}) (hWD : NrdClassWellDefined.{0, 0})
    (hMul : NrdClassMul.{0, 0}) (hE : EichlerConjugacy.{0, 0})
    (hS : NrdClassSurjective.{0, 0})
    (hLD : LocalIndexDvdTwo.{0, 0}) (hLB : LocalIndexBaseChange.{0, 0})
    (hSL : NrdClassSemilinear.{0, 0})
    (hMLM : MaximalLocalOfMaximal)
    (hLG : LatticeLocalGlobal) (hA : LocalMaximalTensor) (h1 : LocalQuaternionMatrix)
    (h2 : QuaternionUnramifiedIntegers) (h3 : UnramifiedCompositumIntegers)
    (h4 : UniqueMaximalOrderUnramified) (hSupp : NrdLocalSupport)
    (hb : IsOrthoBasis q b) (hnd : ∀ j, q (b j) ≠ 0) (hr : Odd r) (hr3 : 3 < r)
    (hδ : ∀ s : ℚ, s ^ 2 ≠ Jscalar q b) [Algebra K (Clf q)] [Algebra.IsCentral K (Clf q)] :
    (∀ Λ₁ Λ₂ : Subring (Clf q), IsMaximalOrder Λ₁ → IsMaximalOrder Λ₂ →
      Nonempty (Λ₁ ≃+* Λ₂) → ∃ u : (Clf q)ˣ, innerAut u '' (Λ₁ : Set (Clf q)) = Λ₂) ↔
      ∀ x : GC q b K, x ^ 2 = 1 :=
  CliffordRealPlace.iso_implies_conj_iff_table hRN hCE hWD hMul hE hS hLD hLB
    realCliffordTable hSL hMLM hLG hA h1 h2 h3 h4 hSupp hb hnd hr hr3 hδ

end Corollaries


end CliffAuto.Clifford.RealCliffordTable
