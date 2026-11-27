import CliffAuto.Clifford.BigForm
import CliffAuto.Clifford.CSA2
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The even-rank norm corollary after `prop:big-form-02` (`L1740-corollary`)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the unlabelled
corollary at L1740-1749 (J E13.2) and its proof (L1750-1752).

Main declarations (status: PROVED, no `sorry`):
* `L1740_corollary`: the corollary, bundled with the facts its proof uses (`Clf(q_K)` central
  simple; a splitting exists over `AlgebraicClosure K`).
* `item1`: `N(a) = Nrd(a)^{2^{n/2}}` for every splitting, and the splitting size is `2^{n/2}`.
* `algebraMap_det_mulLeft`: for any `K`-algebra `A` and splitting `L ⊗_K A ≅ M_d(L)`,
  `N_{A/K}(a) = Nrd(a)^d` (Reiner §9); `nrdSplit` is the reduced norm `det(e(1 ⊗ a))`.
* `isCentralSimple`, `exists_splitting`: from `CSA2.isCentral_of_even`,
  `CSA2.isSimpleRing_of_even` (corollary L2159), an orthogonal basis, Mathlib's
  `CliffordAlgebra.equivBaseChange` and Wedderburn over an algebraically closed field.
Part (2) is `BigForm.item4`. Divergences are listed at `L1740_corollary`.

Convention: the paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.BigForm Module TensorProduct

namespace CliffAuto.Clifford.L1740

/-! ### The reduced norm relative to a splitting, and `N = Nrd^m` -/

section Splitting

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
variable {L : Type*} [Field L] [Algebra K L] {d : ℕ}

/-- The reduced norm relative to a splitting `e : L ⊗_K A ≅ M_d(L)` (Reiner, *Maximal Orders*,
§9, as cited in the proof at L1752): `Nrd(a) = det(e(1 ⊗ a))`. -/
noncomputable def nrdSplit (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin d) (Fin d) L) (a : A) : L :=
  (e (1 ⊗ₜ a)).det

theorem stdBasis_repr (X : Matrix (Fin d) (Fin d) L) (i j : Fin d) :
    (Matrix.stdBasis L (Fin d) (Fin d)).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis]

/-- Left multiplication by `M` on `M_d(L)` has determinant `det(M)^d`. -/
theorem det_mulLeft_matrix (M : Matrix (Fin d) (Fin d) L) :
    LinearMap.det (LinearMap.mulLeft L M) = M.det ^ d := by
  rw [← LinearMap.det_toMatrix (Matrix.stdBasis L (Fin d) (Fin d))]
  have : LinearMap.toMatrix (Matrix.stdBasis L (Fin d) (Fin d)) (Matrix.stdBasis L (Fin d) (Fin d))
      (LinearMap.mulLeft L M) =
        Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin d) (Fin d) L) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, stdBasis_repr,
      Matrix.stdBasis_eq_single, Matrix.kroneckerMap_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    by_cases h : j = l
    · subst h; simp
    · have h' : ¬ l = j := fun h' => h h'.symm
      simp [h, h']
  rw [this, Matrix.det_kronecker]
  simp

theorem mulLeft_baseChange (a : A) :
    (LinearMap.mulLeft K a).baseChange L = LinearMap.mulLeft L ((1 : L) ⊗ₜ[K] a) := by
  ext x
  simp

/-- `N(a) = Nrd(a)^d` for every splitting `L ⊗_K A ≅ M_d(L)` (the left regular norm is the
`d`-th power of the reduced norm, Reiner §9). -/
theorem algebraMap_det_mulLeft [Module.Free K A] [Module.Finite K A]
    (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin d) (Fin d) L) (a : A) :
    algebraMap K L (LinearMap.det (LinearMap.mulLeft K a)) = nrdSplit e a ^ d := by
  rw [← LinearMap.det_baseChange, mulLeft_baseChange,
    ← LinearMap.det_conj (LinearMap.mulLeft L ((1 : L) ⊗ₜ[K] a)) e.toLinearEquiv]
  have : (e.toLinearEquiv : L ⊗[K] A →ₗ[L] Matrix (Fin d) (Fin d) L) ∘ₗ
      LinearMap.mulLeft L ((1 : L) ⊗ₜ[K] a) ∘ₗ
      (e.toLinearEquiv.symm : Matrix (Fin d) (Fin d) L →ₗ[L] L ⊗[K] A) =
      LinearMap.mulLeft L (e (1 ⊗ₜ a)) := by
    ext X : 1
    simp [map_mul]
  rw [this, det_mulLeft_matrix, nrdSplit]

/-- A splitting forces `dim_K A = d^2`. -/
theorem finrank_eq_sq (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin d) (Fin d) L) :
    Module.finrank K A = d ^ 2 := by
  rw [← Module.finrank_baseChange (R := L) (S := K) (M' := A), e.toLinearEquiv.finrank_eq]
  simp [Module.finrank_matrix, sq]

end Splitting

/-! ### Field side: `Clf(Q)` is central simple and split by `K̄` -/

section FieldSide

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) {n : ℕ} (bV : Basis (Fin n) K V)

include bV in
theorem exists_ortho_basis (h2 : (2 : K) ≠ 0) (hQ : Q.Nondegenerate) :
    ∃ v : Basis (Fin n) K V, IsOrthoBasis Q v ∧ ∀ i, Q (v i) ≠ 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have : FiniteDimensional K V := Module.Finite.of_basis bV
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis (QuadraticForm.associated_isSymm K Q)
  have hfr : finrank K V = n := by rw [finrank_eq_card_basis bV, Fintype.card_fin]
  let v : Basis (Fin n) K V := v0.reindex (finCongr hfr)
  have hv : IsOrthoBasis Q v := by
    intro i j hij
    have h0 := hv0 (show (finCongr hfr).symm i ≠ (finCongr hfr).symm j from
      fun h => hij ((finCongr hfr).symm.injective h))
    have h1 : QuadraticMap.polar Q (v i) (v j) =
        (2 : K) * QuadraticMap.associated Q (v i) (v j) := by
      have := congrArg (fun B => B (v i) (v j)) (QuadraticMap.two_nsmul_associated K Q)
      simp only [LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply] at this
      rw [← this, two_nsmul, two_mul]
    rw [h1]
    simp only [v, Basis.reindex_apply]
    rw [show QuadraticMap.associated Q (v0 ((finCongr hfr).symm i)) (v0 ((finCongr hfr).symm j))
      = 0 from h0, mul_zero]
  refine ⟨v, hv, ?_⟩
  exact (CSA2.nondegenerate_iff h2 hv).mp ((QuadraticMap.nondegenerate_polar_iff).2 hQ)

include bV in
/-- The Corollary of `sec:factoring` (L2159, even case) used in the proof at L1752:
`Clf(Q)` is central simple over `K` when `n` is even and `Q` is nondegenerate. -/
theorem isCentralSimple (h2 : (2 : K) ≠ 0) (hQ : Q.Nondegenerate) (hn : Even n) :
    Algebra.IsCentral K (Clf Q) ∧ IsSimpleRing (Clf Q) := by
  obtain ⟨v, hv, hnd⟩ := exists_ortho_basis Q bV h2 hQ
  exact ⟨CSA2.isCentral_of_even h2 hv hnd hn, CSA2.isSimpleRing_of_even h2 hv hnd hn⟩

theorem neg_baseChange (L : Type*) [Field L] [Algebra K L] [Invertible (2 : K)] :
    (-Q).baseChange L = -(Q.baseChange L) := by
  apply _root_.baseChange_ext
  intro m
  simp [QuadraticForm.baseChange_tmul]

include bV in
/-- `Clf(Q)` is split by an algebraic closure of `K`: `K̄ ⊗_K Clf(Q) ≅ M_d(K̄)` for some `d`.
So the reduced norm `nrdSplit` is defined. -/
theorem exists_splitting (h2 : (2 : K) ≠ 0) (hQ : Q.Nondegenerate) (hn : Even n) :
    ∃ d : ℕ, Nonempty (AlgebraicClosure K ⊗[K] Clf Q ≃ₐ[AlgebraicClosure K]
      Matrix (Fin d) (Fin d) (AlgebraicClosure K)) := by
  set L := AlgebraicClosure K
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have h2L : (2 : L) ≠ 0 := by
    intro h; apply h2; apply (algebraMap K L).injective; rw [map_ofNat, h, map_zero]
  let _ : Invertible (2 : L) := invertibleOfNonzero h2L
  obtain ⟨v, hv, hnd⟩ := exists_ortho_basis Q bV h2 hQ
  let vL : Basis (Fin n) L (L ⊗[K] V) := v.baseChange L
  have hvL : IsOrthoBasis (Q.baseChange L) vL := by
    intro i j hij
    have := congrArg (fun B => B (vL i) (vL j)) (QuadraticForm.polarBilin_baseChange (A := L) Q)
    simp only [QuadraticMap.polarBilin_apply_apply] at this
    rw [this]
    simp [vL, Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul, hv i j hij]
  have hndL : ∀ i, Q.baseChange L (vL i) ≠ 0 := by
    intro i
    simp [vL, Basis.baseChange_apply, QuadraticForm.baseChange_tmul, hnd i]
  have hsimple : IsSimpleRing (CliffordAlgebra ((-Q).baseChange L)) := by
    rw [neg_baseChange]
    exact CSA2.isSimpleRing_of_even h2L hvL hndL hn
  have : IsSimpleRing (L ⊗[K] Clf Q) :=
    IsSimpleRing.of_ringEquiv (CliffordAlgebra.equivBaseChange L (-Q)).toRingEquiv hsimple
  have : Module.Finite K (Clf Q) := Module.Finite.of_basis (clfBasis Q bV)
  obtain ⟨d, _, he⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed L (L ⊗[K] Clf Q)
  exact ⟨d, he⟩

end FieldSide

/-! ### The corollary -/

section Main

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W) {n : ℕ} (b : Basis (Fin n) R W)
variable (K : Type*) [Field K] [Algebra R K]

theorem two_ne_zero_K [IsDomain R] [IsFractionRing R K] (h2 : (2 : R) ≠ 0) : (2 : K) ≠ 0 := by
  intro h; apply h2; apply IsFractionRing.injective R K; rw [map_ofNat, h, map_zero]

/-- Item (1) for one splitting: if `L ⊗_K Clf(q_K) ≅ M_d(L)`, then `d = 2^{n/2}` and
`N(a) = Nrd(a)^{2^{n/2}}` for every `a ∈ Clf(W,q)`. -/
theorem item1 (hn : Even n) (L : Type*) [Field L] [Algebra K L] {d : ℕ}
    (e : L ⊗[K] Clf (qK q b K) ≃ₐ[L] Matrix (Fin d) (Fin d) L) :
    d = 2 ^ (n / 2) ∧ ∀ a : Clf q,
      algebraMap K L (algebraMap R K (LinearMap.det (LinearMap.mulLeft R a))) =
        nrdSplit e (φ q b K a) ^ (2 ^ (n / 2)) := by
  have hd : d = 2 ^ (n / 2) := by
    have h1 := finrank_eq_sq e
    rw [finrank_clf_qK q b K] at h1
    obtain ⟨k, rfl⟩ := hn
    have : (2 : ℕ) ^ (k + k) = (2 ^ ((k + k) / 2)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    exact Nat.pow_left_injective (by norm_num) (h1.symm.trans this)
  refine ⟨hd, fun a => ?_⟩
  set bK := b.baseChange K
  have : Module.Free K (K ⊗[R] W) := Module.Free.of_basis bK
  have : Module.Finite K (K ⊗[R] W) := Module.Finite.of_basis bK
  have : Module.Free K (Clf (qK q b K)) := Module.Free.of_basis (clfBasis _ bK)
  have : Module.Finite K (Clf (qK q b K)) := Module.Finite.of_basis (clfBasis _ bK)
  rw [← det_mulLeft_φ q b K, algebraMap_det_mulLeft e, ← hd]

/-- The unlabelled corollary at L1740-1749 of `cliff-revised-revision-01-auto.tex`
(J E13.2), with its proof at L1750-1752:

"Let `R` be an integral domain of characteristic `≠ 2` with fraction field `K`, and let `W` be
a free `R` module of even rank `n` with a quadratic form `q` such that `q_K` is non-degenerate.
1. For any `a ∈ Clf(W,q)` we have `N(a) = Nrd(a)^{2^{n/2}}`.
2. For any `a` in the Clifford monoid we have `N(a) = nrd(a)^{2^{n-1}}`."

Proof (L1751-1752): `Clf(q_K)` is central simple over `K` of degree `2^{n/2}`; for a central
simple algebra of degree `m` the norm of the left regular representation is `Nrd^m` (Reiner,
*Maximal Orders*, §9); part (2) is `prop:big-form-02`(4).

Formalization (conjuncts, in order):
* (CSA) `Clf(q_K)` is central and simple over `K` (`Algebra.IsCentral`, `IsSimpleRing`).
* (Split) it is split by `K̄ = AlgebraicClosure K`, so `Nrd` is defined.
* (1) for EVERY field `L ⊇ K` and EVERY splitting `e : L ⊗_K Clf(q_K) ≅ M_d(L)`: `d = 2^{n/2}`
  (the degree) and `N(a) = Nrd_e(a)^{2^{n/2}}` in `L`, where `Nrd_e(a) = det(e(1 ⊗ a))`.
* (2) for `0 < n`, `a` in the Clifford monoid with `nrd(a) = r ∈ R`: `N(a) = r^{2^{n-1}}`.

Divergences:
* `N(a)` is `det_R(x ↦ a x)` on `Clf(W,q)` (as in `prop:big-form-02`(4)); `Nrd(a)` is the
  reduced norm of the image `φ(a)` of `a` in `Clf(q_K)`, defined as in Reiner §9 by a
  splitting (`nrdSplit`). The facts that `Nrd(a)` lies in `K` and does not depend on the
  splitting are NOT formalized (Mathlib has no reduced norm); the identity is proved for every
  splitting, which is the content of (1) under either choice.
* (2) adds `0 < n`: for `n = 0` the exponent `2^{n-1}` is not an integer (as for
  `prop:big-form-02`(4)). `nrd(a) ∈ R` is the hypothesis `nrd q a = algebraMap R _ r`.
* Characteristic `≠ 2` is `(2 : R) ≠ 0`; "even rank `n`" is `b : Basis (Fin n) R W` with
  `Even n`; `q_K` is `qK q b K` and "non-degenerate" is `QuadraticMap.Nondegenerate`. -/
theorem L1740_corollary [IsDomain R] [IsFractionRing R K] (h2 : (2 : R) ≠ 0) (hn : Even n)
    (hqK : (qK q b K).Nondegenerate) (L : Type*) [Field L] [Algebra K L] :
    (Algebra.IsCentral K (Clf (qK q b K)) ∧ IsSimpleRing (Clf (qK q b K))) ∧
    (∃ d : ℕ, Nonempty (AlgebraicClosure K ⊗[K] Clf (qK q b K) ≃ₐ[AlgebraicClosure K]
      Matrix (Fin d) (Fin d) (AlgebraicClosure K))) ∧
    (∀ {d : ℕ} (e : L ⊗[K] Clf (qK q b K) ≃ₐ[L] Matrix (Fin d) (Fin d) L),
      d = 2 ^ (n / 2) ∧ ∀ a : Clf q,
        algebraMap K L (algebraMap R K (LinearMap.det (LinearMap.mulLeft R a))) =
          nrdSplit e (φ q b K a) ^ (2 ^ (n / 2))) ∧
    (0 < n → ∀ a ∈ cliffordMonoid q, ∀ r : R, nrd q a = algebraMap R (Clf q) r →
      LinearMap.det (LinearMap.mulLeft R a) = r ^ (2 ^ (n - 1))) := by
  have h2K := two_ne_zero_K K h2
  refine ⟨isCentralSimple _ (b.baseChange K) h2K hqK hn,
    exists_splitting _ (b.baseChange K) h2K hqK hn, fun e => item1 q b K hn L e,
    fun hn0 a ha r hr => item4 q b K h2 hn0 hqK ha hr⟩

end Main

end CliffAuto.Clifford.L1740
