import CliffAuto.Clifford.L1740

/-!
# Example: three norms on `Clf(ℂ^10, q)` (`cliff-revised-revision-01-auto.tex` L1541-1547)

> Consider the Clifford algebra of a non-degenerate quadratic form `q` on `ℂ^10` over `ℂ`.
> Then `C = Clf(ℂ^10, q) ≃ ℂ^{2^5 × 2^5}`. Let `a ∈ ℂ`. Let `Nrd` be the reduced norm of `C` as
> an order over `ℂ`, as defined in [Reiner1975, pg 122]. Then
> `nrd(a) = a^2, N(a) = a^{2^10}, Nrd(a) = a^{2^5}`.

## Main declarations
* `finrank_C : dim_ℂ C = 2^10`; `isCentralSimple_C` (`C` is central simple, from
  `L1740.isCentralSimple`);
* `exists_matrixEquiv : Nonempty (C ≃ₐ[ℂ] M_32(ℂ))` (`C ≃ ℂ^{2^5 × 2^5}`), by Wedderburn over the
  algebraically closed field `ℂ` and a dimension count;
* `nrd_scalar : nrd(a) = a^2` (the paper's `nrd(x) = x x̄`, `CliffAuto.Clifford.nrd`);
* `norm_scalar : N(a) = a^{2^10}` (`N = Algebra.norm ℂ`, the determinant of left multiplication);
* `Nrd_scalar`: for *every* splitting `e : ℂ ⊗_ℂ C ≃ M_d(ℂ)`, `d = 2^5` and
  `Nrd(a) = det(e(1 ⊗ a)) = a^{2^5}` (`L1740.nrdSplit`, the reduced norm of Reiner §9);
  `exists_splitting` provides one;
* bundled: `exNormsC10`.

## Conventions and divergences
* Paper convention `Clf(W,q) = CliffordAlgebra (-q)`; `ℂ^10` is `Fin 10 → ℂ`; "non-degenerate"
  is `QuadraticMap.Nondegenerate`.
* `a ∈ ℂ` is identified with its image `algebraMap ℂ C a`. `nrd(a)` is an element of `C`, so
  `nrd(a) = a^2` is stated in `C`.
* `Nrd` is the reduced norm relative to a splitting field, `Nrd(x) = det(e(1 ⊗ x))` (Reiner,
  *Maximal Orders*, §9, as in `L1740.nrdSplit`); since `ℂ` is algebraically closed the splitting
  field is `ℂ` itself. The statement is proved for every splitting, so it does not depend on the
  choice. Reiner's reduced norm is defined for the algebra; "as an order over `ℂ`" is read as
  the algebra `C` over `ℂ`.

## AI statement
Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as a
lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. Statements and proofs are
AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.ExNormsC10

open CliffordAlgebra CliffAuto.Clifford Module TensorProduct

/-- `ℂ^10`. -/
abbrev W : Type := Fin 10 → ℂ

variable (q : QuadraticForm ℂ W)

instance : FiniteDimensional ℂ (Clf q) :=
  Module.Finite.of_basis (clfBasis q (Pi.basisFun ℂ (Fin 10)))

/-- `dim_ℂ C = 2^10`. -/
theorem finrank_C : finrank ℂ (Clf q) = 2 ^ 10 := by
  rw [CSA2.finrank_clf q (Pi.basisFun ℂ (Fin 10)), Fintype.card_fin]

/-- `C` is central simple over `ℂ`. -/
theorem isCentralSimple_C (hq : q.Nondegenerate) :
    Algebra.IsCentral ℂ (Clf q) ∧ IsSimpleRing (Clf q) :=
  L1740.isCentralSimple q (Pi.basisFun ℂ (Fin 10)) two_ne_zero hq (by decide)

theorem eq_32_of_sq {d : ℕ} (h : d * d = 2 ^ 10) : d = 32 := by
  have : d ≤ 32 := by nlinarith
  interval_cases d <;> omega

/-- **`C = Clf(ℂ^10, q) ≃ ℂ^{2^5 × 2^5}`.** -/
theorem exists_matrixEquiv (hq : q.Nondegenerate) :
    Nonempty (Clf q ≃ₐ[ℂ] Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) ℂ) := by
  have := (isCentralSimple_C q hq).2
  obtain ⟨d, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ (Clf q)
  have hd : d = 32 := by
    have h := e.toLinearEquiv.finrank_eq
    rw [finrank_C] at h
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
    exact eq_32_of_sq h.symm
  subst hd
  exact ⟨e⟩

/-- **`nrd(a) = a^2`** (`nrd(x) = x x̄`). -/
theorem nrd_scalar (a : ℂ) :
    nrd q (algebraMap ℂ (Clf q) a) = algebraMap ℂ (Clf q) (a ^ 2) := by
  rw [nrd, bar_algebraMap, ← map_mul, sq]

/-- **`N(a) = a^{2^10}`** (`N` the norm of `C/ℂ`). -/
theorem norm_scalar (a : ℂ) : Algebra.norm ℂ (algebraMap ℂ (Clf q) a) = a ^ (2 ^ 10) := by
  rw [Algebra.norm_algebraMap, finrank_C]

/-- **`Nrd(a) = a^{2^5}`**: for every splitting `e : ℂ ⊗_ℂ C ≃ M_d(ℂ)`, `d = 2^5` and the reduced
norm `det(e(1 ⊗ a))` of the scalar `a` is `a^{2^5}`. -/
theorem Nrd_scalar {d : ℕ} (e : ℂ ⊗[ℂ] Clf q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) (a : ℂ) :
    d = 2 ^ 5 ∧ L1740.nrdSplit e (algebraMap ℂ (Clf q) a) = a ^ (2 ^ 5) := by
  have hd : d = 2 ^ 5 := by
    have h := L1740.finrank_eq_sq e
    rw [finrank_C] at h
    exact eq_32_of_sq (by rw [← sq]; exact h.symm)
  refine ⟨hd, ?_⟩
  have h1 : (1 : ℂ) ⊗ₜ[ℂ] algebraMap ℂ (Clf q) a = a • (1 : ℂ ⊗[ℂ] Clf q) := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]
  rw [L1740.nrdSplit, h1, map_smul, map_one, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, hd]

/-- A splitting `ℂ ⊗_ℂ C ≃ M_{2^5}(ℂ)` exists, so `Nrd` is defined. -/
theorem exists_splitting (hq : q.Nondegenerate) :
    Nonempty (ℂ ⊗[ℂ] Clf q ≃ₐ[ℂ] Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) ℂ) := by
  obtain ⟨e⟩ := exists_matrixEquiv q hq
  exact ⟨(Algebra.TensorProduct.lid ℂ (Clf q)).trans e⟩

/-- **Example L1541-1547**, bundled. -/
theorem exNormsC10 (hq : q.Nondegenerate) :
    Nonempty (Clf q ≃ₐ[ℂ] Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) ℂ) ∧
    Nonempty (ℂ ⊗[ℂ] Clf q ≃ₐ[ℂ] Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) ℂ) ∧
    ∀ a : ℂ, nrd q (algebraMap ℂ (Clf q) a) = algebraMap ℂ (Clf q) (a ^ 2) ∧
      Algebra.norm ℂ (algebraMap ℂ (Clf q) a) = a ^ (2 ^ 10) ∧
      ∀ {d : ℕ} (e : ℂ ⊗[ℂ] Clf q ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ),
        d = 2 ^ 5 ∧ L1740.nrdSplit e (algebraMap ℂ (Clf q) a) = a ^ (2 ^ 5) :=
  ⟨exists_matrixEquiv q hq, exists_splitting q hq,
    fun a => ⟨nrd_scalar q a, norm_scalar q a, fun e => Nrd_scalar q e a⟩⟩

end CliffAuto.Clifford.ExNormsC10
