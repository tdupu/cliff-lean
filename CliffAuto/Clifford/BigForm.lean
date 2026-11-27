import CliffAuto.Orders.NoZeroDivisors
import CliffAuto.Clifford.SameNorms
import CliffAuto.Clifford.Generation
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# `prop:big-form-02`: the big form, strong anisotropy and the algebra norm

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `prop:big-form-02`
(L1671-1684), with item 2 as revised by J E7.1 (orthogonal basis with `q(γ_i) > 0`) and item 4 as
revised by J E13.1 (`N(a) = nrd(a)^{2^{n-1}}` on the whole Clifford monoid, `q_K` nondegenerate).

Main declarations (one per item, plus a bundle):
* `item1`: if `nrd(a) ∈ R` then `nrd(a) = q̂(a)`.
* `item2`: an orthogonal basis with `q(γ_i) > 0` over an ordered ring makes `(W,q)` strongly
  anisotropic.
* `item3`: if `(W,q)` is strongly anisotropic then `nrd(a) = 0 ↔ a = 0`.
* `item4`: `N(a) = det(x ↦ a x) = nrd(a)^{2^{n-1}}` for `a` in the Clifford monoid, when `q_K`
  is nondegenerate.
* `prop_big_form_02`: the four items together.

## Conventions

* The paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)` (`Clf q`).
* The big form `q̂(a)` is `bigForm q ρ a = ρ(a ā)` (`CliffAuto/Orders/NoZeroDivisors.lean`)
  for an `R`-linear scalar part `ρ`. In the bundle, `ρ = rho q b`, the `∅`-coordinate in the
  basis `clfBasis q b` (`CharPolyVec.lean`). When `b` is orthogonal this basis IS the paper's
  `γ_S` (`clfBasis_eq_gammaS`), so `bigForm q (rho q b)` is literally the paper's `q̂`; this is
  the situation of item 2. For a non-orthogonal `b`, `clfBasis q b` and `γ_S` may have
  different `∅`-coordinates; items 1 and 3 are therefore proved for EVERY linear `ρ` with
  `ρ(1) = 1` (resp. every `ρ`), which covers the paper's `γ_∅`-coordinate as well.
* `q_K` is `qK q b K`, the base change to `K ⊗[R] W` of the bilinear lift `q.toBilin b` of `q`.
  Mathlib's `QuadraticForm.baseChange` needs `Invertible (2 : R)`, which fails e.g. for `R = ℤ`;
  it is the unique quadratic form with `q_K(1 ⊗ w) = q(w)` (`qK_tmul_one`,
  `_root_.baseChange_ext`) and equals `QuadraticForm.baseChange K q` whenever `2` is
  invertible (`qK_eq_baseChange`), so this is the paper's `q_K`.

## Proof of item 4

The paper's proof is followed: the case `nrd(a) = 0` uses that `a ā = 0` with `ā ≠ 0` (or
`a = 0`) makes `x ↦ a x` non-injective. If `r = nrd(a) ≠ 0`, the image `φ(a)` in
`Clf(q_K)` is in the Clifford group, hence (`Generation.generated_by_clifford_vectors`) a
product of invertible Clifford vectors and their inverses. Both `N` and `nrd` are multiplicative,
and `N(v) = nrd(v)^{2^{n-1}}` for Clifford vectors (`char_poly_vec` for `v ∉ K`; directly for
`v ∈ K`). Finally, `φ` carries the `R`-basis `clfBasis q b` to a `K`-basis of `Clf(q_K)`
(`basisK`: it spans, and has `2^n = dim_K Clf(q_K)` elements), so `N_K(φ a)` is the image of
`N_R(a)` (`det_mulLeft_φ`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford.BigForm

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders Module

section Items123

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-- `prop:big-form-02`(1) (L1678): "If `nrd(a) ∈ R` then `nrd(a) = q̂(a)`."

Divergence: `q̂` is `bigForm q ρ` for any `R`-linear `ρ` with `ρ(1) = 1` (a generalization
covering the paper's `γ_∅`-coordinate); no hypothesis on `R` or `W` is needed. -/
theorem item1 (ρ : Clf q →ₗ[R] R) (hρ : ρ 1 = 1) {a : Clf q} (ha : IsScalar q (nrd q a)) :
    nrd q a = algebraMap R (Clf q) (bigForm q ρ a) := by
  obtain ⟨r, hr⟩ := ha
  rw [bigForm_apply]
  change nrd q a = algebraMap R (Clf q) (ρ (nrd q a))
  rw [hr]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul, mul_one]

/-- `prop:big-form-02`(3) (L1680): "If `(W,q)` is strongly anisotropic then `nrd(a) = 0` if
and only if `a = 0`."

Divergence: strong anisotropy is taken for the big form of an arbitrary linear `ρ`
(a generalization); no hypothesis on `R` or `W` is needed. -/
theorem item3 (ρ : Clf q →ₗ[R] R) (hq : IsStronglyAnisotropic q ρ) {a : Clf q} :
    nrd q a = 0 ↔ a = 0 := by
  refine ⟨fun h => hq a ?_, fun h => by simp [h, nrd]⟩
  rw [bigForm_apply]
  change ρ (nrd q a) = 0
  rw [h, map_zero]

end Items123

section Item2

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable {q : QuadraticForm R W} {n : ℕ} {b : Basis (Fin n) R W}

/-- For an orthogonal basis, `q̂(a) = ∑_S a_S² ∏_{i ∈ S} q(γ_i)` (proof of item 2). -/
theorem bigForm_rho_eq_sum [IsDomain R] (h2 : (2 : R) ≠ 0) (hb : IsOrthoBasis q b)
    (a : Clf q) :
    bigForm q (rho q b) a = ∑ s, (clfBasis q b).repr a s ^ 2 * ∏ i ∈ s, q (b i) := by
  classical
  rw [bigForm_apply]
  conv_lhs => rw [← (clfBasis q b).sum_repr a]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    smul_eq_mul, clfBasis_eq_gammaS hb]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [gammaS_mul_bar_self, rho_algebraMap]; ring
  · intro t _ hts
    rw [rho_gammaS_mul_bar_of_ne h2 hb hts, mul_zero]
  · simp

/-- `prop:big-form-02`(2) (L1679), as revised by J E7.1: "If `R ⊆ ℝ` and the basis
`γ_1, …, γ_n` of `W` used to define `q̂` is orthogonal, with `q(γ_i) > 0` for all `i`, then
`(W,q)` is strongly anisotropic."

Divergences: `R ⊆ ℝ` is generalized to an ordered commutative ring
(`[LinearOrder R] [IsStrictOrderedRing R]`; every subring of `ℝ` is one). "Orthogonal" is
`IsOrthoBasis q b` (the polar form vanishes on distinct basis vectors), and `q̂` is
`bigForm q (rho q b)`, which for orthogonal `b` is the paper's `γ_∅`-coordinate of `a ā`
(`clfBasis_eq_gammaS`). -/
theorem item2 [LinearOrder R] [IsStrictOrderedRing R] (hb : IsOrthoBasis q b)
    (hpos : ∀ i, 0 < q (b i)) : IsStronglyAnisotropic q (rho q b) := by
  intro a ha
  rw [bigForm_rho_eq_sum two_ne_zero hb] at ha
  have hP : ∀ s : Finset (Fin n), 0 < ∏ i ∈ s, q (b i) :=
    fun s => Finset.prod_pos fun i _ => hpos i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => mul_nonneg (sq_nonneg _) (hP s).le)).1 ha
  refine (clfBasis q b).repr.injective (Finsupp.ext fun s => ?_)
  have := hz s (Finset.mem_univ s)
  rw [mul_eq_zero, or_iff_left (hP s).ne', sq_eq_zero_iff] at this
  simpa using this

end Item2


section BaseChange

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W) {n : ℕ} (b : Basis (Fin n) R W)
variable (K : Type*) [Field K] [Algebra R K]

open TensorProduct

/-- The base change `q_K` of `q` to `K`, on `K ⊗[R] W`: the quadratic form of the base change
of the bilinear lift `q.toBilin b` of `q`. -/
noncomputable def qK : QuadraticForm K (K ⊗[R] W) :=
  (LinearMap.BilinForm.baseChange K (q.toBilin b)).toQuadraticMap

theorem qK_tmul_one (w : W) : qK q b K (1 ⊗ₜ w) = algebraMap R K (q w) := by
  rw [qK, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.baseChange_tmul,
    mul_one, Algebra.smul_def, mul_one]
  congr 1
  exact congrArg (fun Q : QuadraticForm R W => Q w) (QuadraticMap.toQuadraticMap_toBilin q b)

/-- Fidelity check: when `2` is invertible in `R`, `qK q b K` is Mathlib's
`QuadraticForm.baseChange K q`. (In general it is the unique quadratic form on `K ⊗[R] W` with
`q_K(1 ⊗ w) = q(w)`, by `_root_.baseChange_ext` and `qK_tmul_one`.) -/
theorem qK_eq_baseChange [Invertible (2 : R)] : qK q b K = q.baseChange K := by
  apply _root_.baseChange_ext
  intro w
  rw [qK_tmul_one, QuadraticForm.baseChange_tmul]
  simp [Algebra.smul_def]

/-- The base-change map `Clf(W,q) → Clf(K ⊗ W, q_K)`. -/
noncomputable def φ : Clf q →ₐ[R] Clf (qK q b K) :=
  CliffordAlgebra.lift (-q)
    ⟨((clfι (qK q b K)).restrictScalars R) ∘ₗ (TensorProduct.mk R K W 1), fun w => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
        TensorProduct.mk_apply]
      rw [clfι_sq, qK_tmul_one, neg_apply, map_neg,
        IsScalarTower.algebraMap_apply R K (Clf (qK q b K))]⟩

theorem φ_ι (w : W) : φ q b K (clfι q w) = clfι (qK q b K) (1 ⊗ₜ w) := by
  simp [φ]

theorem φ_algebraMap (r : R) :
    φ q b K (algebraMap R (Clf q) r) = algebraMap K (Clf (qK q b K)) (algebraMap R K r) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R K (Clf (qK q b K))]

theorem φ_involute (x : Clf q) : φ q b K (involute x) = involute (φ q b K x) := by
  have : (φ q b K).comp involute =
      ((involute : Clf (qK q b K) →ₐ[K] Clf (qK q b K)).restrictScalars R).comp (φ q b K) := by
    apply CliffordAlgebra.hom_ext
    ext w
    simp [φ_ι]
  exact congr($this x)

theorem φ_reverse (x : Clf q) : φ q b K (reverse x) = reverse (φ q b K x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [reverse.commutes, φ_algebraMap, reverse.commutes]
  | ι w => rw [reverse_ι, φ_ι, reverse_ι]
  | mul x y hx hy => rw [reverse.map_mul, map_mul, map_mul, reverse.map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem φ_bar (x : Clf q) : φ q b K (bar q x) = bar (qK q b K) (φ q b K x) := by
  rw [bar_apply, bar_apply, φ_involute, φ_reverse]

theorem φ_transpose (x : Clf q) :
    φ q b K (transpose q x) = transpose (qK q b K) (φ q b K x) := φ_reverse q b K x

theorem φ_nrd (x : Clf q) : φ q b K (nrd q x) = nrd (qK q b K) (φ q b K x) := by
  rw [nrd, nrd, map_mul, φ_bar]

theorem φ_mem_Vec {x : Clf q} (hx : x ∈ Vec q) : φ q b K x ∈ Vec (qK q b K) := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q x).1 hx
  rw [map_add, φ_algebraMap, φ_ι]
  exact (mem_Vec_iff _ _).2 ⟨_, _, rfl⟩

theorem clfι_tmul (k : K) (w : W) :
    clfι (qK q b K) (k ⊗ₜ w) = k • φ q b K (clfι q w) := by
  rw [φ_ι, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem finrank_clf_qK : finrank K (Clf (qK q b K)) = 2 ^ n := by
  rw [finrank_eq_card_basis (clfBasis (qK q b K) (b.baseChange K)), Fintype.card_finset,
    Fintype.card_fin]

theorem top_le_span_φ :
    (⊤ : Submodule K (Clf (qK q b K))) ≤
      Submodule.span K (Set.range (φ q b K ∘ clfBasis q b)) := by
  set S := Submodule.span K (Set.range (φ q b K ∘ clfBasis q b))
  have hφ : ∀ x : Clf q, φ q b K x ∈ S := by
    intro x
    rw [← (clfBasis q b).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : Algebra.adjoin K (Set.range (φ q b K)) = ⊤ := by
    rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul k w =>
      rw [clfι_tmul]
      exact Subalgebra.smul_mem _
        (Algebra.subset_adjoin (Set.mem_range_self (f := φ q b K) (clfι q w))) k
    | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  have hspan : (⊤ : Submodule K (Clf (qK q b K))) ≤ Submodule.span K (Set.range (φ q b K)) := by
    rw [← Algebra.top_toSubmodule, ← hadj, Algebra.adjoin_eq_span]
    refine Submodule.span_le.2 ?_
    intro y hy
    refine Submodule.subset_span ?_
    have : Set.range (φ q b K) = ((φ q b K).range.toSubmonoid : Set (Clf (qK q b K))) := by
      ext; simp
    rw [this, Submonoid.closure_eq] at hy
    exact hy
  exact hspan.trans (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hφ x))

/-- The `K`-basis `φ(γ_S)` of `Clf(q_K)`. -/
noncomputable def basisK : Basis (Finset (Fin n)) K (Clf (qK q b K)) :=
  basisOfTopLeSpanOfCardEqFinrank (φ q b K ∘ clfBasis q b) (top_le_span_φ q b K)
    (by rw [finrank_clf_qK, Fintype.card_finset, Fintype.card_fin])

theorem basisK_apply (s : Finset (Fin n)) : basisK q b K s = φ q b K (clfBasis q b s) := by
  rw [basisK, coe_basisOfTopLeSpanOfCardEqFinrank]; rfl

theorem basisK_repr_φ (x : Clf q) (s : Finset (Fin n)) :
    (basisK q b K).repr (φ q b K x) s = algebraMap R K ((clfBasis q b).repr x s) := by
  conv_lhs => rw [← (clfBasis q b).sum_repr x]
  have h : ∀ t, φ q b K ((clfBasis q b).repr x t • clfBasis q b t) =
      algebraMap R K ((clfBasis q b).repr x t) • basisK q b K t := fun t => by
    rw [map_smul, basisK_apply, algebraMap_smul]
  rw [map_sum, Finset.sum_congr rfl fun t _ => h t, (basisK q b K).repr_sum_self]

theorem det_mulLeft_φ (a : Clf q) :
    LinearMap.det (LinearMap.mulLeft K (φ q b K a)) =
      algebraMap R K (LinearMap.det (LinearMap.mulLeft R a)) := by
  rw [← LinearMap.det_toMatrix (basisK q b K), ← LinearMap.det_toMatrix (clfBasis q b),
    RingHom.map_det]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, basisK_apply, ← map_mul,
    basisK_repr_φ, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
    LinearMap.mulLeft_apply]

end BaseChange

section FieldSide

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) {n : ℕ} (bV : Basis (Fin n) K V)

include bV in
theorem finrank_clf : finrank K (Clf Q) = 2 ^ n := by
  rw [finrank_eq_card_basis (clfBasis Q bV), Fintype.card_finset, Fintype.card_fin]

include bV in
theorem det_mulLeft_vec (hn : 0 < n) {v : Clf Q} (hv : v ∈ Vec Q) {s : K}
    (hs : nrd Q v = algebraMap K (Clf Q) s) :
    LinearMap.det (LinearMap.mulLeft K v) = s ^ (2 ^ (n - 1)) := by
  have : FiniteDimensional K V := Module.Finite.of_basis bV
  have hinj := algebraMap_injective_of_basis Q bV
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_cases hvR : IsScalar Q v
  · obtain ⟨c, rfl⟩ := hvR
    have hsc : s = c ^ 2 := by
      apply hinj
      rw [← hs, nrd, bar_algebraMap, ← map_mul, sq]
    have hL : LinearMap.mulLeft K (algebraMap K (Clf Q) c) = c • LinearMap.id := by
      ext x; simp [Algebra.smul_def]
    rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_clf Q bV, hsc, ← pow_mul,
      h2n]
  · obtain ⟨r, w, rfl⟩ := (mem_Vec_iff Q v).1 hv
    obtain ⟨hL, -⟩ := char_poly_vec Q bV hv hvR (trd_vec Q r w) hs
    rw [LinearMap.det_eq_sign_charpoly_coeff, hL, finrank_clf Q bV, h2n, pow_mul,
      neg_one_sq, one_pow, one_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp

include bV in
theorem exists_det_of_mem_closure (hn : 0 < n) [Invertible (2 : K)] {u : (Clf Q)ˣ}
    (hu : u ∈ Subgroup.closure (Generation.vecUnits Q)) :
    ∃ s : K, nrd Q u = algebraMap K (Clf Q) s ∧
      LinearMap.det (LinearMap.mulLeft K (u : Clf Q)) = s ^ (2 ^ (n - 1)) := by
  have hvec : ∀ x : (Clf Q)ˣ, x ∈ Generation.vecUnits Q → ∃ s : K,
      nrd Q x = algebraMap K (Clf Q) s ∧
        LinearMap.det (LinearMap.mulLeft K (x : Clf Q)) = s ^ (2 ^ (n - 1)) := by
    intro x hx
    obtain ⟨⟨s, hs⟩, -⟩ := Generation.para_mem_cliffordMonoid Q hx
    exact ⟨s, hs, det_mulLeft_vec Q bV hn hx hs⟩
  induction hu using Subgroup.closure_induction'' with
  | mem x hx => exact hvec x hx
  | inv_mem x hx => exact hvec _ (Generation.inv_mem_vecUnits Q hx)
  | one =>
    refine ⟨1, by simp [nrd, bar_one], ?_⟩
    rw [Units.val_one, LinearMap.mulLeft_one, LinearMap.det_id, one_pow]
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hds⟩ := hx
    obtain ⟨t, ht, hdt⟩ := hy
    refine ⟨t * s, ?_, ?_⟩
    · rw [Units.val_mul, nrd, bar_mul, map_mul]
      calc (x : Clf Q) * y * (bar Q y * bar Q x) = x * nrd Q y * bar Q x := by
            simp only [nrd, mul_assoc]
        _ = algebraMap K (Clf Q) t * nrd Q x := by
            rw [ht, ← Algebra.commutes, mul_assoc]; rfl
        _ = _ := by rw [hs]
    · rw [Units.val_mul, LinearMap.mulLeft_mul, LinearMap.det_comp, hds, hdt, mul_pow,
        mul_comm]

include bV in
theorem det_mulLeft_of_mem_cliffordGroup (hn : 0 < n) (h2 : (2 : K) ≠ 0)
    (hQ : Q.Nondegenerate) {x : Clf Q} (hx : x ∈ cliffordGroup Q) {s : K}
    (hs : nrd Q x = algebraMap K (Clf Q) s) :
    LinearMap.det (LinearMap.mulLeft K x) = s ^ (2 ^ (n - 1)) := by
  have : FiniteDimensional K V := Module.Finite.of_basis bV
  let _ := invertibleOfNonzero h2
  obtain ⟨u, rfl⟩ := (Submonoid.mem_inf.1 hx).2
  have hu : u ∈ Subgroup.closure (Generation.vecUnits Q) :=
    (Set.ext_iff.1 (Generation.generated_by_clifford_vectors Q h2 hQ) u).1 hx
  obtain ⟨t, ht, hdt⟩ := exists_det_of_mem_closure Q bV hn hu
  rw [hdt, algebraMap_injective_of_basis Q bV (ht.symm.trans hs)]

end FieldSide

section Item4

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W) {n : ℕ} (b : Basis (Fin n) R W)
variable (K : Type*) [Field K] [Algebra R K]

open TensorProduct

theorem φ_mem_cliffordMonoid {a : Clf q} (ha : a ∈ cliffordMonoid q) :
    φ q b K a ∈ cliffordMonoid (qK q b K) := by
  obtain ⟨⟨r, hr⟩, hvec⟩ := ha
  refine ⟨⟨algebraMap R K r, by rw [← φ_nrd, hr, φ_algebraMap]⟩, ?_⟩
  let ψ : Clf (qK q b K) →ₗ[K] Clf (qK q b K) :=
    LinearMap.mulLeft K (φ q b K a) ∘ₗ LinearMap.mulRight K (φ q b K (transpose q a))
  have hψ : ∀ v, ψ v = φ q b K a * v * transpose (qK q b K) (φ q b K a) := fun v => by
    simp [ψ, φ_transpose, mul_assoc]
  have hψφ : ∀ x ∈ Vec q, ψ (φ q b K x) ∈ Vec (qK q b K) := fun x hx => by
    rw [hψ, ← φ_transpose, ← map_mul, ← map_mul]
    exact φ_mem_Vec q b K (hvec x hx)
  have hle : Vec (qK q b K) ≤ (Vec (qK q b K)).comap ψ := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨x, rfl⟩)
    · have := hψφ 1 (Submodule.subset_span (Set.mem_insert _ _))
      rwa [map_one] at this
    · induction x using TensorProduct.inductionOn with
      | tmul k w =>
        show ψ (clfι (qK q b K) (k ⊗ₜ w)) ∈ Vec (qK q b K)
        rw [clfι_tmul, map_smul]
        exact Submodule.smul_mem _ _ (hψφ _ (clfι_mem_Vec q w))
      | add x y hx hy =>
        rw [map_add]
        exact ((Vec (qK q b K)).comap ψ).add_mem hx hy
  intro v hv
  rw [← hψ]
  exact hle hv

/-- `prop:big-form-02`(4) (L1681-1682), as revised by J E13.1: "If `N` is the algebra norm
defined by `N(a) = det(x ↦ ax)` on `Clf(q)` and `q_K` is nondegenerate, we have
`N(a) = nrd(a)^{2^{n-1}}` if `a` is in the Clifford monoid."

Setting (L1672-1676): `R` an integral domain with fraction field `K`, not of characteristic 2
(`(2 : R) ≠ 0`), `W` free of rank `n` (basis `b : Basis (Fin n) R W`).

Divergences:
* Added `0 < n`: for `n = 0` the exponent `2^{n-1}` is not an integer (and with Lean's
  truncated subtraction the statement `N(a) = nrd(a)` would be false: `N(a) = a`,
  `nrd(a) = a²`).
* `nrd(a) ∈ R` is given by the hypothesis `nrd q a = algebraMap R _ r` (it holds for some `r`
  because `a` is in the monoid); the conclusion is `det = r^{2^{n-1}}`.
* `q_K` is `qK q b K` (see the module docstring). -/
theorem item4 [IsDomain R] [IsFractionRing R K] (h2 : (2 : R) ≠ 0) (hn : 0 < n)
    (hqK : (qK q b K).Nondegenerate) {a : Clf q} (ha : a ∈ cliffordMonoid q) {r : R}
    (hr : nrd q a = algebraMap R (Clf q) r) :
    LinearMap.det (LinearMap.mulLeft R a) = r ^ (2 ^ (n - 1)) := by
  have hinjK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  by_cases hr0 : r = 0
  · subst hr0
    rw [zero_pow (pow_ne_zero _ two_ne_zero)]
    have hinj := algebraMap_injective_of_basis q b
    have : Nontrivial (Clf q) := hinj.nontrivial
    obtain ⟨y, hy0, hy⟩ : ∃ y : Clf q, y ≠ 0 ∧ a * y = 0 := by
      by_cases ha0 : a = 0
      · exact ⟨1, one_ne_zero, by rw [ha0, zero_mul]⟩
      · refine ⟨bar q a, fun h => ha0 ?_, ?_⟩
        · rw [← bar_bar q a, h, map_zero]
        · change nrd q a = 0; rw [hr, map_zero]
    by_contra hdet
    let e := clfBasis q b
    have hinjM := Matrix.mulVec_injective_of_det_ne_zero
      (M := LinearMap.toMatrix e e (LinearMap.mulLeft R a))
      (by rwa [LinearMap.det_toMatrix])
    have h1 : (LinearMap.toMatrix e e (LinearMap.mulLeft R a)).mulVec (e.repr y) =
        (LinearMap.toMatrix e e (LinearMap.mulLeft R a)).mulVec (e.repr 0) := by
      rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr]
      simp [hy]
    have h2' : e.repr y = e.repr 0 := by
      ext i
      exact congrFun (hinjM h1) i
    exact hy0 (by simpa using e.repr.injective h2')
  · have h2K : (2 : K) ≠ 0 := by
      intro h; apply h2; apply hinjK; rw [map_ofNat, h, map_zero]
    have hrK : algebraMap R K r ≠ 0 := fun h => hr0 (hinjK (by rw [h, map_zero]))
    set bK := b.baseChange K
    have : Module.Free K (K ⊗[R] W) := Module.Free.of_basis bK
    have : Module.Finite K (K ⊗[R] W) := Module.Finite.of_basis bK
    have hnrd : nrd (qK q b K) (φ q b K a) =
        algebraMap K (Clf (qK q b K)) (algebraMap R K r) := by
      rw [← φ_nrd, hr, φ_algebraMap]
    have hunit : IsUnit (φ q b K a) := by
      have h1 : φ q b K a * ((algebraMap R K r)⁻¹ • bar (qK q b K) (φ q b K a)) = 1 := by
        rw [mul_smul_comm]
        change (algebraMap R K r)⁻¹ • nrd (qK q b K) (φ q b K a) = 1
        rw [hnrd, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hrK, map_one]
      exact ⟨⟨_, _, h1, mul_eq_one_symm_of_finite (R := K) h1⟩, rfl⟩
    have hgrp : φ q b K a ∈ cliffordGroup (qK q b K) :=
      Submonoid.mem_inf.2 ⟨φ_mem_cliffordMonoid q b K ha, hunit⟩
    have key := det_mulLeft_of_mem_cliffordGroup (qK q b K) bK hn h2K hqK hgrp hnrd
    rw [det_mulLeft_φ, ← map_pow] at key
    exact hinjK key

end Item4

section Bundled

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W) {n : ℕ} (b : Basis (Fin n) R W)
variable (K : Type*) [Field K] [Algebra R K]

/-- `prop:big-form-02` (`cliff-revised-revision-01-auto.tex`, L1671-1684), all four items,
with item 2 revised by J E7.1 and item 4 by J E13.1:

"Let `R` be an integral domain with fraction field `K` and let `W` be a free `R`-module of rank
`n`. Suppose `R` does not have characteristic 2. Let `(W,q)` be a quadratic space. Let
`a ∈ Clf(W,q)`.
1. If `nrd(a) ∈ R` then `nrd(a) = q̂(a)`.
2. If `R ⊆ ℝ` and the basis `γ_1,…,γ_n` of `W` used to define `q̂` is orthogonal, with
   `q(γ_i) > 0` for all `i`, then `(W,q)` is strongly anisotropic.
3. If `(W,q)` is strongly anisotropic then `nrd(a) = 0` if and only if `a = 0`.
4. If `N` is the algebra norm defined by `N(a) = det(x ↦ ax)` on `Clf(q)` and `q_K` is
   nondegenerate, we have `N(a) = nrd(a)^{2^{n-1}}` if `a` is in the Clifford monoid."

Divergences (details at `item1`–`item4`):
* `q̂ = bigForm q (rho q b)`, the `∅`-coordinate of `a ā` in `clfBasis q b`; it is the paper's
  `q̂` when `b` is orthogonal (`clfBasis_eq_gammaS`). `item1` and `item3` hold for every
  scalar part `ρ`, so they also cover the paper's `q̂` for non-orthogonal `b`.
* Item 2: `R ⊆ ℝ` generalized to an ordered ring, passed as instance arguments of the
  conjunct.
* Item 4: added `0 < n`; `q_K = qK q b K`. -/
theorem prop_big_form_02 [IsDomain R] [IsFractionRing R K] (h2 : (2 : R) ≠ 0) :
    (∀ a : Clf q, IsScalar q (nrd q a) → nrd q a = algebraMap R (Clf q) (bigForm q (rho q b) a)) ∧
    (∀ [LinearOrder R] [IsStrictOrderedRing R], IsOrthoBasis q b → (∀ i, 0 < q (b i)) →
      IsStronglyAnisotropic q (rho q b)) ∧
    (IsStronglyAnisotropic q (rho q b) → ∀ a : Clf q, nrd q a = 0 ↔ a = 0) ∧
    (0 < n → (qK q b K).Nondegenerate → ∀ a ∈ cliffordMonoid q, ∀ r : R,
      nrd q a = algebraMap R (Clf q) r →
        LinearMap.det (LinearMap.mulLeft R a) = r ^ (2 ^ (n - 1))) := by
  refine ⟨fun a ha => item1 q (rho q b) ?_ ha, fun hb hpos => item2 hb hpos,
    fun hq a => item3 q (rho q b) hq, fun hn hqK a ha r hr => item4 q b K h2 hn hqK ha hr⟩
  rw [← map_one (algebraMap R (Clf q)), rho_algebraMap]

end Bundled

end CliffAuto.Clifford.BigForm
