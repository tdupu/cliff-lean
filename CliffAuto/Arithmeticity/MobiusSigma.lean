import CliffAuto.Arithmeticity.ConstructPsi
import CliffAuto.Mobius.IsometriesRiemannian
import CliffAuto.Domains.L4684

/-!
# `thm:arithmeticity`: the Möbius representation `φ` and `hσ` (NIGHT-QUEUE item 78)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `thm:arithmeticity`
(theorem at line 4322):

> Let `φ : PSL_2(ℂ_n) → O_{1,n+1}(ℝ)°` be the isomorphism of groups given first by acting via
> Möbius transformations on `ℋ^{n+1}` and then by identifying orientation-preserving isometries of
> `ℋ^{n+1}` with `O_{1,n+1}(ℝ)°`. Let `q = d_1x_1² + ⋯ + d_{n-1}x_{n-1}²` be a positive definite
> quadratic form over `ℤ` […]. The group `φ(Γ)` is an arithmetic subgroup of `O_Q(ℝ)°` where
> `Q = x² - yz + q`.

and the "Transport" step of its proof (line 4333): "Let `σ = φψ⁻¹`, an automorphism of the Lie
group `O_Q(ℝ)°`. Then `σ(ψ(Γ)) = φ(Γ)`, so by Remark `rem:arithmetic-iso-invariant` it suffices
to show that `ψ(Γ)` is an arithmetic subgroup".

`ConstructPsi.thm_arithmeticity_Psi` takes a homomorphism `φ : SL_2(Clf_q(ℚ)) → O_Q(ℝ)°` and the
hypothesis `hσ : ∃ σ : O_Q(ℝ)° ≃ₜ* O_Q(ℝ)°, ∀ g, σ(ψ g) = φ g`. This file defines the Möbius
representation honestly (by its Möbius property, without reference to `ψ`), proves that `ψ` has
that property and that the property determines the homomorphism, and so discharges `hσ` with
`σ = id`.

## Main declarations

* `hypMat x = x_n⁻¹ (z, |x|²; 1, z̄) ∈ X ⊂ M_2(C_n)` for `x = z + i_n x_n ∈ ℋ^{n+1}`, and the key
  identity **`act_hypMat`**: for `g ∈ SL_2(C_n)`, `g · hypMat x · g^τ = hypMat (g(x))`, where
  `g(x) = (ax+b)(cx+d)^{-1}` (computed in `C_{n+1}`). It is the theorem at L4684
  (`L4684.act_hermX`: `g Φ^{-1}(x) g^† = k Φ^{-1}(g(x))`) with the scalar identified as
  `k = x_n / g(x)_n` (`act_hermX'`, from the preserved determinant, `L4673.act_hmat`).
* `tau e : Clf(q₁) ≃ₐ Clf(q₂)` for an isometry `e` (Mathlib's `equivOfIsometry`), commuting with
  `*`, `'` and `‾` (`tau_reverse`, `tau_involute`, `tau_bar`); `tauM_mem_glgSL2`: it maps
  `SL_2(Clf(q₁))` into `SL_2(Clf(q₂))` (via `glgGL2_iff`).
* For `q = Σ d_j x_j²` (`M = diagonal d`, `d_j > 0`): `scaleIso d hd : (ℝ^m, q) ≅ (ℝ^m, Σ x_j²)`,
  `w ↦ (√d_j w_j)`, so `tauD = tau (scaleIso d hd) : Clf_q(ℝ) ≅ C_n` sends `i_j ↦ √d_j i_j`
  (`tauD_ι`); `tauSL2 d hd : SL_2(Clf_q(ℚ)) →* SL_2(C_n)`, base change `ℚ → ℝ` followed by `tauD`.
  `det_diagonal_ne`: `det(M + Mᵀ) ≠ 0`.
* **The hyperboloid model** `hyp d hd : ℋ^{n+1} → ℝ^{n+2}` in the coordinates `(x, y, z, x_1, …,
  x_m)` of `bigU` (`hypW_eq`: `x ↦ (-x_0/t, |x|²/t, 1/t, (x_j/(√d_j t))_j)`, `t = x_n`), landing
  on the hyperboloid `Q = -1` (`hyp_quad`), and its version `hypU` on Tau Ceti's
  `UpperHalfSpace ℝⁿ` (`IsometriesRiemannian.hypHomeo`). `hyp_ext`: the image spans, so a matrix
  is determined by its values on it.
* **`rho_hypW`**, **`oMat_psiOf_hypU`**: `ψ(g) · hyp(z) = hyp(g · z)`, where `g · z` is the Möbius
  isometry `IsometriesRiemannian.sl2Hom (tauSL2 g)` of `ℋ^{n+1}`.
* **`IsMobiusRep d hd φ`**: `∀ g z, φ(g) · hyp(z) = hyp(g · z)` — `φ` acts via Möbius
  transformations on `ℋ^{n+1}`, read in `O_Q(ℝ)°` through the hyperboloid model.
  `psiOf_isMobiusRep`, `isMobiusRep_unique`, `existsUnique_isMobiusRep`, `isMobiusRep_iff`
  (`IsMobiusRep φ ↔ φ = ψ`).
* **`hσ_mobius`**: `hσ` for every Möbius representation `φ`, with `σ = id`.
* **`thm_arithmeticity_mobius`**, `arithmeticity_main_discrete_mobius`: `thm_arithmeticity_Psi`
  and `arithmeticity_main_discrete_Psi` for the Möbius `φ`, `hσ` and `hM` discharged.

## What remains (explicit hypotheses)

* `hconn : ∀ g, Ψ_ℝ(ι g) ∈ O_Q(ℝ)°` (from `ConstructPsi`; it is also what makes `ψ` a map into
  `O_Q(ℝ)°`, hence what gives existence in `existsUnique_isMobiusRep`).
* `hG : IsSemisimpleScheme (SL2C M)` and the black box `MorrisCommensurableImage`, as in
  `ConstructPsi`.
* Not used, and not proved: continuity of `IsometriesItem5.psl2EquivSO` or of its inverse. The
  route of the queue row through `psl2EquivSO` and a continuous `SO(Q')° ≃ₜ* O_Q(ℝ)°` is not
  needed, because `φ = ψ` on the nose in the coordinates of `bigU`, so `σ = id`.

## Divergences

* `q` is diagonal positive definite, `q = Σ d_j x_j²` with `d_j > 0` (`M = Matrix.diagonal d`),
  as in the statement of `thm:arithmeticity`; `m = n - 1` generators.
* The domain of `φ` is `SL_2(Clf_q(ℚ))` (as in `ConstructPsi.thm_arithmeticity_Psi`), acting on
  `ℋ^{n+1}` through `SL_2(Clf_q(ℚ)) → SL_2(Clf_q(ℝ)) ≅ SL_2(C_n)`, `i_j ↦ √d_j i_j`; the tex
  defines `φ` on `PSL_2(ℂ_n)` and applies it to the image `Γ` of `SL_2(𝒪)`. The kernel `{±1}`
  plays no role in `Γ.map φ`.
* "Identifying orientation-preserving isometries of `ℋ^{n+1}` with `O_{1,n+1}(ℝ)°`" is made
  explicit as the hyperboloid model `hyp`, written directly in the coordinates of `Q = x² - yz + q`
  (`bigU`), i.e. the standard model `ℋ^{n+1} ≅ {Q = -1, z > 0}` composed with the rescaling
  `x_j ↦ x_j/√d_j` identifying `O_{1,n+1}` with `O_Q`. The tex leaves the identification
  `O_{1,n+1}(ℝ)° ≅ O_Q(ℝ)°` implicit; any other choice differs by a continuous automorphism of
  `O_Q(ℝ)°` (`rem:arithmetic-iso-invariant`). That `hyp` is an isometry onto the sheet is not
  proved (only `hyp_quad` and spanning, `hyp_ext`).
* The Möbius action is `IsometriesRiemannian.sl2Hom` (the map `x ↦ (ax+b)(cx+d)^{-1}` as a
  Riemannian isometry of Tau Ceti's `UpperHalfSpace ℝⁿ`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 78) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.MobiusSigma

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684

/-! ### The hyperboloid matrix and the key identity over `C_n` -/

section Hyperboloid

variable {p : ℕ}

/-- `|x|² = x_n² + |z|²` for `x = z + i_n x_n ∈ V_{n+1}`. -/
noncomputable def aX (x : E (p + 1)) : ℝ := ht x ^ 2 + normSq (ι := Fin p) (zpart x)

/-- The hyperboloid point of `x ∈ ℋ^{n+1}` as an element of `X ⊂ M_2(C_n)`:
`x_n⁻¹ (z, |x|²; 1, z̄)`. -/
noncomputable def hypMat (x : E (p + 1)) : Matrix (Fin 2) (Fin 2) (C p) :=
  (ht x)⁻¹ • !![zpart x, algebraMap ℝ (C p) (aX x); 1, bar (Q p) (zpart x)]

theorem hypMat_eq (x : E (p + 1)) : hypMat x = (ht x)⁻¹ • (hermX x * swapJ (Q p)) := by
  have h00 : hermX x 0 0 = algebraMap ℝ (C p) (aX x) := rfl
  have h01 : hermX x 0 1 = zpart x := rfl
  have h10 : hermX x 1 0 = bar (Q p) (zpart x) := rfl
  have h11 : hermX x 1 1 = 1 := map_one (algebraMap ℝ (C p))
  have j00 : swapJ (Q p) 0 0 = 0 := rfl
  have j01 : swapJ (Q p) 0 1 = 1 := rfl
  have j10 : swapJ (Q p) 1 0 = 1 := rfl
  have j11 : swapJ (Q p) 1 1 = 0 := rfl
  rw [hypMat]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [h00, h01, h10, h11, j00, j01, j10, j11])

theorem swapJ_dagger_swapJ (g : Matrix (Fin 2) (Fin 2) (C p)) :
    swapJ (Q p) * dagger (Q p) g * swapJ (Q p) = matTau (Q p) g := by
  rw [dagger_eq, ← mul_assoc, ← mul_assoc, swapJ_mul_swapJ, one_mul, mul_assoc, swapJ_mul_swapJ,
    mul_one]

/-- `act_hermX` with the scalar identified: `k = x_n / g(x)_n`. -/
theorem act_hermX' {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgSL2 (Q p)) (x : E (p + 1))
    (hx : 0 < ht x) :
    ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧ 0 < ht y ∧
      g * hermX x * dagger (Q p) g = (ht x / ht y) • hermX y := by
  obtain ⟨y, hy, hyp, k, hk, hgk⟩ := act_hermX hg x hx
  refine ⟨y, hy, hyp, ?_⟩
  have hgk0 := hgk
  obtain ⟨v, s, P, hP, he, hdet⟩ := act_hmat (Q p) hg (aX x) 1 (zpart_mem x)
  have hXe : ∀ z : E (p + 1), hermX z = hmat (Q p) (aX z) (zpart z) 1 := fun _ => rfl
  rw [hXe, he, hXe, ← smul_hmat, mul_one] at hgk
  have e00 := congrFun (congrFun hgk 0) 0
  have e01 := congrFun (congrFun hgk 0) 1
  have e11 := congrFun (congrFun hgk 1) 1
  simp only [hmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01 e11
  have hs : s = k := algebraMap_inj' (ι := Fin p) e11
  have hv : v = k * aX y := algebraMap_inj' (ι := Fin p) e00
  have hzz : ∀ z : E (p + 1), zpart z * bar (Q p) (zpart z) =
      algebraMap ℝ (C p) (normSq (ι := Fin p) (zpart z)) := fun z =>
    nrd_eq_normSq (ι := Fin p) (isScalar_nrd_of_mem_Vec (ι := Fin p) (zpart_mem z))
  have hPP : P * bar (Q p) P = algebraMap ℝ (C p) (k ^ 2 * normSq (ι := Fin p) (zpart y)) := by
    rw [e01, map_smul, smul_mul_smul_comm, hzz, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul, pow_two]
  rw [hPP, hzz, ← map_sub, ← map_sub] at hdet
  have hd := algebraMap_inj' (ι := Fin p) hdet
  rw [hv, hs] at hd
  simp only [aX] at hd
  have hsq : (k * ht y) ^ 2 = ht x ^ 2 := by nlinarith [hd]
  have hky : k * ht y = ht x := by
    have h1 : 0 ≤ k * ht y := (mul_pos hk hyp).le
    nlinarith [sq_nonneg (k * ht y - ht x), sq_nonneg (k * ht y + ht x), hsq, hx]
  rw [hgk0, ← hky, mul_div_assoc, div_self hyp.ne', mul_one]

/-- **The key identity**: for `g ∈ SL_2(C_n)` and `x ∈ ℋ^{n+1}`, `g(x) ∈ ℋ^{n+1}` and
`g · H(x) · g^τ = H(g(x))`, `H` the hyperboloid matrix. -/
theorem act_hypMat {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgSL2 (Q p)) (x : E (p + 1))
    (hx : 0 < ht x) :
    ∃ y : E (p + 1), vec (p + 1) y = gmap (g.map (incl p 1)) x ∧ 0 < ht y ∧
      g * hypMat x * matTau (Q p) g = hypMat y := by
  obtain ⟨y, hy, hyp, h⟩ := act_hermX' hg x hx
  refine ⟨y, hy, hyp, ?_⟩
  rw [hypMat_eq, hypMat_eq, ← swapJ_dagger_swapJ, Matrix.mul_smul, Matrix.smul_mul]
  have : g * (hermX x * swapJ (Q p)) * (swapJ (Q p) * dagger (Q p) g * swapJ (Q p)) =
      g * hermX x * dagger (Q p) g * swapJ (Q p) := by
    simp only [← mul_assoc]
    rw [mul_assoc (g * hermX x) (swapJ (Q p)) (swapJ (Q p)), swapJ_mul_swapJ, mul_one]
  rw [this, h, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp

end Hyperboloid

/-! ### Transport along an isometry of the underlying forms -/

section Transport

variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
  {q₁ : QuadraticForm ℝ W₁} {q₂ : QuadraticForm ℝ W₂} (e : (-q₁).IsometryEquiv (-q₂))

/-- The algebra isomorphism `Clf(q₁) ≅ Clf(q₂)` induced by an isometry `(W₁, q₁) ≅ (W₂, q₂)`. -/
noncomputable def tau : Clf q₁ ≃ₐ[ℝ] Clf q₂ := CliffordAlgebra.equivOfIsometry e

theorem tau_symm : (tau e).symm = tau e.symm := rfl

theorem tau_ι (w : W₁) : tau e (clfι q₁ w) = clfι q₂ (e w) := by
  simp [tau, clfι]

theorem tau_reverse (y : Clf q₁) : tau e (reverse y) = reverse (tau e y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι w => rw [reverse_ι, ← clfι, tau_ι, clfι, reverse_ι]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [reverse.map_mul, map_mul, hx, hy]

theorem tau_involute (y : Clf q₁) : tau e (involute y) = involute (tau e y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι w => rw [involute_ι, map_neg, ← clfι, tau_ι, clfι, involute_ι]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

theorem tau_bar (y : Clf q₁) : tau e (bar q₁ y) = bar q₂ (tau e y) := by
  rw [bar_apply, bar_apply, tau_involute, tau_reverse]

theorem tau_mem_Vec {y : Clf q₁} (hy : y ∈ Vec q₁) : tau e y ∈ Vec q₂ := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q₁ y).1 hy
  rw [map_add, AlgEquiv.commutes, tau_ι]
  exact (mem_Vec_iff q₂ _).2 ⟨r, e w, rfl⟩

theorem tau_mem_one {y : Clf q₁} (hy : y ∈ (1 : Submodule ℝ (Clf q₁))) :
    tau e y ∈ (1 : Submodule ℝ (Clf q₂)) := by
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hy
  exact Submodule.mem_one.2 ⟨r, by rw [AlgEquiv.commutes]⟩

/-- `τ` on `2 × 2` matrices. -/
noncomputable def tauM : Matrix (Fin 2) (Fin 2) (Clf q₁) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Clf q₂) :=
  (tau e).mapMatrix

theorem tauM_apply (A : Matrix (Fin 2) (Fin 2) (Clf q₁)) (i j : Fin 2) :
    tauM e A i j = tau e (A i j) := rfl

theorem tauM_symm_apply_apply (A : Matrix (Fin 2) (Fin 2) (Clf q₁)) :
    tauM e.symm (tauM e A) = A := by
  ext i j; exact (tau e).symm_apply_apply (A i j)

theorem tauM_apply_symm_apply (A : Matrix (Fin 2) (Fin 2) (Clf q₂)) :
    tauM e (tauM e.symm A) = A := by
  ext i j; exact (tau e).apply_symm_apply (A i j)

theorem tauM_matTau (A : Matrix (Fin 2) (Fin 2) (Clf q₁)) :
    tauM e (matTau q₁ A) = matTau q₂ (tauM e A) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tauM_apply, matTau, tau_bar]

theorem tauM_adj (A : Matrix (Fin 2) (Fin 2) (Clf q₁)) :
    tauM e (cliffordAdj q₁ A) = cliffordAdj q₂ (tauM e A) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tauM_apply, cliffordAdj, tau_reverse]

theorem tau_pseudodet (A : Matrix (Fin 2) (Fin 2) (Clf q₁)) :
    tau e (pseudodet q₁ A) = pseudodet q₂ (tauM e A) := by
  simp [pseudodet, tauM_apply, tau_reverse]

theorem tauM_mem_glgX {N : Matrix (Fin 2) (Fin 2) (Clf q₁)} (hN : N ∈ glgX q₁) :
    tauM e N ∈ glgX q₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := hN
  refine ⟨tau_mem_Vec e h1, ?_, tau_mem_one e h3, tau_mem_one e h4⟩
  rw [tauM_apply, tauM_apply, h2, tau_bar]

theorem tauM_mem_glgGL2 {A : Matrix (Fin 2) (Fin 2) (Clf q₁)} (hA : A ∈ glgGL2 q₁) :
    tauM e A ∈ glgGL2 q₂ := by
  obtain ⟨⟨u, hu⟩, hX⟩ := (glgGL2_iff q₁ A).1 hA
  refine (glgGL2_iff q₂ _).2 ⟨⟨u, ?_⟩, fun N hN => ?_⟩
  · rw [← tauM_adj, ← map_mul, hu, AlgEquiv.commutes]
  · have hN' := tauM_mem_glgX e.symm hN
    have := tauM_mem_glgX e (hX _ hN')
    rwa [map_mul, map_mul, tauM_matTau, tauM_apply_symm_apply] at this

theorem tauM_mem_glgSL2 {A : Matrix (Fin 2) (Fin 2) (Clf q₁)} (hA : A ∈ glgSL2 q₁) :
    tauM e A ∈ glgSL2 q₂ :=
  ⟨tauM_mem_glgGL2 e hA.1, by rw [← tau_pseudodet, hA.2, map_one]⟩

end Transport

/-! ### The diagonal form `q = d_1 x_1² + ⋯ + d_m x_m²` and the rescaling `γ_j = √d_j i_j` -/

section Diagonal

open CliffAuto.Arithmeticity CliffAuto.Arithmeticity.ConstructPsi
open scoped Matrix

variable {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)

theorem qR_diagonal (w : Fin m → ℝ) :
    qR (Matrix.diagonal d) ℝ w = ∑ i, (d i : ℝ) * (w i * w i) := by
  rw [qR_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq]; ring
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · simp

include hd in
theorem sqrt_d_pos (i : Fin m) : 0 < Real.sqrt (d i : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast hd i)

include hd in
theorem sqrt_d_mul_self (i : Fin m) : Real.sqrt (d i : ℝ) * Real.sqrt (d i : ℝ) = d i :=
  Real.mul_self_sqrt (by exact_mod_cast (hd i).le)

/-- The rescaling `w ↦ (√d_j w_j)_j : ℝ^m → ℝ^m`. -/
noncomputable def scaleL : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun w i := Real.sqrt (d i : ℝ) * w i
  invFun w i := w i / Real.sqrt (d i : ℝ)
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp; ring
  left_inv w := by ext i; field_simp [(sqrt_d_pos d hd i).ne']
  right_inv w := by ext i; field_simp [(sqrt_d_pos d hd i).ne']

theorem scaleL_apply (w : Fin m → ℝ) (i : Fin m) :
    scaleL d hd w i = Real.sqrt (d i : ℝ) * w i := rfl

theorem scaleL_symm_apply (w : Fin m → ℝ) (i : Fin m) :
    (scaleL d hd).symm w i = w i / Real.sqrt (d i : ℝ) := rfl

/-- The rescaling is an isometry `(ℝ^m, q) ≅ (ℝ^m, x_1² + ⋯ + x_m²)`, `q = Σ d_j x_j²`. -/
noncomputable def scaleIso : (-(qR (Matrix.diagonal d) ℝ)).IsometryEquiv (-(Q m)) :=
  { scaleL d hd with
    map_app' := fun w => by
      change -(Q m (scaleL d hd w)) = -(qR (Matrix.diagonal d) ℝ w)
      rw [neg_inj, Q_apply, qR_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [scaleL_apply, show Real.sqrt (d i : ℝ) * w i * (Real.sqrt (d i : ℝ) * w i) =
        (Real.sqrt (d i : ℝ) * Real.sqrt (d i : ℝ)) * (w i * w i) by ring, sqrt_d_mul_self d hd] }

theorem scaleIso_apply (w : Fin m → ℝ) : scaleIso d hd w = scaleL d hd w := rfl

/-- The algebra isomorphism `Clf_q(ℝ) ≅ C_n`, `i_j ↦ √d_j i_j` (equivalently, the embedding
`Clf_q(ℚ) ↪ C_n` sends the generator `i_j` (`i_j² = -d_j`) to `√d_j i_j`). -/
noncomputable abbrev tauD : Clf (qR (Matrix.diagonal d) ℝ) ≃ₐ[ℝ] C m := tau (scaleIso d hd)

theorem tauD_ι (w : Fin m → ℝ) :
    tauD d hd (clfι _ w) = clfι (Q m) (scaleL d hd w) := tau_ι _ w

include hd in
theorem det_diagonal_ne : (Matrix.diagonal d + (Matrix.diagonal d)ᵀ).det ≠ 0 := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_add, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by
    have := hd i
    show d i + d i ≠ 0; omega

/-! #### The hyperboloid model in the coordinates of `bigU` -/

theorem hypMat_mem_glgX (x : E (m + 1)) : hypMat x ∈ glgX (Q m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hypMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    exact Submodule.smul_mem _ _ (zpart_mem x)
  · simp [hypMat, map_smul]
  · simp only [hypMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_one.2 ⟨_, rfl⟩)
  · simp only [hypMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_one.2 ⟨1, map_one _⟩)

/-- **The hyperboloid model** `ℋ^{n+1} → W_Q`: `x ↦ readoff(τ⁻¹ H(x))`, `H(x)` the hyperboloid
matrix `x_n⁻¹ (z, |x|²; 1, z̄)` read in `Clf_q(ℝ)` through `τ⁻¹`. -/
noncomputable def hypW (x : E (m + 1)) : WQ m ℝ :=
  readoff (Matrix.diagonal d) (tauM (scaleIso d hd).symm (hypMat x))

/-- The hyperboloid model `ℋ^{n+1} → ℝ^{n+2}`, in the coordinates `(x, y, z, x_1, …, x_m)` of
`bigU` (`Q = x² - yz + q`). -/
noncomputable def hyp (x : E (m + 1)) : Fin (3 + m) → ℝ := eVec (hypW d hd x)

/-- The hyperboloid model in coordinates: for `x = x_0 + x_1 i_1 + ⋯ + x_n i_n ∈ ℋ^{n+1}`
(`t = x_n`), `hypW x = ((x_j / (√d_j t))_j, (|x|²/t, 1/t)), -x_0/t)`. -/
theorem hypW_eq (x : E (m + 1)) : hypW d hd x =
    ((fun i => (ht x)⁻¹ * (x.2 (Fin.castSucc i) / Real.sqrt (d i : ℝ)),
      ((ht x)⁻¹ * aX x, (ht x)⁻¹)), -((ht x)⁻¹ * x.1)) := by
  have h00 : tauM (scaleIso d hd).symm (hypMat x) 0 0 =
      algebraMap ℝ (Clf (qR (Matrix.diagonal d) ℝ)) ((ht x)⁻¹ * x.1) +
        clfι (qR (Matrix.diagonal d) ℝ) ((ht x)⁻¹ • (scaleL d hd).symm (Fin.init x.2)) := by
    rw [tauM_apply]
    change tau _ ((ht x)⁻¹ • zpart x) = _
    rw [zpart, vec_apply, map_smul, map_add, AlgEquiv.commutes, tau_ι, smul_add]
    congr 1
    · rw [Algebra.smul_def, ← map_mul]
    · rw [← map_smul]; rfl
  have h01 : tauM (scaleIso d hd).symm (hypMat x) 0 1 =
      algebraMap ℝ (Clf (qR (Matrix.diagonal d) ℝ)) ((ht x)⁻¹ * aX x) := by
    rw [tauM_apply]
    change tau _ ((ht x)⁻¹ • algebraMap ℝ (C m) (aX x)) = _
    rw [map_smul, AlgEquiv.commutes, Algebra.smul_def, ← map_mul]
  have h10 : tauM (scaleIso d hd).symm (hypMat x) 1 0 = algebraMap ℝ (Clf (qR (Matrix.diagonal d) ℝ)) (ht x)⁻¹ := by
    rw [tauM_apply]
    change tau _ ((ht x)⁻¹ • (1 : C m)) = _
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  simp only [hypW, readoff, h00, h01, h10, DischargePsi.coord_add (Matrix.diagonal d),
    coord_alg (Matrix.diagonal d), coord_clfι_single (Matrix.diagonal d),
    coord_clfι_empty (Matrix.diagonal d)]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)) ?_ <;>
    simp [scaleL_symm_apply, Fin.init]

/-- **The hyperboloid model lands on the hyperboloid `Q = -1`** (`Q = x² - yz + q`, the form of
`bigU`), on the sheet `z = 1/t > 0`. -/
theorem hyp_quad (x : E (m + 1)) (hx : 0 < ht x) :
    hyp d hd x ⬝ᵥ (bigU (Matrix.diagonal d)).map (Int.cast : ℤ → ℝ) *ᵥ hyp d hd x = -1 := by
  have hN : normSq (ι := Fin m) (zpart x) =
      x.1 ^ 2 + ∑ i, x.2 (Fin.castSucc i) * x.2 (Fin.castSucc i) := by
    have h1 : zpart x * bar (Q m) (zpart x) =
        algebraMap ℝ (C m) (normSq (ι := Fin m) (zpart x)) :=
      nrd_eq_normSq (ι := Fin m) (isScalar_nrd_of_mem_Vec (ι := Fin m) (zpart_mem x))
    have h2 := nrd_vec_E (p := m) (x.1, Fin.init x.2)
    rw [nrd, ← zpart, h1, Q_apply] at h2
    exact algebraMap_inj' (ι := Fin m) h2
  have hs : ∀ i : Fin m, (d i : ℝ) * ((ht x)⁻¹ * (x.2 (Fin.castSucc i) / Real.sqrt (d i : ℝ)) *
      ((ht x)⁻¹ * (x.2 (Fin.castSucc i) / Real.sqrt (d i : ℝ)))) =
      (ht x)⁻¹ ^ 2 * (x.2 (Fin.castSucc i) * x.2 (Fin.castSucc i)) := by
    intro i
    have hr := sqrt_d_mul_self d hd i
    have hd0 : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
    calc _ = (ht x)⁻¹ ^ 2 * (x.2 (Fin.castSucc i) * x.2 (Fin.castSucc i)) *
          ((d i : ℝ) / (Real.sqrt (d i : ℝ) * Real.sqrt (d i : ℝ))) := by ring
      _ = _ := by rw [hr, div_self hd0, mul_one]
  rw [hyp, quad_eVec, glgQ_apply, neg_neg, hypW_eq, qR_diagonal]
  simp only
  rw [Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum, aX, hN]
  field_simp
  ring

theorem glgMx_hypW (x : E (m + 1)) :
    glgMx (q := qR (Matrix.diagonal d) ℝ) (hypW d hd x) = tauM (scaleIso d hd).symm (hypMat x) :=
  glgMx_readoff _ (tauM_mem_glgX _ (hypMat_mem_glgX x))

/-- **Equivariance of the hyperboloid model.** For `A ∈ SL_2(Clf_q(ℝ))` and `x ∈ ℋ^{n+1}`, the
vector representation `ρ_A` maps the hyperboloid point of `x` to that of the Möbius image
`(τA)(x) = (ax + b)(cx + d)^{-1}` of `x` under `τA ∈ SL_2(C_n)`. -/
theorem rho_hypW {A : Matrix (Fin 2) (Fin 2) (Clf (qR (Matrix.diagonal d) ℝ))}
    (hA : A ∈ glgSL2 (qR (Matrix.diagonal d) ℝ)) (x : E (m + 1)) (hx : 0 < ht x) :
    ∃ y : E (m + 1), vec (m + 1) y = gmap ((tauM (scaleIso d hd) A).map (incl m 1)) x ∧
      0 < ht y ∧ rho (Matrix.diagonal d) A (hypW d hd x) = hypW d hd y := by
  obtain ⟨y, hy, hyp, h⟩ := act_hypMat (tauM_mem_glgSL2 (scaleIso d hd) hA) x hx
  refine ⟨y, hy, hyp, ?_⟩
  rw [rho_apply, glgMx_hypW, hypW, ← h]
  simp only [map_mul, tauM_matTau, tauM_symm_apply_apply]

end Diagonal

/-! ### `ψ` acts on the hyperboloid model by the Möbius action -/

section Psi

open CliffAuto.Arithmeticity CliffAuto.Arithmeticity.ConstructPsi CliffAuto.Arithmeticity.DischargePsi
open CliffAuto.Representability.SymSpace CliffAuto.Mobius.IsometriesRiemannian
open scoped Matrix

variable {m : ℕ}

/-- The matrix of an element of `O_Q(ℝ)°`. -/
abbrev oMat {k : ℕ} {U : Matrix (Fin k) (Fin k) ℤ} (x : OQc U) : Matrix (Fin k) (Fin k) ℝ :=
  (((x : (SOQ U).pts ℝ) : (Matrix (Fin k) (Fin k) ℝ)ˣ) : Matrix (Fin k) (Fin k) ℝ)

/-- The matrix of `ψ(g) = Ψ_ℝ(ι g)` is `ρ_{g_ℝ}`. -/
theorem oMat_psiOf (M : Matrix (Fin m) (Fin m) ℤ) (hM : (M + Mᵀ).det ≠ 0)
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M)) (g : SL2Q M) :
    oMat (psiOf M (Psi M hM) hconn g) = rhoMat M (gm M (sl2Map M (algebraMap ℚ ℝ) g)) := by
  have h : (MonoidHom.ofInjective (Phi_injective M ℝ)).symm (iota M g) =
      sl2Map M (algebraMap ℚ ℝ) g :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  rw [oMat, psiOf_spec, Psi_map_apply, h]
  rfl

variable (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)

/-- `g_ℝ ∈ SL_2(Clf_q(ℝ))` for `g ∈ SL_2(Clf_q(ℚ))`. -/
theorem gm_sl2Map_mem (g : SL2Q (Matrix.diagonal d)) :
    gm (Matrix.diagonal d) (sl2Map (Matrix.diagonal d) (algebraMap ℚ ℝ) g) ∈
      glgSL2 (qR (Matrix.diagonal d) ℝ) :=
  (glgSL2Subgroup_mem_iff _).1 (sl2Map (Matrix.diagonal d) (algebraMap ℚ ℝ) g).2

/-- **The embedding `SL_2(Clf_q(ℚ)) ↪ SL_2(C_n)`**: base change to `ℝ`, then `i_j ↦ √d_j i_j`. -/
noncomputable def tauSL2 : SL2Q (Matrix.diagonal d) →* SL2 m where
  toFun g :=
    have h := tauM_mem_glgSL2 (scaleIso d hd) (gm_sl2Map_mem d g)
    ⟨⟨_, (glgGL2Submonoid_mem _).2 h.1⟩, (glgSL2Subgroup_mem_iff _).2 h⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext ?_)
    change tauM (scaleIso d hd) (gm _ (sl2Map _ _ 1)) = 1
    rw [map_one]; exact map_one _
  map_mul' g h := by
    refine Subtype.ext (Subtype.ext ?_)
    change tauM (scaleIso d hd) (gm _ (sl2Map _ _ (g * h))) =
      tauM (scaleIso d hd) (gm _ (sl2Map _ _ g)) * tauM (scaleIso d hd) (gm _ (sl2Map _ _ h))
    have e : gm (Matrix.diagonal d) (sl2Map (Matrix.diagonal d) (algebraMap ℚ ℝ) (g * h)) =
        gm _ (sl2Map (Matrix.diagonal d) (algebraMap ℚ ℝ) g) *
          gm _ (sl2Map (Matrix.diagonal d) (algebraMap ℚ ℝ) h) := by
      rw [map_mul]; rfl
    rw [e, map_mul]

theorem mat_tauSL2 (g : SL2Q (Matrix.diagonal d)) :
    mat (tauSL2 d hd g) =
      tauM (scaleIso d hd) (gm _ (sl2Map (Matrix.diagonal d) (algebraMap ℚ ℝ) g)) := rfl

/-- The hyperboloid model on Tau Ceti's upper half-space `UpperHalfSpace ℝⁿ` (`hypHomeo`). -/
noncomputable def hypU (z : UH m) : Fin (3 + m) → ℝ := hyp d hd (toAmb.symm (z : Amb m))

/-- **`ψ` is the Möbius representation on the hyperboloid model**: for `g ∈ SL_2(Clf_q(ℚ))` and
`z ∈ ℋ^{n+1}`, `ψ(g) · hyp(z) = hyp(g · z)`, where `g · z` is the Möbius isometry
`x ↦ (ax+b)(cx+d)^{-1}` of `τ g ∈ SL_2(C_n)` (`IsometriesRiemannian.sl2Hom`). -/
theorem oMat_psiOf_hypU (hconn : ∀ g, (Psi (Matrix.diagonal d) (det_diagonal_ne d hd)).map ℝ
      (iota (Matrix.diagonal d) g) ∈ OQc (bigU (Matrix.diagonal d)))
    (g : SL2Q (Matrix.diagonal d)) (z : UH m) :
    oMat (psiOf _ (Psi _ (det_diagonal_ne d hd)) hconn g) *ᵥ hypU d hd z =
      hypU d hd (sl2Hom (tauSL2 d hd g) z) := by
  obtain ⟨y, hy, -, h⟩ := rho_hypW d hd (gm_sl2Map_mem d g) (toAmb.symm (z : Amb m)) (pos_symm z)
  rw [oMat_psiOf, hypU, hyp, rhoMat_mulVec, LinearEquiv.symm_apply_apply, h, hypU, sl2Hom_apply,
    coe_mobMap_eq (ofSL2 (tauSL2 d hd g)) z (y := y) hy, LinearEquiv.symm_apply_apply]
  rfl

end Psi

/-! ### The hyperboloid model spans: uniqueness of the linear lift -/

section Unique

open CliffAuto.Arithmeticity.ConstructPsi
open scoped Matrix

variable {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)

/-- `X(P, v, s) = (P, v; s, P̄) ∈ M_2(C_n)`. -/
noncomputable def Xm (P : C m) (v s : ℝ) : Matrix (Fin 2) (Fin 2) (C m) :=
  !![P, algebraMap ℝ (C m) v; algebraMap ℝ (C m) s, bar (Q m) P]

theorem hypMat_eq_Xm (x : E (m + 1)) :
    hypMat x = Xm ((ht x)⁻¹ • zpart x) ((ht x)⁻¹ * aX x) (ht x)⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hypMat, Xm, map_smul, Algebra.algebraMap_eq_smul_one, smul_smul]

theorem Xm_decomp (P : C m) (v s : ℝ) :
    Xm P v s = Xm P 0 0 + v • Xm 0 1 0 + s • Xm 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Algebra.algebraMap_eq_smul_one]

theorem Xm_zero : Xm (0 : C m) 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xm]

/-- `N ↦ D · eVec(readoff(τ⁻¹ N))`, a linear map on `M_2(C_n)`. -/
noncomputable def Fl (D : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) :
    Matrix (Fin 2) (Fin 2) (C m) →ₗ[ℝ] (Fin (3 + m) → ℝ) where
  toFun N := D *ᵥ eVec (readoff (Matrix.diagonal d) (tauM (scaleIso d hd).symm N))
  map_add' N N' := by rw [map_add, readoff_add, map_add, Matrix.mulVec_add]
  map_smul' c N := by rw [map_smul, readoff_smul, map_smul, Matrix.mulVec_smul]; rfl

/-- The hyperboloid model spans `ℝ^{n+2}`: a matrix vanishing on it is `0`. -/
theorem hyp_ext {D : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ}
    (h : ∀ x : E (m + 1), 0 < ht x → D *ᵥ hyp d hd x = 0) : D = 0 := by
  have hpt : ∀ P ∈ Vec (Q m), ∀ t : ℝ, 0 < t →
      Fl d hd D (Xm (t⁻¹ • P) (t⁻¹ * (t ^ 2 + normSq (ι := Fin m) P)) t⁻¹) = 0 := by
    intro P hP t ht
    have := h (mkPt P t) (by rw [ht_mkPt]; exact ht)
    change Fl d hd D (hypMat (mkPt P t)) = 0 at this
    rwa [hypMat_eq_Xm, aX, zpart_mkPt hP, ht_mkPt] at this
  have hz : normSq (ι := Fin m) (0 : C m) = 0 := CliffAuto.Representability.SymSpace.normSq_zero'
  have h1 := hpt 0 (Submodule.zero_mem _) 1 one_pos
  have h2 := hpt 0 (Submodule.zero_mem _) 2 two_pos
  rw [hz, Xm_decomp, smul_zero, Xm_zero, map_add, map_add, map_zero, zero_add, map_smul,
    map_smul] at h1 h2
  have hab : Fl d hd D (Xm 0 1 0) = 0 ∧ Fl d hd D (Xm 0 0 1) = 0 := by
    constructor <;> funext i <;> have e1 := congrFun h1 i <;> have e2 := congrFun h2 i <;>
      norm_num at e1 e2 ⊢ <;> linarith
  have hX : ∀ P ∈ Vec (Q m), ∀ v s : ℝ, Fl d hd D (Xm P v s) = 0 := by
    intro P hP v s
    have h3 := hpt P hP 1 one_pos
    rw [inv_one, one_smul, Xm_decomp, map_add, map_add, map_smul, map_smul, hab.1, hab.2,
      smul_zero, smul_zero, add_zero, add_zero] at h3
    rw [Xm_decomp, map_add, map_add, map_smul, map_smul, hab.1, hab.2, smul_zero, smul_zero,
      add_zero, add_zero, h3]
  have hw : ∀ w : WQ m ℝ, D *ᵥ eVec w = 0 := by
    intro w
    obtain ⟨P, hP, v, s, hX'⟩ := (glgX_mem_iff (Q m) _).1
      (tauM_mem_glgX (scaleIso d hd) (glgMx_mem (q := qR (Matrix.diagonal d) ℝ) w))
    have hw' : w = readoff (Matrix.diagonal d) (tauM (scaleIso d hd).symm (Xm P v s)) := by
      rw [show Xm P v s = _ from hX'.symm, tauM_symm_apply_apply, readoff_glgMx]
    rw [hw']
    exact hX P hP v s
  have hall : ∀ y, D *ᵥ y = 0 := fun y => by
    rw [← (eVec : WQ m ℝ ≃ₗ[ℝ] _).apply_symm_apply y]; exact hw _
  have h0 : Matrix.toLin' D = 0 := LinearMap.ext fun y => by
    rw [Matrix.toLin'_apply, hall y, LinearMap.zero_apply]
  exact Matrix.toLin'.injective (by rw [h0, map_zero])

end Unique

/-! ### The Möbius representation `φ` and `hσ` -/

section Mobius

open CliffAuto.Arithmeticity CliffAuto.Arithmeticity.ConstructPsi CliffAuto.Arithmeticity.DischargePsi
open CliffAuto.Representability.SymSpace CliffAuto.Mobius.IsometriesRiemannian
open CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox SOSemisimple
open scoped Matrix

variable {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)

/-- **The Möbius representation** (statement of `thm:arithmeticity`): `φ : SL_2(Clf_q(ℚ)) → O_Q(ℝ)°`
is *the representation given by acting via Möbius transformations on `ℋ^{n+1}` and then identifying
orientation-preserving isometries of `ℋ^{n+1}` with `O_Q(ℝ)°`*, the identification being the
hyperboloid model `hypU : ℋ^{n+1} → {Q = -1}` (in the coordinates of `bigU`): for every `g` and
`z ∈ ℋ^{n+1}`, `φ(g) · hyp(z) = hyp(g · z)`, where `g · z` is the Möbius isometry of `τ g ∈ SL_2(C_n)`
(`IsometriesRiemannian.sl2Hom`, `x ↦ (ax+b)(cx+d)^{-1}`). -/
def IsMobiusRep (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) : Prop :=
  ∀ g (z : UH m), oMat (φ g) *ᵥ hypU d hd z = hypU d hd (sl2Hom (tauSL2 d hd g) z)

theorem oMat_injective {k : ℕ} {U : Matrix (Fin k) (Fin k) ℤ} {x y : OQc U}
    (h : oMat x = oMat y) : x = y :=
  Subtype.ext (Subtype.ext (Units.ext h))

/-- At most one Möbius representation: the hyperboloid model spans `ℝ^{n+2}` (`hyp_ext`). -/
theorem isMobiusRep_unique {φ φ' : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))}
    (h : IsMobiusRep d hd φ) (h' : IsMobiusRep d hd φ') : φ = φ' := by
  refine MonoidHom.ext fun g => oMat_injective ?_
  rw [← sub_eq_zero]
  refine hyp_ext d hd fun x hx => ?_
  have e := h g (hypHomeo m ⟨x, hx⟩)
  have e' := h' g (hypHomeo m ⟨x, hx⟩)
  rw [hypU, coe_hypHomeo, LinearEquiv.symm_apply_apply] at e e'
  rw [Matrix.sub_mulVec, e, e', sub_self]

variable (hconn : ∀ g, (Psi (Matrix.diagonal d) (det_diagonal_ne d hd)).map ℝ
  (iota (Matrix.diagonal d) g) ∈ OQc (bigU (Matrix.diagonal d)))

/-- `ψ = Ψ_ℝ ∘ ι` (the Spin representation `SL_2(Clf_q) → Spin_Q → SO_Q`) **is** the Möbius
representation. -/
theorem psiOf_isMobiusRep :
    IsMobiusRep d hd (psiOf _ (Psi _ (det_diagonal_ne d hd)) hconn) :=
  oMat_psiOf_hypU d hd hconn

include hconn in
/-- The Möbius representation exists and is unique (given `hconn`), and it equals `ψ`. -/
theorem existsUnique_isMobiusRep :
    ∃! φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d)), IsMobiusRep d hd φ :=
  ⟨_, psiOf_isMobiusRep d hd hconn, fun _ h => isMobiusRep_unique d hd h (psiOf_isMobiusRep d hd hconn)⟩

theorem isMobiusRep_iff (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) :
    IsMobiusRep d hd φ ↔ φ = psiOf _ (Psi _ (det_diagonal_ne d hd)) hconn :=
  ⟨fun h => isMobiusRep_unique d hd h (psiOf_isMobiusRep d hd hconn),
    fun h => h ▸ psiOf_isMobiusRep d hd hconn⟩

/-- **`hσ` for the Möbius representation** (the "Transport" step of `thm:arithmeticity`):
`σ = φ ψ⁻¹` is the identity of `O_Q(ℝ)°`, because `φ = ψ`. -/
theorem hσ_mobius (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d)))
    (hφ : IsMobiusRep d hd φ) :
    ∃ σ : OQc (bigU (Matrix.diagonal d)) ≃ₜ* OQc (bigU (Matrix.diagonal d)),
      ∀ g, σ (psiOf _ (Psi _ (det_diagonal_ne d hd)) hconn g) = φ g := by
  refine ⟨ContinuousMulEquiv.refl _, fun g => ?_⟩
  rw [(isMobiusRep_iff d hd hconn φ).1 hφ]
  rfl

include hconn in
/-- **`thm:arithmeticity`** for the Möbius representation `φ` and the diagonal positive definite
`q = d_1 x_1² + ⋯ + d_m x_m²`, with `hσ` discharged. Remaining hypotheses: the black box
`MorrisCommensurableImage`, `hG` and `hconn`. -/
theorem thm_arithmeticity_mobius (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C (Matrix.diagonal d)))
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ) :
    IsSSArithmetic (OQc (bigU (Matrix.diagonal d))) (Γ.map φ) :=
  thm_arithmeticity_Psi _ (det_diagonal_ne d hd) hMorrisBB O hO hOs Γ hΓ hG hconn φ
    (hσ_mobius d hd hconn φ hφ)

include hconn in
/-- `thm:arithmeticity-main`, discreteness, for the Möbius representation. -/
theorem arithmeticity_main_discrete_mobius (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C (Matrix.diagonal d)))
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU (Matrix.diagonal d)))) :
      Set (OQc (bigU (Matrix.diagonal d)))) :=
  arithmeticity_main_discrete_Psi _ (det_diagonal_ne d hd) hMorrisBB hBHC O hO hOs Γ hΓ hG hconn
    φ (hσ_mobius d hd hconn φ hφ)

end Mobius

end CliffAuto.Arithmeticity.MobiusSigma
