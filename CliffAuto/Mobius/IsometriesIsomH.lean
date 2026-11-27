import CliffAuto.Mobius.IsometriesRiemannian
import CliffAuto.Mobius.IsometriesSpecial
import CliffAuto.Domains.BubbleDomain
import CliffAuto.Domains.Finiteness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.UpperHalfSpace

/-!
# `thm:isometries-and-mobius`, item 5, second isomorphism: `PSL₂(C_n) ≅ Isom⁺(ℋ^{n+1})`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:isometries-and-mobius` (line 3899), item 5 (line 3905):

> We have the following isomorphisms of groups:
> `PSL₂(C_n) ≅ SO_{1,n+1}(ℝ)° ≅ Isom(ℋ^{n+1})°`.

and the proof (line 3934): "The action of item 1 identifies `PSL₂(C_n)` with the group of
orientation-preserving isometries of `ℋ^{n+1}`."

The first isomorphism is `IsometriesItem5.psl2EquivSO`; the injective action homomorphism
`psl2Hom : PSL₂(C_n) →* Isom(ℋ^{n+1})` is `IsometriesRiemannian.psl2Hom`. This file identifies
its image.

## Main declarations

* `jet Φ x` (the differential `dΦ_x` in the model coordinates `ℝⁿ × ℝ`), `odet Φ x = det dΦ_x`.
* `IsomPlus p : Subgroup (Isom(ℋ^{n+1}))`, the **orientation-preserving isometries**
  `{Φ | ∀ x, det dΦ_x > 0}` (a subgroup by the chain rule, `jet_mul`).
* `mobiusIsom_mem`: every Möbius isometry `x ↦ (ax+b)(cx+d)^{-1}` with `Δ(g) > 0` lies in
  `IsomPlus` (its differential is a positive multiple of the rotation `h ↦ w' h w^{-1}`,
  `w = cx + d`, of determinant `1` by `IsometriesSpecial.rotation_special`).
* Generators realized by explicit elements of `SL₂(C_n)` (`mkSL2`): translations
  (`sl2Hom_trans`, `(1 b; 0 1)`), dilations (`sl2Hom_dil`, `(√c 0; 0 √c⁻¹)`), the rotations
  `r_w ∘ r₁` (`sl2Hom_rot`, `(u 0; 0 ū)` for a unit vector `u ∈ V_n`), and
  `S = (0 -1; 1 0)` = unit inversion ∘ `r₁` (`sl2Hom_S`), with `r₁ : x₀ ↦ -x₀`.
* `r1_not_mem`: `r₁` (as an isometry) reverses orientation (`det = -1`).
* `isomPlus_le`: surjectivity, from Tau Ceti's classification
  (`UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity`) and
  Mathlib's Cartan–Dieudonné (`LinearIsometryEquiv.reflections_generate_dim`).
* `range_psl2Hom_eq : psl2Hom.range = IsomPlus p`;
  **`psl2EquivIsomPlus : PSL₂(C_n) ≃* Isom⁺(ℋ^{n+1})`**;
  **`soEquivIsomPlus : SO_{1,n+1}(ℝ)° ≃* Isom⁺(ℋ^{n+1})`** (composite with `psl2EquivSO`).

## Divergence: `Isom(ℋ^{n+1})°` is realized as `Isom⁺(ℋ^{n+1})`

Tau Ceti puts no topology on `Isom`, so the identity component of the tex is replaced by the
subgroup of orientation-preserving isometries, `det dΦ_x > 0` at every `x`. This is the
standard identification `Isom(ℋ^{m})° = Isom⁺(ℋ^{m})` (the manuscript cites
[Ratcliffe2019, Corollary 2, p. 64] for the second isomorphism; that pinpoint was not re-checked
here), and it is the reading of the manuscript's own proof ("the group of
orientation-preserving isometries"). The topological statement — `IsomPlus` is the identity
component of `Isom` in the compact-open topology — is NOT formalized: it needs a topology on
`Isom`, connectedness of `Isom⁺` (e.g. as a continuous image of the connected `SO°`) and
openness/closedness of `Isom⁺` (constancy of the orientation sign). Note also that `IsomPlus` is
defined pointwise for all `x`; that the sign of `det dΦ_x` is independent of `x` for every
isometry is not proved here (it follows from the classification and is not needed).

Conventions: as in `IsometriesRiemannian.lean` (`ℋ^{n+1}` is Tau Ceti's
`UpperHalfSpace ℝⁿ`, `C_n = C p`, `n = p + 1 ≥ 1`, `SL₂(C_n) = SL2 p`) and `IsometriesItem5.lean`
(`SO_{1,n+1}(ℝ)°` with the matrix topology).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 66) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Mobius.IsometriesIsomH

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Representability.SymSpace
open CliffAuto.Mobius.IsometriesItem5 CliffAuto.Mobius.IsometriesRiemannian
open Bundle Manifold
open scoped Manifold ContDiff

variable {p : ℕ}

set_option synthInstance.maxHeartbeats 100000

/-- The differential of `Φ` at `x`, read in the model coordinates `ℝⁿ × ℝ`. -/
def jet (Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) (x : UH p) : Amb p →L[ℝ] Amb p :=
  ((tangentSpaceCastModel 𝓘(ℝ, Amb p) (Φ x) : TangentSpace 𝓘(ℝ, Amb p) (Φ x) →L[ℝ] Amb p).comp
    (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) Φ x)).comp
    ((tangentSpaceCastModel 𝓘(ℝ, Amb p) x).symm : Amb p →L[ℝ] TangentSpace 𝓘(ℝ, Amb p) x)

theorem jet_apply (Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) (x : UH p) (w : Amb p) :
    jet Φ x w = mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) Φ x w := rfl

theorem jet_mul (Φ Ψ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) (x : UH p) :
    jet (Φ * Ψ) x = (jet Φ (Ψ x)).comp (jet Ψ x) := by
  ext w
  rw [ContinuousLinearMap.comp_apply, jet_apply, jet_apply, jet_apply,
    TauCeti.RiemannianIsometry.coe_mul,
    mfderiv_comp x (Φ.mdifferentiableAt _) (Ψ.mdifferentiableAt x)]
  rfl

theorem jet_one (x : UH p) : jet (1 : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) x = 1 := by
  ext w
  rw [jet_apply, TauCeti.RiemannianIsometry.coe_one, mfderiv_id]
  rfl

/-- The orientation sign `det dΦ_x`. -/
def odet (Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) (x : UH p) : ℝ :=
  LinearMap.det (jet Φ x : Amb p →ₗ[ℝ] Amb p)

theorem odet_mul (Φ Ψ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) (x : UH p) :
    odet (Φ * Ψ) x = odet Φ (Ψ x) * odet Ψ x := by
  rw [odet, jet_mul]
  exact LinearMap.det_comp (jet Φ (Ψ x) : Amb p →ₗ[ℝ] Amb p) (jet Ψ x : Amb p →ₗ[ℝ] Amb p)

theorem odet_one (x : UH p) : odet (1 : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) x = 1 := by
  rw [odet, jet_one, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id, LinearMap.det_id]

variable (p) in
/-- **Orientation-preserving isometries** `Isom⁺(ℋ^{n+1})`. -/
def IsomPlus : Subgroup (TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) where
  carrier := {Φ | ∀ x, 0 < odet Φ x}
  one_mem' x := by rw [odet_one]; exact one_pos
  mul_mem' {Φ Ψ} hΦ hΨ x := by rw [odet_mul]; exact mul_pos (hΦ _) (hΨ x)
  inv_mem' {Φ} hΦ x := by
    have h := odet_mul Φ Φ⁻¹ x
    rw [mul_inv_cancel, odet_one] at h
    have h1 := hΦ (Φ⁻¹ x)
    by_contra hc
    push Not at hc
    nlinarith

theorem mem_IsomPlus {Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)} :
    Φ ∈ IsomPlus p ↔ ∀ x, 0 < odet Φ x := Iff.rfl

/-! ### Möbius isometries preserve orientation -/

attribute [local instance] normedRingC normedAlgebraC completeSpaceC

/-- The derivative of a Möbius map with `Δ(g) > 0` is a positive multiple of a rotation
`h ↦ w' h w^{-1}` (`w = cx + d`), whose determinant is `1` (`IsometriesSpecial.rotation_special`). -/
theorem dAmb_eq_smul_rot (g : PosGL2 p) (x : UH p) :
    ∃ (s : ℝ) (T : E (p + 1) →ₗ[ℝ] E (p + 1)), 0 < s ∧ LinearMap.det T = 1 ∧
      ∀ u, dAmb g.G x u = toAmb (s • T (toAmb.symm u)) := by
  set X := toAmb.symm (x : Amb p)
  have hX := pos_symm x
  have hG' := incl_mem_glgGL2 g.mem 1
  have hΔ' : pseudodet (Q (p + 1)) g.G = algebraMap ℝ (C (p + 1)) g.det := by
    rw [PosGL2.G, pseudodet_map_incl, g.pseudodet_eq, AlgHom.commutes]
  have hw : IsUnit (g.G 1 0 * vec (p + 1) X + g.G 1 1) :=
    (item1_point g.mem g.pseudodet_eq g.det_pos X hX).1
  have hwG := w_mem_group hG' (AffineMoebius.vec_mem_Vec X) hw
  obtain ⟨r, hr, hnr⟩ := nrd_pos_of_group hwG
  set w := g.G 1 0 * vec (p + 1) X + g.G 1 1
  have hinv : Ring.inverse w = r⁻¹ • bar (Q (p + 1)) w := (inv_of_nrd hw hnr).2.2
  obtain ⟨T, hT, -, -, hdet⟩ := IsometriesSpecial.rotation_special (involute_mem_group hwG)
  refine ⟨r⁻¹ * g.det, T, mul_pos (inv_pos.2 hr) g.det_pos, hdet, fun u => ?_⟩
  rw [dAmb_apply]
  congr 1
  have h1 : dmap g.G X (toAmb.symm u) = vec (p + 1) ((r⁻¹ * g.det) • T (toAmb.symm u)) := by
    rw [dmap_apply, dval_eq X _ hw hΔ' hnr, map_smul, hT, involute_involute, hinv]
    rw [mul_smul_comm, smul_smul]
    congr 1
    field_simp
  rw [h1, vecInv_vec]

theorem jet_mobiusIsom (g : PosGL2 p) (x : UH p) : jet (mobiusIsom g) x = dAmb g.G x := by
  obtain ⟨-, y, hy, -, hD, -⟩ := item1_point g.mem g.pseudodet_eq g.det_pos _ (pos_symm x)
  have hA : HasFDerivAt (ambMap g.G) (dAmb g.G x) (x : Amb p) := hasFDerivAt_ambMap hD
  have hf : MDifferentiableAt 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (mobMap g) x :=
    ((contMDiff_mobMap g (n := 1)) x).mdifferentiableAt one_ne_zero
  ext w
  exact TauCeti.UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hf hA (comp_coe_mobMap g) w

theorem odet_mobiusIsom_pos (g : PosGL2 p) (x : UH p) : 0 < odet (mobiusIsom g) x := by
  obtain ⟨s, T, hs, hT, hd⟩ := dAmb_eq_smul_rot g x
  have he : (jet (mobiusIsom g) x : Amb p →ₗ[ℝ] Amb p) =
      ((toAmb (p := p)) : E (p + 1) →ₗ[ℝ] Amb p) ∘ₗ (s • T) ∘ₗ ((toAmb (p := p)).symm : Amb p →ₗ[ℝ] E (p + 1)) := by
    ext u
    rw [jet_mobiusIsom]
    exact hd u
  rw [odet, he, LinearMap.det_conj, LinearMap.det_smul, hT, mul_one]
  exact pow_pos hs _

/-- Every Möbius isometry with `Δ(g) > 0` is orientation preserving. -/
theorem mobiusIsom_mem (g : PosGL2 p) : mobiusIsom g ∈ IsomPlus p :=
  fun x => odet_mobiusIsom_pos g x

theorem range_le : (psl2Hom (p := p)).range ≤ IsomPlus p := by
  rintro _ ⟨γ, rfl⟩
  induction γ using QuotientGroup.induction_on with
  | H g => rw [psl2Hom_mk]; exact mobiusIsom_mem _

/-! ### Elements of `SL₂(C_n)` and the generators -/

open CliffAuto.Orders.ClosedUnderConj in
/-- A matrix satisfying the Clifford-algebraic `SL₂` conditions, as an element of `SL₂(C_n)`. -/
def mkSL2 (M : Matrix (Fin 2) (Fin 2) (C p)) (h : IsSL2 (Q p) M) : SL2 p :=
  ⟨⟨M, CliffAuto.Domains.BubbleDomain.isSL2_glg h⟩,
    (glgSL2Subgroup_mem_iff _).2 ⟨CliffAuto.Domains.BubbleDomain.isSL2_glg h, h.det⟩⟩

open CliffAuto.Orders.ClosedUnderConj in
theorem coe_sl2Hom_mkSL2 (M : Matrix (Fin 2) (Fin 2) (C p)) (h : IsSL2 (Q p) M) (z : UH p) :
    (sl2Hom (mkSL2 M h) z : Amb p) = ambMap (M.map (incl p 1)) z := rfl

theorem isom_ext {Φ Ψ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)}
    (h : ∀ z : UH p, (Φ z : Amb p) = Ψ z) : Φ = Ψ :=
  TauCeti.RiemannianIsometry.ext fun z => TauCeti.UpperHalfSpace.ext (h z)

theorem amb_ext {z z' : Amb p} (h1 : z.fst = z'.fst) (h2 : z.snd = z'.snd) : z = z' :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

/-- The horizontal vector `b ∈ ℝⁿ` as a Clifford vector `b_0 + b_1 i_1 + ⋯ ∈ V_n`. -/
def lowerE (b : ET p) : E p := (b 0, fun j => b j.succ)

theorem toAmb_stepE_lowerE (b : ET p) :
    toAmb (stepE p (lowerE b)) = WithLp.toLp 2 (b, (0 : ℝ)) := by
  refine amb_ext ?_ ?_
  · rw [toAmb_fst]
    refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [lowerE, stepE]
    · simp [lowerE, stepE, snocL_apply]
  · rw [toAmb_snd]; simp [lowerE, stepE, snocL_apply]

theorem height_eq_snd (z : UH p) : TauCeti.UpperHalfSpace.height z = (z : Amb p).snd :=
  (TauCeti.UpperHalfSpace.snd_coe z).symm

/-- **Translations** `(x, t) ↦ (x + b, t)` are induced by `(1 b; 0 1) ∈ SL₂(C_n)`. -/
theorem sl2Hom_trans (b : ET p) :
    sl2Hom (mkSL2 _ (CliffAuto.Domains.Finiteness.isSL2_trans (lowerE b))) =
      TauCeti.UpperHalfSpace.similarity 1 one_pos (.refl ℝ (ET p)) b := by
  refine isom_ext fun z => ?_
  rw [coe_sl2Hom_mkSL2, TauCeti.UpperHalfSpace.coe_similarity_apply]
  rw [ambMap_eq _ (y := toAmb.symm (z : Amb p) + stepE p (lowerE b))]
  · rw [map_add, LinearEquiv.apply_symm_apply, toAmb_stepE_lowerE]
    refine amb_ext ?_ ?_
    · simp
    · simp
  · simp [gmap, CliffAuto.Domains.Finiteness.trans, Matrix.map_apply, incl_one, step_vec]

/-- **Dilations** `(x, t) ↦ (c x, c t)`, `c > 0`, are induced by `(√c 0; 0 √c⁻¹) ∈ SL₂(C_n)`. -/
def dilM (s : ℝ) : Matrix (Fin 2) (Fin 2) (C p) :=
  !![algebraMap ℝ (C p) s, 0; 0, algebraMap ℝ (C p) s⁻¹]

open CliffAuto.Orders.ClosedUnderConj in
theorem isSL2_dilM {s : ℝ} (hs : s ≠ 0) : IsSL2 (Q p) (dilM (p := p) s) := by
  have hm : ∀ r : ℝ, InMon (Q p) (algebraMap ℝ (C p) r) := fun r =>
    CliffAuto.Orders.WeakEuclidean.inMon_of_mem_Vec (AffineMoebius.Q_anisotropic p)
      (algebraMap_mem_Vec _ r)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [dilM, hm, CliffAuto.Orders.WeakEuclidean.inMon_zero]
  · simp [dilM, pseudodet, transpose, ← map_mul, mul_inv_cancel₀ hs]
  · simp [dilM, zero_mem]
  · simp [dilM, zero_mem]

theorem sl2Hom_dil {c : ℝ} (hc : 0 < c) :
    sl2Hom (mkSL2 _ (isSL2_dilM (p := p) (Real.sqrt_pos.2 hc).ne')) =
      TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ (ET p)) 0 := by
  have hs := (Real.sqrt_pos.2 hc).ne'
  refine isom_ext fun z => ?_
  rw [coe_sl2Hom_mkSL2, TauCeti.UpperHalfSpace.coe_similarity_apply]
  rw [ambMap_eq _ (y := c • toAmb.symm (z : Amb p))]
  · rw [map_smul, LinearEquiv.apply_symm_apply]
    refine amb_ext ?_ ?_
    · simp
    · simp
  · have hinv : Ring.inverse (algebraMap ℝ (C (p + 1)) (Real.sqrt c)⁻¹) =
        algebraMap ℝ (C (p + 1)) (Real.sqrt c) :=
      inverse_eq_of_mul_eq_one (by rw [← map_mul, inv_mul_cancel₀ hs, map_one])
    simp only [gmap, dilM, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, add_zero,
      zero_mul, zero_add, AlgHom.commutes, hinv, map_smul]
    rw [← Algebra.commutes, ← mul_assoc, ← map_mul, Real.mul_self_sqrt hc.le, ← Algebra.smul_def]

/-! ### Reflections of `ℝⁿ` and the inversion -/

/-- The reflection of `ℝⁿ` in a hyperplane `w^⊥`, `‖w‖ = 1`: `h ↦ h - 2⟨w, h⟩ w`. -/
theorem refl_unit_apply {w : ET p} (hw : ‖w‖ = 1) (h : ET p) :
    (ℝ ∙ w)ᗮ.reflection h = h - (2 * inner ℝ w h) • w := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hw]
  simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one]
  module

variable (p) in
/-- The first horizontal unit vector `e₀` (the real unit `1 ∈ V_n`). -/
def e0 : ET p := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0 p‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0

variable (p) in
/-- The reflection `r₁ : (x_0, x_1, …) ↦ (-x_0, x_1, …)` of `ℝⁿ` (`x ↦ -x̄` on `V_n`). -/
def r1 : ET p ≃ₗᵢ[ℝ] ET p := (ℝ ∙ e0 p)ᗮ.reflection

theorem r1_apply_zero (h : ET p) : r1 p h 0 = -h 0 := by
  rw [r1, refl_unit_apply norm_e0, e0, EuclideanSpace.inner_single_left]
  simp; ring

theorem r1_apply_succ (h : ET p) (j : Fin p) : r1 p h j.succ = h j.succ := by
  rw [r1, refl_unit_apply norm_e0, e0, EuclideanSpace.inner_single_left]
  simp

/-- `(a + w)(a - w) = a² + |w|²` for a Clifford vector `a + w ∈ V_n`. -/
theorem vec_mul_vec_conj (y : E p) :
    vec p y * vec p (y.1, -y.2) = algebraMap ℝ (C p) (y.1 ^ 2 + Q p y.2) := by
  have h := clfι_sq (Q p) y.2
  rw [vec_apply, vec_apply, map_neg]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, mul_neg, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one] at h ⊢
  rw [h]
  module

theorem inverse_vec (y : E p) (hy : y.1 ^ 2 + Q p y.2 ≠ 0) :
    Ring.inverse (vec p y) = (y.1 ^ 2 + Q p y.2)⁻¹ • vec p (y.1, -y.2) := by
  refine inverse_eq_of_mul_eq_one ?_
  rw [mul_smul_comm, vec_mul_vec_conj, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hy, map_one]

theorem inversion_zero_apply (y : Amb p) :
    EuclideanGeometry.inversion (WithLp.toLp 2 ((0 : ET p), (0 : ℝ))) 1 y = (‖y‖ ^ 2)⁻¹ • y := by
  rw [EuclideanGeometry.inversion, Prod.mk_zero_zero, WithLp.toLp_zero, dist_zero_right]
  simp

theorem normSq_toAmb (X : E (p + 1)) : ‖toAmb X‖ ^ 2 = X.1 ^ 2 + Q (p + 1) X.2 := by
  rw [norm_toAmb, eNorm, Real.sq_sqrt]
  exact add_nonneg (sq_nonneg _) (by rw [Q_apply]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- The matrix `S = (0 -1; 1 0)`. -/
def SM : Matrix (Fin 2) (Fin 2) (C p) := !![0, -1; 1, 0]

open CliffAuto.Orders.ClosedUnderConj in
theorem isSL2_SM : IsSL2 (Q p) (SM (p := p)) := (CliffAuto.Domains.Finiteness.isSL2O_S ⊤).1

/-- **The orientation-preserving inversion**: `S = (0 -1; 1 0)` induces `x ↦ -x^{-1} = -x̄/|x|²`,
the unit inversion `ι₀` composed with the reflection `r₁` (as a similarity). -/
theorem sl2Hom_S :
    sl2Hom (mkSL2 _ (isSL2_SM (p := p))) =
      TauCeti.UpperHalfSpace.inversion 0 1 one_ne_zero *
        TauCeti.UpperHalfSpace.similarity 1 one_pos (r1 p) 0 := by
  refine isom_ext fun z => ?_
  set X := toAmb.symm (z : Amb p) with hXdef
  have hz : (z : Amb p) = toAmb X := by rw [hXdef, LinearEquiv.apply_symm_apply]
  set N := X.1 ^ 2 + Q (p + 1) X.2
  have hN : 0 < N := by
    have := pos_symm z
    rw [← hXdef] at this
    have h2 : 0 < Q (p + 1) X.2 := by
      rw [Q_apply, Fin.sum_univ_castSucc]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (mul_pos this this)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) h2
  rw [coe_sl2Hom_mkSL2, TauCeti.RiemannianIsometry.mul_apply,
    TauCeti.UpperHalfSpace.coe_inversion_apply, inversion_zero_apply,
    TauCeti.UpperHalfSpace.coe_similarity_apply]
  rw [ambMap_eq _ (y := N⁻¹ • (-X.1, X.2))]
  · rw [map_smul]
    have hr : WithLp.toLp 2 ((1 : ℝ) • r1 p (z : Amb p).fst + 0,
        1 * TauCeti.UpperHalfSpace.height z) = toAmb (-X.1, X.2) := by
      refine amb_ext ?_ ?_
      · rw [toAmb_fst]
        refine PiLp.ext fun i => ?_
        rw [hz, toAmb_fst]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [r1_apply_zero]
        · simp [r1_apply_succ]
      · rw [toAmb_snd, ← TauCeti.UpperHalfSpace.snd_coe, hz, toAmb_snd]; simp
    rw [hr, normSq_toAmb]
    simp only [neg_sq]
    rfl
  · simp only [gmap, SM, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, map_neg, map_one,
      zero_mul, zero_add, one_mul, add_zero]
    rw [inverse_vec X hN.ne', neg_one_mul, map_smul, ← smul_neg, ← map_neg, Prod.neg_mk, neg_neg]

/-! ### Rotations -/

theorem polar_Q (m : ℕ) (a b : W m) :
    QuadraticMap.polar (Q m) a b = 2 * ∑ i, a i * b i := by
  simp only [QuadraticMap.polar, Q_apply, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Q_snocL (w : W p) : Q (p + 1) (snocL p w) = Q p w := by
  simp [Q_apply, Fin.sum_univ_castSucc, snocL_apply]

theorem norm_sq_lowerE (b : ET p) : ‖b‖ ^ 2 = (lowerE b).1 ^ 2 + Q p (lowerE b).2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Q_apply]
  simp [lowerE, sq]

/-- The rotation matrix `(u 0; 0 ū)` for a unit Clifford vector `u ∈ V_n` (`u ū = 1`). -/
def RM (w : ET p) : Matrix (Fin 2) (Fin 2) (C p) :=
  !![vec p (lowerE w), 0; 0, vec p ((lowerE w).1, -(lowerE w).2)]

open CliffAuto.Orders.ClosedUnderConj in
theorem isSL2_RM (w : ET p) (hw : ‖w‖ = 1) : IsSL2 (Q p) (RM w) := by
  have hm : ∀ y : E p, InMon (Q p) (vec p y) := fun y =>
    CliffAuto.Orders.WeakEuclidean.inMon_of_mem_Vec (AffineMoebius.Q_anisotropic p)
      (AffineMoebius.vec_mem_Vec y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [RM, hm, CliffAuto.Orders.WeakEuclidean.inMon_zero]
  · have h1 := vec_mul_vec_conj (lowerE w)
    rw [← norm_sq_lowerE, hw, one_pow, map_one] at h1
    simp only [RM, pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, mul_zero,
      sub_zero]
    rw [transpose_eq_self_of_mem_Vec (q := Q p) (AffineMoebius.vec_mem_Vec _), h1]
  · simp [RM, zero_mem]
  · simp [RM, zero_mem]

theorem sl2Hom_rot (w : ET p) (hw : ‖w‖ = 1) :
    sl2Hom (mkSL2 _ (isSL2_RM w hw)) =
      TauCeti.UpperHalfSpace.similarity 1 one_pos ((r1 p).trans (ℝ ∙ w)ᗮ.reflection) 0 := by
  refine isom_ext fun z => ?_
  set X := toAmb.symm (z : Amb p) with hXdef
  have hz : (z : Amb p) = toAmb X := by rw [hXdef, LinearEquiv.apply_symm_apply]
  set u := lowerE w with hu
  have hN : u.1 ^ 2 + Q p u.2 = 1 := by rw [hu, ← norm_sq_lowerE, hw, one_pow]
  set k := 2 * u.1 * X.1 - QuadraticMap.polar (Q (p + 1)) (snocL p u.2) X.2 with hk
  rw [coe_sl2Hom_mkSL2, TauCeti.UpperHalfSpace.coe_similarity_apply]
  rw [ambMap_eq _ (y := k • (u.1, snocL p u.2) - (X.1, -X.2))]
  · have hinner : inner ℝ w (r1 p (z : Amb p).fst) = -(k / 2) := by
      rw [hk, polar_Q, Fin.sum_univ_castSucc, PiLp.inner_apply, Fin.sum_univ_succ, hz, toAmb_fst]
      simp [r1_apply_zero, r1_apply_succ, hu, lowerE, snocL_apply]
      rw [Finset.sum_congr rfl (fun x _ => mul_comm (X.2 x.castSucc) (w.ofLp x.succ))]
      ring
    refine amb_ext ?_ ?_
    · rw [toAmb_fst]
      refine PiLp.ext fun i => ?_
      simp only [one_smul, add_zero, LinearIsometryEquiv.trans_apply, refl_unit_apply hw, hinner]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [r1_apply_zero, hz, toAmb_fst, hu, lowerE]
        ring
      · simp [r1_apply_succ, hz, toAmb_fst, hu, lowerE, snocL_apply]
        ring
    · rw [toAmb_snd]
      simp [← TauCeti.UpperHalfSpace.snd_coe, hz, toAmb_snd, snocL_apply]
  · have hs1 : stepE p u = (u.1, snocL p u.2) := rfl
    have hs2 : stepE p (u.1, -u.2) = (u.1, -snocL p u.2) := by simp [stepE]
    have hQs : u.1 ^ 2 + Q (p + 1) (snocL p u.2) = 1 := by rw [Q_snocL, hN]
    have hinv : Ring.inverse (vec (p + 1) (u.1, -snocL p u.2)) = vec (p + 1) (u.1, snocL p u.2) := by
      refine inverse_eq_of_mul_eq_one ?_
      have h := vec_mul_vec_conj (p := p + 1) (u.1, -snocL p u.2)
      simp only [neg_neg, QuadraticMap.map_neg, hQs, map_one] at h
      exact h
    have hX : X = (X.1, X.2) := rfl
    simp only [gmap, RM, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, add_zero,
      zero_mul, zero_add, incl_one, step_vec]
    rw [← hu, hs1, hs2, hinv, hX, IsometriesSpecial.vec_mul_vec_mul_vec, hQs, one_smul, map_sub,
      map_smul]

/-! ### The reflection `r₁` reverses orientation -/

theorem refl_unit_apply_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {w : F} (hw : ‖w‖ = 1) (h : F) :
    (ℝ ∙ w)ᗮ.reflection h = h - (2 * inner ℝ w h) • w := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hw]
  simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one]
  module

theorem jet_similarity (c : ℝ) (hc : 0 < c) (A : ET p ≃ₗᵢ[ℝ] ET p) (b : ET p) (x : UH p)
    (w : Amb p) :
    jet (TauCeti.UpperHalfSpace.similarity c hc A b) x w =
      c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ) w :=
  TauCeti.UpperHalfSpace.tangentSpaceCastModel_mfderiv_similarity c hc A b x w

variable (p) in
/-- `(e₀, 0) ∈ ℝⁿ × ℝ`. -/
def v0 : Amb p := WithLp.toLp 2 (e0 p, (0 : ℝ))

theorem norm_v0 : ‖v0 p‖ = 1 := by
  have h : ‖v0 p‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [v0, norm_e0]
  nlinarith [norm_nonneg (v0 p)]

theorem odet_r1 (x : UH p) :
    odet (TauCeti.UpperHalfSpace.similarity 1 one_pos (r1 p) 0) x = -1 := by
  have he : (jet (TauCeti.UpperHalfSpace.similarity 1 one_pos (r1 p) 0) x : Amb p →ₗ[ℝ] Amb p) =
      ((ℝ ∙ v0 p)ᗮ.reflection : Amb p ≃ₗᵢ[ℝ] Amb p).toLinearEquiv.toLinearMap := by
    ext y
    change jet _ x y = _
    rw [jet_similarity, one_smul]
    change _ = (ℝ ∙ v0 p)ᗮ.reflection y
    rw [refl_unit_apply_gen norm_v0]
    refine amb_ext ?_ ?_
    · simp only [WithLp.sub_fst, WithLp.smul_fst]
      rw [WithLp.prod_inner_apply]
      simp only [v0, r1]
      simp only [WithLp.toLp_fst, inner_zero_left, add_zero]
      exact refl_unit_apply norm_e0 _
    · rw [WithLp.prod_inner_apply]
      simp [v0]
  have hfin : Module.finrank ℝ ((ℝ ∙ v0 p)ᗮᗮ) = 1 := by
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton]
    intro h0; have := norm_v0 (p := p); rw [h0, norm_zero] at this; exact zero_ne_one this
  rw [odet, he]
  have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v0 p)ᗮ
  rw [hfin, pow_one] at this
  exact this

theorem r1_not_mem : TauCeti.UpperHalfSpace.similarity 1 one_pos (r1 p) 0 ∉ IsomPlus p := by
  intro h
  obtain ⟨x⟩ : Nonempty (UH p) :=
    ⟨TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)⟩
  have := h x
  rw [odet_r1] at this
  norm_num at this

/-! ### Surjectivity onto `Isom⁺` -/

/-- The linear isometries of `ℝⁿ` act on `ℋ^{n+1}` as the similarities `(x, t) ↦ (A x, t)`. -/
def rotHom : (ET p ≃ₗᵢ[ℝ] ET p) →* TauCeti.Isom 𝓘(ℝ, Amb p) (UH p) where
  toFun A := TauCeti.UpperHalfSpace.similarity 1 one_pos A 0
  map_one' := TauCeti.UpperHalfSpace.similarity_one
  map_mul' A B := isom_ext fun z => by
    rw [TauCeti.RiemannianIsometry.mul_apply, TauCeti.UpperHalfSpace.coe_similarity_apply,
      TauCeti.UpperHalfSpace.coe_similarity_apply, TauCeti.UpperHalfSpace.coe_similarity_apply]
    refine amb_ext ?_ ?_ <;> simp

theorem rotHom_apply (A : ET p ≃ₗᵢ[ℝ] ET p) :
    rotHom A = TauCeti.UpperHalfSpace.similarity 1 one_pos A 0 := rfl

theorem sl2Range_le : (sl2Hom (p := p)).range ≤ IsomPlus p := by
  rintro _ ⟨g, rfl⟩; exact mobiusIsom_mem _

theorem range_psl2Hom : (psl2Hom (p := p)).range = (sl2Hom (p := p)).range := by
  ext Φ
  constructor
  · rintro ⟨γ, rfl⟩
    induction γ using QuotientGroup.induction_on with
    | H g => exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩

theorem sim_refl_mem (c : ℝ) (hc : 0 < c) (b : ET p) :
    TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ (ET p)) b ∈ (sl2Hom (p := p)).range := by
  have h : TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ (ET p)) b =
      TauCeti.UpperHalfSpace.similarity 1 one_pos (.refl ℝ (ET p)) b *
        TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ (ET p)) 0 := by
    refine isom_ext fun z => ?_
    rw [TauCeti.RiemannianIsometry.mul_apply, TauCeti.UpperHalfSpace.coe_similarity_apply,
      TauCeti.UpperHalfSpace.coe_similarity_apply, TauCeti.UpperHalfSpace.coe_similarity_apply]
    refine amb_ext ?_ ?_ <;> simp
  rw [h, ← sl2Hom_trans, ← sl2Hom_dil hc]
  exact mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩

theorem refl_congr {K K' : Submodule ℝ (ET p)} (h : K = K') [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] : K.reflection = K'.reflection := by
  subst h; rfl

theorem rot_gen_mem (w : ET p) (hw : w ≠ 0) :
    rotHom ((ℝ ∙ w)ᗮ.reflection * r1 p) ∈ (sl2Hom (p := p)).range := by
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hs : (ℝ ∙ w) = (ℝ ∙ (‖w‖⁻¹ • w)) :=
    (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hw))) w).symm
  have hrefl : (ℝ ∙ w)ᗮ.reflection = (ℝ ∙ (‖w‖⁻¹ • w))ᗮ.reflection := by
    have hK : (ℝ ∙ w)ᗮ = (ℝ ∙ (‖w‖⁻¹ • w))ᗮ := by rw [hs]
    exact refl_congr hK
  rw [hrefl, rotHom_apply, LinearIsometryEquiv.mul_def, ← sl2Hom_rot _ hn]
  exact ⟨_, rfl⟩

theorem refl_zero : (ℝ ∙ (0 : ET p))ᗮ.reflection = 1 := by
  ext h
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp

/-- Every product of reflections `P` of `ℝⁿ` has `P` or `r₁ P` acting through `SL₂(C_n)`. -/
theorem list_mem (l : List (ET p)) :
    rotHom (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod ∈ (sl2Hom (p := p)).range ∨
      rotHom (r1 p * (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod) ∈ (sl2Hom (p := p)).range := by
  induction l with
  | nil => left; rw [List.map_nil, List.prod_nil, map_one]; exact one_mem _
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons]
    set P := (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    by_cases hw : w = 0
    · rw [hw, refl_zero, one_mul]; exact ih
    have hg := rot_gen_mem w hw
    have hr1 : r1 p * r1 p = 1 := Submodule.reflection_mul_reflection _
    have hrw : (ℝ ∙ w)ᗮ.reflection * (ℝ ∙ w)ᗮ.reflection = 1 :=
      Submodule.reflection_mul_reflection _
    rcases ih with h | h
    · right
      have e : r1 p * ((ℝ ∙ w)ᗮ.reflection * P) = ((ℝ ∙ w)ᗮ.reflection * r1 p)⁻¹ * P := by
        rw [mul_inv_rev, Submodule.reflection_inv,
          show (r1 p)⁻¹ = r1 p from Submodule.reflection_inv, mul_assoc]
      rw [e, map_mul, map_inv]
      exact mul_mem (inv_mem hg) h
    · left
      have e : (ℝ ∙ w)ᗮ.reflection * P = ((ℝ ∙ w)ᗮ.reflection * r1 p) * (r1 p * P) := by
        rw [mul_assoc, ← mul_assoc (r1 p), hr1, one_mul]
      rw [e, map_mul]
      exact mul_mem hg h

/-- An orientation-preserving similarity `(x, t) ↦ (c A x + b, c t)` is induced by `SL₂(C_n)`. -/
theorem sim_mem {c : ℝ} (hc : 0 < c) (A : ET p ≃ₗᵢ[ℝ] ET p) (b : ET p)
    (h : TauCeti.UpperHalfSpace.similarity c hc A b ∈ IsomPlus p) :
    TauCeti.UpperHalfSpace.similarity c hc A b ∈ (sl2Hom (p := p)).range := by
  have hdec : TauCeti.UpperHalfSpace.similarity c hc A b =
      TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ (ET p)) b * rotHom A := by
    refine isom_ext fun z => ?_
    rw [TauCeti.RiemannianIsometry.mul_apply, rotHom_apply,
      TauCeti.UpperHalfSpace.coe_similarity_apply, TauCeti.UpperHalfSpace.coe_similarity_apply,
      TauCeti.UpperHalfSpace.coe_similarity_apply]
    refine amb_ext ?_ ?_ <;> simp
  have hS := sim_refl_mem c hc b
  have hA : rotHom A ∈ IsomPlus p := by
    have : rotHom A = (TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ (ET p)) b)⁻¹ *
        TauCeti.UpperHalfSpace.similarity c hc A b := by rw [hdec, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem (sl2Range_le hS)) h
  obtain ⟨l, -, hl⟩ := A.reflections_generate_dim
  rcases list_mem l with h1 | h1
  · rw [hdec, hl]; exact mul_mem hS h1
  · exfalso
    rw [← hl] at h1
    have : rotHom (r1 p) = rotHom (r1 p * A) * (rotHom A)⁻¹ := by
      rw [map_mul, mul_inv_cancel_right]
    exact r1_not_mem (by rw [← rotHom_apply, this]; exact mul_mem (sl2Range_le h1) (inv_mem hA))

/-- Surjectivity: every orientation-preserving isometry is induced by `SL₂(C_n)`. -/
theorem isomPlus_le : IsomPlus p ≤ (sl2Hom (p := p)).range := by
  intro Φ hΦ
  rcases TauCeti.UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity Φ with
    ⟨c, hc, A, b, rfl⟩ | ⟨a, R, hR, c, hc, A, b, rfl⟩
  · exact sim_mem hc A b hΦ
  · set J := sl2Hom (mkSL2 _ (isSL2_SM (p := p)))
    have hJ : J ∈ (sl2Hom (p := p)).range := ⟨_, rfl⟩
    have hinv0 : TauCeti.UpperHalfSpace.inversion (0 : ET p) 1 one_ne_zero =
        J * (TauCeti.UpperHalfSpace.similarity 1 one_pos (r1 p) 0)⁻¹ := by
      have hJS : J = _ := sl2Hom_S
      rw [hJS, mul_inv_cancel_right]
    obtain ⟨c', hc', A', b', hS⟩ : ∃ (c' : ℝ) (hc' : 0 < c') (A' : ET p ≃ₗᵢ[ℝ] ET p) (b' : ET p),
        (TauCeti.UpperHalfSpace.similarity 1 one_pos (r1 p) 0)⁻¹ *
          TauCeti.UpperHalfSpace.similarity 1 one_pos (.refl ℝ (ET p)) (-a) *
            TauCeti.UpperHalfSpace.similarity c hc A b =
          TauCeti.UpperHalfSpace.similarity c' hc' A' b' := by
      rw [TauCeti.UpperHalfSpace.similarity_inv, TauCeti.UpperHalfSpace.similarity_mul_similarity,
        TauCeti.UpperHalfSpace.similarity_mul_similarity]
      exact ⟨_, _, _, _, rfl⟩
    set T := TauCeti.UpperHalfSpace.similarity (R ^ 2) (sq_pos_of_ne_zero hR) (.refl ℝ (ET p)) a
    have hT := sim_refl_mem (R ^ 2) (sq_pos_of_ne_zero hR) a
    have hΦ' : TauCeti.UpperHalfSpace.inversion a R hR * TauCeti.UpperHalfSpace.similarity c hc A b
        = T * J * TauCeti.UpperHalfSpace.similarity c' hc' A' b' := by
      rw [TauCeti.UpperHalfSpace.inversion_eq_similarity_mul_inversion_mul_similarity, hinv0, ← hS]
      simp only [T, mul_assoc]
    rw [hΦ'] at hΦ ⊢
    have hS' : TauCeti.UpperHalfSpace.similarity c' hc' A' b' ∈ IsomPlus p := by
      have : TauCeti.UpperHalfSpace.similarity c' hc' A' b' =
          (T * J)⁻¹ * (T * J * TauCeti.UpperHalfSpace.similarity c' hc' A' b') := by
        rw [inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem (sl2Range_le (mul_mem hT hJ))) hΦ
    exact mul_mem (mul_mem hT hJ) (sim_mem hc' A' b' hS')

/-- **`PSL₂(C_n)` is the group of orientation-preserving isometries**: the image of
`psl2Hom` is `Isom⁺(ℋ^{n+1})`. -/
theorem range_psl2Hom_eq : (psl2Hom (p := p)).range = IsomPlus p := by
  rw [range_psl2Hom]
  exact le_antisymm sl2Range_le isomPlus_le

variable (p) in
/-- **`thm:isometries-and-mobius`, item 5** (auto tex line 3905, label
`thm:isometries-and-mobius`; proof line 3934): "`PSL₂(C_n) ≅ … ≅ Isom(ℋ^{n+1})°`", with
`Isom(ℋ^{n+1})°` realized as the orientation-preserving subgroup `IsomPlus p`
(`det dΦ_x > 0`), see the module docstring. The isomorphism is
`[g] ↦ (x ↦ (ax+b)(cx+d)^{-1})` (`psl2EquivIsomPlus_mk`).

Divergences: `IsomPlus` replaces the topological identity component (no topology on Tau Ceti's
`Isom`); `ℋ^{n+1}` is Tau Ceti's `UpperHalfSpace ℝⁿ`; `n = p + 1 ≥ 1`. -/
def psl2EquivIsomPlus : PSL2 p ≃* IsomPlus p :=
  (MonoidHom.ofInjective (psl2Hom_injective (p := p))).trans
    (MulEquiv.subgroupCongr range_psl2Hom_eq)

theorem psl2EquivIsomPlus_mk (g : SL2 p) :
    (psl2EquivIsomPlus p (g : PSL2 p) : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p)) = sl2Hom g := rfl

attribute [local instance] topGL isTopologicalGroup_GL

variable (p) in
/-- **`thm:isometries-and-mobius`, item 5, the composite** (auto tex line 3905):
`SO_{1,n+1}(ℝ)° ≃* Isom⁺(ℋ^{n+1})`, as `psl2EquivSO⁻¹` followed by `psl2EquivIsomPlus`.
Divergences: those of `IsometriesItem5.psl2EquivSO` (the form `Q = -|w|² + yz - x²`, matrix
topology) and of `psl2EquivIsomPlus` (`Isom⁺` for `Isom°`). -/
def soEquivIsomPlus : Subgroup.connectedComponentOfOne (SO p) ≃* IsomPlus p :=
  (psl2EquivSO (p := p)).symm.trans (psl2EquivIsomPlus p)

end CliffAuto.Mobius.IsometriesIsomH
