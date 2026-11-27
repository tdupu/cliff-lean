import CliffAuto.Mobius.Isometries
import CliffAuto.Mobius.IsometriesItem5
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# `thm:isometries-and-mobius`, item 1, as a Riemannian statement

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:isometries-and-mobius` (line 3899), item 1 (line 3901), with the definition of the Clifford
uniformization `ℋ^{n+1}` (line 3889, `ds = |dx|/x_n`):

> 1. If `g = (a b; c d) ∈ GL₂(C_n)` and `Δ(g) > 0`, then `x ↦ (ax+b)(cx+d)^{-1}` restricts to an
>    isometry of `ℋ^{n+1}`.

`CliffAuto/Mobius/Isometries.lean` (`item1`) proves this in metric-tensor form. This file
promotes it to a statement about a genuine Riemannian manifold: Tau Ceti's upper half-space
model `TauCeti.UpperHalfSpace ℝⁿ ⊂ ℝⁿ × ℝ` with the metric `(‖dx‖² + dt²)/t²`.

## Main declarations

* `toAmb : V_{n+1} ≃ₗ ℝⁿ × ℝ`, `x ↦ ((x_0, …, x_{n-1}), x_n)`, with `norm_toAmb`
  (`‖toAmb x‖ = |x|`) and `hypHomeo : {x ∈ V_{n+1} | x_n > 0} ≃ₜ UpperHalfSpace ℝⁿ` — task (1):
  the workspace's `ℋ^{n+1}` is identified with Tau Ceti's model, the metric
  `(dx_0² + ⋯ + dx_n²)/x_n²` going to `(‖dx‖² + dt²)/t²`.
* `PosGL2 p`: `g ∈ GL₂(C_n)` with a real `Δ(g) > 0`.
* `mobMap g`: the Möbius map on `UpperHalfSpace ℝⁿ`; `coe_mobMap_eq`, `mobMap_hypHomeo`: it is
  `x ↦ (ax+b)(cx+d)^{-1}` in coordinates; `contMDiff_mobMap` (smooth of every order, analytic
  included); `inner_mfderiv_mobMap` (its differential preserves the hyperbolic metric).
* `mobiusIsom g : TauCeti.Isom 𝓘(ℝ, ℝⁿ × ℝ) (UpperHalfSpace ℝⁿ)` — task (2), an element of Tau
  Ceti's isometry group; `riemannianEDist_mobiusIsom` (it preserves the Riemannian distance).
* `item1_riemannian` — the main theorem (item 1).
* `sl2Hom : SL₂(C_n) →* Isom(UpperHalfSpace ℝⁿ)`, `sl2Hom_eq_one_iff` (kernel `{±1}`, from
  `Isometries.item5_kernel`), `psl2Hom : PSL₂(C_n) →* Isom(UpperHalfSpace ℝⁿ)` and
  `psl2Hom_injective` — task (3).

## Not formalized

Surjectivity of `psl2Hom` onto the identity component `Isom(ℋ^{n+1})°` (item 5, second
isomorphism). Tau Ceti has the ingredients in modules not built in this workspace:
`TauCeti.RiemannianIsometry.ext_of_mfderiv_eq` (`Isometry/Ext.lean`: an isometry of a connected
manifold is determined by its 1-jet) and
`TauCeti.UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity`
(`Isometry/UpperHalfSpace.lean`: every isometry of `UpperHalfSpace E`, `E` finite-dimensional,
is a similarity or an inversion composed with a similarity). No topology on `Isom` is used.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 65) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Mobius.IsometriesRiemannian

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Representability.SymSpace
open CliffAuto.Mobius.IsometriesItem5
open Bundle Manifold
open scoped Manifold ContDiff

variable {p : ℕ}

/-! ### The identification `ℋ^{n+1} ≅ UpperHalfSpace ℝⁿ` -/

variable (p) in
/-- The horizontal factor `ℝⁿ` (`n = p + 1`) of Tau Ceti's model `ℝⁿ × ℝ`. -/
abbrev ET := EuclideanSpace ℝ (Fin (p + 1))

variable (p) in
/-- The Euclidean space `ℝⁿ × ℝ` (`L²` product) containing Tau Ceti's upper half-space. -/
abbrev Amb := WithLp 2 (ET p × ℝ)

variable (p) in
/-- Tau Ceti's upper half-space model of `ℍ^{n+1}`, `n = p + 1`. -/
abbrev UH := TauCeti.UpperHalfSpace (ET p)

/-- The coordinate identification `V_{n+1} ≅ ℝⁿ × ℝ`,
`x = x_0 + x_1 i_1 + ⋯ + x_n i_n ↦ ((x_0, …, x_{n-1}), x_n)`. -/
def toAmb : E (p + 1) ≃ₗ[ℝ] Amb p where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons x.1 (fun j : Fin p => x.2 j.castSucc) :
    Fin (p + 1) → ℝ), x.2 (Fin.last p))
  invFun z := ((WithLp.ofLp z).1 0,
    Fin.snoc (fun j : Fin p => (WithLp.ofLp z).1 j.succ) (WithLp.ofLp z).2)
  map_add' x y := by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
    · refine PiLp.ext fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  map_smul' c x := by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
    · refine PiLp.ext fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  left_inv x := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv z := by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
    · refine PiLp.ext fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp

/-! Instances, stated explicitly: the default search for them times out here. -/

instance instCSMulAmb : ContinuousSMul ℝ (Amb p) := IsBoundedSMul.continuousSMul
instance instCSMulE : ContinuousSMul ℝ (E (p + 1)) := IsBoundedSMul.continuousSMul

/-- `toAmb` as a continuous linear equivalence. -/
def toAmbL : E (p + 1) ≃L[ℝ] Amb p := (toAmb (p := p)).toContinuousLinearEquiv

theorem toAmbL_apply (x : E (p + 1)) : toAmbL x = toAmb x := rfl

theorem toAmbL_symm_apply (z : Amb p) : toAmbL.symm z = toAmb.symm z := rfl

theorem toAmb_snd (x : E (p + 1)) : (toAmb x).snd = x.2 (Fin.last p) := rfl

theorem toAmb_fst (x : E (p + 1)) : (toAmb x).fst =
    WithLp.toLp 2 (Fin.cons x.1 (fun j : Fin p => x.2 j.castSucc) : Fin (p + 1) → ℝ) := rfl

theorem toAmb_symm_last (z : Amb p) : (toAmb.symm z).2 (Fin.last p) = z.snd := by
  change (Fin.snoc (fun j : Fin p => (WithLp.ofLp z).1 j.succ) (WithLp.ofLp z).2 :
    Fin (p + 1) → ℝ) (Fin.last p) = _
  rw [Fin.snoc_last]; rfl

/-- `toAmb` is an isometry from the Euclidean norm `|x|` of `V_{n+1}` to the `L²` norm. -/
theorem norm_toAmb (y : E (p + 1)) : ‖toAmb y‖ = eNorm y := by
  have h : ‖toAmb y‖ ^ 2 = y.1 ^ 2 + Q (p + 1) y.2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, toAmb_fst, toAmb_snd, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ, Q_apply, Fin.sum_univ_castSucc, Real.norm_eq_abs, sq_abs]
    simp [sq, add_assoc]
  rw [eNorm, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem eNorm_toAmb_symm (z : Amb p) : eNorm (toAmb.symm z) = ‖z‖ := by
  rw [← norm_toAmb, LinearEquiv.apply_symm_apply]

theorem pos_symm (x : UH p) : 0 < (toAmb.symm (x : Amb p)).2 (Fin.last p) := by
  rw [toAmb_symm_last, TauCeti.UpperHalfSpace.snd_coe]; exact TauCeti.UpperHalfSpace.height_pos x

variable (p) in
/-- **The identification** of the workspace's `ℋ^{n+1} = {x ∈ V_{n+1} : x_n > 0}` with Tau Ceti's
upper half-space `UpperHalfSpace ℝⁿ`, as a homeomorphism (restriction of the linear isometry
`toAmb`). -/
def hypHomeo : {x : E (p + 1) // 0 < x.2 (Fin.last p)} ≃ₜ UH p where
  toFun x := TauCeti.UpperHalfSpace.mk (toAmb x.1) (by rw [toAmb_snd]; exact x.2)
  invFun z := ⟨toAmb.symm z, pos_symm z⟩
  left_inv x := Subtype.ext (toAmb.symm_apply_apply x.1)
  right_inv z := TauCeti.UpperHalfSpace.ext (toAmb.apply_symm_apply (z : Amb p) :)
  continuous_toFun := by
    change Continuous fun x : {x : E (p + 1) // 0 < x.2 (Fin.last p)} =>
      (⟨toAmbL x.1, by rw [toAmbL_apply, TauCeti.mem_upperHalfSpaceOpens, toAmb_snd]; exact x.2⟩ :
        TauCeti.upperHalfSpaceOpens (ET p))
    exact (toAmbL.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    change Continuous fun z : UH p =>
      (⟨toAmbL.symm (z : Amb p), pos_symm z⟩ : {x : E (p + 1) // 0 < x.2 (Fin.last p)})
    exact (toAmbL.symm.continuous.comp TauCeti.UpperHalfSpace.contMDiff_coe.continuous).subtype_mk _

theorem coe_hypHomeo (x : {x : E (p + 1) // 0 < x.2 (Fin.last p)}) :
    (hypHomeo p x : Amb p) = toAmb x.1 := rfl

theorem height_hypHomeo (x : {x : E (p + 1) // 0 < x.2 (Fin.last p)}) :
    TauCeti.UpperHalfSpace.height (hypHomeo p x) = x.1.2 (Fin.last p) := rfl

/-! ### Instances needed below (declared before the normed structure on `C_n` is activated) -/


/-! ### Polarization -/

/-- A linear map multiplying all norms by `s` multiplies inner products by `s ^ 2`. -/
theorem inner_map_of_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V →L[ℝ] V) (s : ℝ) (h : ∀ u, ‖L u‖ = s * ‖u‖) (u v : V) :
    inner ℝ (L u) (L v) = s ^ 2 * inner ℝ u v := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v, ← map_add,
    h, h, h]
  ring

attribute [local instance] normedRingC normedAlgebraC completeSpaceC

-- Instance search for the Riemannian structure on tangent spaces is slow in this environment.
set_option synthInstance.maxHeartbeats 100000

/-! ### The Möbius map on the ambient space -/

variable (p) in
/-- A linear left inverse of `vec : V_{n+1} → C_{n+1}`. -/
def vecInv : C (p + 1) →ₗ[ℝ] E (p + 1) :=
  Classical.choose ((vec (p + 1)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (CliffAuto.Domains.BubbleDomain.vec_injective (p + 1))))

theorem vecInv_vec (y : E (p + 1)) : vecInv p (vec (p + 1) y) = y :=
  LinearMap.congr_fun (Classical.choose_spec ((vec (p + 1)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (CliffAuto.Domains.BubbleDomain.vec_injective (p + 1))))) y

variable (p) in
/-- `vecInv` as a continuous linear map. -/
def vecInvL : C (p + 1) →L[ℝ] E (p + 1) := LinearMap.toContinuousLinearMap (vecInv p)

theorem vecInvL_apply (z : C (p + 1)) : vecInvL p z = vecInv p z := rfl

/-- The Möbius map `x ↦ (ax+b)(cx+d)^{-1}`, read in the coordinates `ℝⁿ × ℝ`. -/
def ambMap (G : Matrix (Fin 2) (Fin 2) (C (p + 1))) (z : Amb p) : Amb p :=
  toAmbL (vecInvL p (gmap G (toAmbL.symm z)))

/-- The derivative of `ambMap` in the coordinates `ℝⁿ × ℝ`. -/
def dAmb (G : Matrix (Fin 2) (Fin 2) (C (p + 1))) (z : Amb p) : Amb p →L[ℝ] Amb p :=
  (toAmbL (p := p) : E (p + 1) →L[ℝ] Amb p).comp ((vecInvL p).comp
    ((dmap G ((toAmbL (p := p)).symm z)).comp
      ((toAmbL (p := p)).symm : Amb p →L[ℝ] E (p + 1))))

theorem dAmb_apply (G : Matrix (Fin 2) (Fin 2) (C (p + 1))) (z u : Amb p) :
    dAmb G z u = toAmb (vecInv p (dmap G (toAmb.symm z) (toAmb.symm u))) := rfl

theorem ambMap_toAmb (G : Matrix (Fin 2) (Fin 2) (C (p + 1))) {w y : E (p + 1)}
    (h : vec (p + 1) y = gmap G w) : ambMap G (toAmb w) = toAmb y := by
  change toAmb (vecInv p (gmap G (toAmb.symm (toAmb w)))) = toAmb y
  rw [LinearEquiv.symm_apply_apply, ← h, vecInv_vec]

theorem ambMap_eq (G : Matrix (Fin 2) (Fin 2) (C (p + 1))) {z : Amb p} {y : E (p + 1)}
    (h : vec (p + 1) y = gmap G (toAmb.symm z)) : ambMap G z = toAmb y := by
  have := ambMap_toAmb G h
  rwa [LinearEquiv.apply_symm_apply] at this

theorem hasFDerivAt_ambMap {G : Matrix (Fin 2) (Fin 2) (C (p + 1))} {z : Amb p}
    (h : HasFDerivAt (gmap G) (dmap G (toAmb.symm z)) (toAmb.symm z)) :
    HasFDerivAt (ambMap G) (dAmb G z) z := by
  have h1 := (toAmbL (p := p)).symm.hasFDerivAt (x := z)
  have h2 := HasFDerivAt.comp z (g := gmap G) h h1
  exact ((toAmbL (p := p) : E (p + 1) →L[ℝ] Amb p).comp (vecInvL p)).hasFDerivAt.comp z h2

theorem contDiffAt_gmap {G : Matrix (Fin 2) (Fin 2) (C (p + 1))} {x : E (p + 1)}
    (hw : IsUnit (G 1 0 * vec (p + 1) x + G 1 1)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (gmap G) x := by
  have hv : ContDiff ℝ n (fun y : E (p + 1) => vec (p + 1) y) :=
    (LinearMap.toContinuousLinearMap (vec (p + 1))).contDiff
  have h1 : ContDiff ℝ n (fun y => G 0 0 * vec (p + 1) y + G 0 1) :=
    (contDiff_const.mul hv).add contDiff_const
  have h2 : ContDiff ℝ n (fun y => G 1 0 * vec (p + 1) y + G 1 1) :=
    (contDiff_const.mul hv).add contDiff_const
  obtain ⟨u, hu⟩ := hw
  have h3 : ContDiffAt ℝ n Ring.inverse (G 1 0 * vec (p + 1) x + G 1 1) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  have h4 := h3.comp x h2.contDiffAt
  exact h1.contDiffAt.mul h4

theorem contDiffAt_ambMap {G : Matrix (Fin 2) (Fin 2) (C (p + 1))} {z : Amb p}
    (hw : IsUnit (G 1 0 * vec (p + 1) (toAmb.symm z) + G 1 1)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (ambMap G) z := by
  have h1 := (contDiffAt_gmap hw (n := n)).comp z (toAmbL (p := p)).symm.contDiff.contDiffAt
  exact (((toAmbL (p := p) : E (p + 1) →L[ℝ] Amb p).comp (vecInvL p)).contDiff.contDiffAt).comp z h1

/-! ### Elements of `GL₂(C_n)` with positive pseudodeterminant -/

variable (p) in
/-- `g ∈ GL₂(C_n)` together with a real `Δ(g) > 0`. -/
structure PosGL2 where
  /-- The matrix `g = (a b; c d)`. -/
  M : Matrix (Fin 2) (Fin 2) (C p)
  mem : M ∈ glgGL2 (Q p)
  /-- The pseudodeterminant `Δ(g)`. -/
  det : ℝ
  pseudodet_eq : pseudodet (Q p) M = algebraMap ℝ (C p) det
  det_pos : 0 < det

namespace PosGL2

/-- `g` acting on `C_{n+1} ⊃ C_n`. -/
abbrev G (g : PosGL2 p) : Matrix (Fin 2) (Fin 2) (C (p + 1)) := g.M.map (incl p 1)

theorem exists_inv (g : PosGL2 p) : ∃ g' : PosGL2 p,
    (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      ∃ y : E (p + 1), vec (p + 1) y = gmap g.G x ∧ 0 < y.2 (Fin.last p) ∧
        gmap g'.G y = vec (p + 1) x) ∧
    (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      ∃ y : E (p + 1), vec (p + 1) y = gmap g'.G x ∧ 0 < y.2 (Fin.last p) ∧
        gmap g.G y = vec (p + 1) x) := by
  obtain ⟨-, g', hg', Δ', hΔ', hpd', h1, h2⟩ := item1 g.mem g.pseudodet_eq g.det_pos
  exact ⟨⟨g', hg', Δ', hpd', hΔ'⟩, h1, h2⟩

/-- An inverse of `g` on `ℋ^{n+1}` (`Δ(g)⁻¹ Adj(g)`, chosen). -/
def inv (g : PosGL2 p) : PosGL2 p := Classical.choose g.exists_inv

theorem inv_spec (g : PosGL2 p) :
    (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      ∃ y : E (p + 1), vec (p + 1) y = gmap g.G x ∧ 0 < y.2 (Fin.last p) ∧
        gmap g.inv.G y = vec (p + 1) x) ∧
    (∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      ∃ y : E (p + 1), vec (p + 1) y = gmap g.inv.G x ∧ 0 < y.2 (Fin.last p) ∧
        gmap g.G y = vec (p + 1) x) := Classical.choose_spec g.exists_inv

end PosGL2

/-! ### The Möbius isometry of `UpperHalfSpace ℝⁿ` -/

/-- The Möbius map of `g` as a self-map of `UpperHalfSpace ℝⁿ`. -/
def mobMap (g : PosGL2 p) (x : UH p) : UH p :=
  TauCeti.UpperHalfSpace.mk (ambMap g.G x) (by
    obtain ⟨-, y, hy, hyn, -⟩ := item1_point g.mem g.pseudodet_eq g.det_pos _ (pos_symm x)
    rw [ambMap_eq g.G hy, toAmb_snd]; exact hyn)

theorem coe_mobMap (g : PosGL2 p) (x : UH p) : (mobMap g x : Amb p) = ambMap g.G x := rfl

/-- **The Möbius map in coordinates.** If `y = g(x')` (`x' = toAmb⁻¹ x`), then `g x = toAmb y`. -/
theorem coe_mobMap_eq (g : PosGL2 p) (x : UH p) {y : E (p + 1)}
    (hy : vec (p + 1) y = gmap g.G (toAmb.symm (x : Amb p))) :
    (mobMap g x : Amb p) = toAmb y := ambMap_eq g.G hy

theorem mobMap_hypHomeo (g : PosGL2 p) (x : {x : E (p + 1) // 0 < x.2 (Fin.last p)})
    {y : E (p + 1)} (hy : vec (p + 1) y = gmap g.G x.1) :
    (mobMap g (hypHomeo p x) : Amb p) = toAmb y := ambMap_toAmb g.G hy

theorem comp_coe_mobMap (g : PosGL2 p) :
    TauCeti.UpperHalfSpace.coe ∘ mobMap g = ambMap g.G ∘ TauCeti.UpperHalfSpace.coe := rfl

theorem contMDiff_mobMap (g : PosGL2 p) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) n (mobMap g) := by
  refine TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.1 ?_
  intro x
  have hw := (item1_point g.mem g.pseudodet_eq g.det_pos _ (pos_symm x)).1
  have h : ContDiffAt ℝ n (ambMap g.G) (x : Amb p) := contDiffAt_ambMap hw
  rw [comp_coe_mobMap]
  exact h.contMDiffAt.comp x ((TauCeti.UpperHalfSpace.contMDiff_coe x).of_le le_top)

theorem inner_mfderiv_mobMap (g : PosGL2 p) (x : UH p)
    (v w : TangentSpace 𝓘(ℝ, Amb p) x) :
    inner ℝ (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (mobMap g) x v)
      (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (mobMap g) x w) = inner ℝ v w := by
  obtain ⟨-, y, hy, hyn, hD, hnorm⟩ := item1_point g.mem g.pseudodet_eq g.det_pos _ (pos_symm x)
  have hA : HasFDerivAt (ambMap g.G) (dAmb g.G x) (x : Amb p) := hasFDerivAt_ambMap hD
  have hf : MDifferentiableAt 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (mobMap g) x :=
    ((contMDiff_mobMap g (n := 1)) x).mdifferentiableAt one_ne_zero
  have hheight : TauCeti.UpperHalfSpace.height (mobMap g x) = y.2 (Fin.last p) := by
    rw [← TauCeti.UpperHalfSpace.snd_coe, coe_mobMap_eq g x hy, toAmb_snd]
  have hx0 := TauCeti.UpperHalfSpace.height_pos x
  have hxl : (toAmb.symm (x : Amb p)).2 (Fin.last p) = TauCeti.UpperHalfSpace.height x := by
    rw [toAmb_symm_last, TauCeti.UpperHalfSpace.snd_coe]
  have hscale : ∀ u : Amb p, ‖dAmb g.G x u‖ =
      (y.2 (Fin.last p) / TauCeti.UpperHalfSpace.height x) * ‖u‖ := by
    intro u
    obtain ⟨y', hy', hn'⟩ := hnorm (toAmb.symm u)
    rw [dAmb_apply, ← hy', vecInv_vec, norm_toAmb, ← eNorm_toAmb_symm u]
    rw [hxl] at hn'
    field_simp at hn' ⊢
    linarith
  rw [TauCeti.UpperHalfSpace.inner_def, TauCeti.UpperHalfSpace.inner_def,
    TauCeti.UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hf hA (comp_coe_mobMap g),
    TauCeti.UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hf hA (comp_coe_mobMap g),
    inner_map_of_norm _ _ hscale, hheight]
  field_simp

theorem mobMap_left_inv (g g' : PosGL2 p)
    (h : ∀ x : E (p + 1), 0 < x.2 (Fin.last p) →
      ∃ y : E (p + 1), vec (p + 1) y = gmap g.G x ∧ 0 < y.2 (Fin.last p) ∧
        gmap g'.G y = vec (p + 1) x) (x : UH p) :
    mobMap g' (mobMap g x) = x := by
  obtain ⟨y, hy, -, hy'⟩ := h _ (pos_symm x)
  refine TauCeti.UpperHalfSpace.ext ?_
  rw [coe_mobMap, coe_mobMap_eq g x hy, ambMap_toAmb g'.G hy'.symm, LinearEquiv.apply_symm_apply]

/-- **The Möbius isometry** `x ↦ (ax+b)(cx+d)^{-1}` of `UpperHalfSpace ℝⁿ`, for
`g ∈ GL₂(C_n)` with `Δ(g) > 0`, as an element of Tau Ceti's isometry group. -/
def mobiusIsom (g : PosGL2 p) : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p) where
  toFun := mobMap g
  invFun := mobMap g.inv
  left_inv := mobMap_left_inv g g.inv g.inv_spec.1
  right_inv := mobMap_left_inv g.inv g g.inv_spec.2
  contMDiff_toFun := contMDiff_mobMap g
  contMDiff_invFun := contMDiff_mobMap g.inv
  inner_mfderiv' x v w := by
    change inner ℝ (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (mobMap g) x v)
      (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (mobMap g) x w) = inner ℝ v w
    exact inner_mfderiv_mobMap g x v w

theorem mobiusIsom_apply (g : PosGL2 p) (x : UH p) : mobiusIsom g x = mobMap g x := rfl

/-- A Möbius isometry preserves the Riemannian (extended) distance of `UpperHalfSpace ℝⁿ`. -/
theorem riemannianEDist_mobiusIsom (g : PosGL2 p) (x y : UH p) :
    Manifold.riemannianEDist 𝓘(ℝ, Amb p) (mobiusIsom g x) (mobiusIsom g y) =
      Manifold.riemannianEDist 𝓘(ℝ, Amb p) x y :=
  TauCeti.RiemannianIsometry.riemannianEDist_eq (mobiusIsom g) x y

/-- **`thm:isometries-and-mobius`, item 1, Riemannian form** (auto tex
`cliff-revised-revision-01-auto.tex`, label `thm:isometries-and-mobius`, line 3901):

> If `g = (a b; c d) ∈ GL₂(C_n)` and `Δ(g) > 0`, then `x ↦ (ax+b)(cx+d)^{-1}` restricts to an
> isometry of `ℋ^{n+1}`.

Statement: there is `Φ ∈ Isom(UpperHalfSpace ℝⁿ)` (Tau Ceti's group of `C^∞` diffeomorphisms
with `C^∞` inverse whose differential preserves the metric) such that
(a) under `hypHomeo : ℋ^{n+1} ≃ₜ UpperHalfSpace ℝⁿ`, `Φ` is `x ↦ (ax+b)(cx+d)^{-1}`: for every
    `x ∈ ℋ^{n+1}`, `g(x) = y ∈ ℋ^{n+1}` and `Φ(x) = y`;
(b) `Φ` preserves the hyperbolic metric `(‖dx‖² + dt²)/t²` on tangent vectors;
(c) `Φ` preserves the Riemannian distance.

Conventions: `C_n = C p`, `n = p + 1 ≥ 1`; `GL₂(C_n) = glgGL2 (Q p)`; `Δ(g)` is a real `Δ` with
`pseudodet g = Δ` (`hΔ`); `g` acts through `C_n ⊂ C_{n+1}` (`g.map (incl p 1)`), `gmap` uses
`Ring.inverse`. `ℋ^{n+1}` (the tex's `{x ∈ V_{n+1} : x_n > 0}` with `ds = |dx|/x_n`) is
Tau Ceti's `UpperHalfSpace (EuclideanSpace ℝ (Fin n))`, identified with the workspace's subset
of `V_{n+1}` by `hypHomeo`, the restriction of the linear isometry `toAmb`
`x ↦ ((x_0, …, x_{n-1}), x_n)` (`norm_toAmb`), so the two metrics correspond.

Divergences: none in content. The metric is Tau Ceti's model rather than a metric defined on the
workspace's subset (which carries no manifold structure); "isometry" is read as Riemannian
isometry, with distance preservation (c) as a consequence. Smoothness holds in every order,
analytic included (`contMDiff_mobMap`). -/
theorem item1_riemannian {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) {Δ : ℝ}
    (hΔ : pseudodet (Q p) g = algebraMap ℝ (C p) Δ) (hΔpos : 0 < Δ) :
    ∃ Φ : TauCeti.Isom 𝓘(ℝ, Amb p) (UH p),
      (∀ x : {x : E (p + 1) // 0 < x.2 (Fin.last p)},
        ∃ y : {x : E (p + 1) // 0 < x.2 (Fin.last p)},
          vec (p + 1) y.1 = gmap (g.map (incl p 1)) x.1 ∧ Φ (hypHomeo p x) = hypHomeo p y) ∧
      (∀ (x : UH p) (v w : TangentSpace 𝓘(ℝ, Amb p) x),
        inner ℝ (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) Φ x v)
          (mfderiv 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) Φ x w) = inner ℝ v w) ∧
      (∀ a b : UH p, Manifold.riemannianEDist 𝓘(ℝ, Amb p) (Φ a) (Φ b) =
        Manifold.riemannianEDist 𝓘(ℝ, Amb p) a b) := by
  let P : PosGL2 p := ⟨g, hg, Δ, hΔ, hΔpos⟩
  refine ⟨mobiusIsom P, fun x => ?_, (mobiusIsom P).inner_mfderiv, riemannianEDist_mobiusIsom P⟩
  obtain ⟨-, y, hy, hyn, -⟩ := item1_point hg hΔ hΔpos x.1 x.2
  exact ⟨⟨y, hyn⟩, hy, TauCeti.UpperHalfSpace.ext (mobMap_hypHomeo P x hy)⟩

/-! ### The homomorphism `SL₂(C_n) → Isom(ℋ^{n+1})` and its kernel -/

theorem mobMap_eq_self (g : PosGL2 p) (x : UH p)
    (hfix : ∀ w : E (p + 1), 0 < w.2 (Fin.last p) → gmap g.G w = vec (p + 1) w) :
    mobMap g x = x := by
  refine TauCeti.UpperHalfSpace.ext ?_
  rw [coe_mobMap_eq g x (hfix _ (pos_symm x)).symm, LinearEquiv.apply_symm_apply]

theorem mobMap_mul (g h k : PosGL2 p) (hk : k.M = g.M * h.M) (x : UH p) :
    mobMap k x = mobMap g (mobMap h x) := by
  set w := toAmb.symm (x : Amb p)
  obtain ⟨hw, y1, hy1, hy1n, -⟩ := item1_point h.mem h.pseudodet_eq h.det_pos w (pos_symm x)
  obtain ⟨hw2, y2, hy2, -, -⟩ := item1_point g.mem g.pseudodet_eq g.det_pos y1 hy1n
  have hc : (mobMap h x : Amb p) = toAmb y1 := coe_mobMap_eq h x hy1
  have hkG : k.G = g.G * h.G := by
    simp only [PosGL2.G]; rw [hk, Matrix.map_mul]
  have hB : (h.G 0 0 * vec (p + 1) w + h.G 0 1) *
      Ring.inverse (h.G 1 0 * vec (p + 1) w + h.G 1 1) = vec (p + 1) y1 := hy1.symm
  obtain ⟨-, hc2⟩ := comp_formula g.G h.G (vec (p + 1) w) hw (by rw [hB]; exact hw2)
  rw [hB] at hc2
  have hy : vec (p + 1) y2 = gmap k.G w := by
    rw [hy2]; unfold gmap; rw [hkG]; exact hc2
  refine TauCeti.UpperHalfSpace.ext ?_
  rw [coe_mobMap_eq k x hy, coe_mobMap_eq g (mobMap h x) (y := y2)]
  rw [hc, LinearEquiv.symm_apply_apply]; exact hy2

theorem mat_gl (g : SL2 p) : mat g ∈ glgGL2 (Q p) := by obtain ⟨h, -⟩ := mat_mem g; exact h

theorem mat_pd (g : SL2 p) : pseudodet (Q p) (mat g) = 1 := by
  obtain ⟨-, h⟩ := mat_mem g; exact h

/-- `g ∈ SL₂(C_n)` as an element of `GL₂(C_n)` with `Δ(g) = 1 > 0`. -/
def ofSL2 (g : SL2 p) : PosGL2 p :=
  ⟨mat g, mat_gl g, 1, by rw [mat_pd, map_one], one_pos⟩

theorem inverse_neg_one : Ring.inverse (-1 : C (p + 1)) = -1 := by
  have h := Ring.inverse_unit (-1 : (C (p + 1))ˣ)
  simpa using h

theorem gmap_pm {M : Matrix (Fin 2) (Fin 2) (C p)} (hM : M = 1 ∨ M = -1) (w : E (p + 1)) :
    gmap (M.map (incl p 1)) w = vec (p + 1) w := by
  rcases hM with rfl | rfl
  · simp [gmap]
  · simp [gmap, inverse_neg_one]

/-- **The action homomorphism** `SL₂(C_n) → Isom(UpperHalfSpace ℝⁿ)`, `g ↦ (x ↦ (ax+b)(cx+d)^{-1})`. -/
def sl2Hom : SL2 p →* TauCeti.Isom 𝓘(ℝ, Amb p) (UH p) where
  toFun g := mobiusIsom (ofSL2 g)
  map_one' := TauCeti.RiemannianIsometry.ext fun x => by
    rw [TauCeti.RiemannianIsometry.one_apply, mobiusIsom_apply]
    exact mobMap_eq_self _ x fun w _ => gmap_pm (Or.inl rfl) w
  map_mul' g h := TauCeti.RiemannianIsometry.ext fun x => by
    rw [TauCeti.RiemannianIsometry.mul_apply, mobiusIsom_apply, mobiusIsom_apply,
      mobiusIsom_apply]
    exact mobMap_mul _ _ _ rfl x

theorem sl2Hom_apply (g : SL2 p) (x : UH p) : sl2Hom g x = mobMap (ofSL2 g) x := rfl

/-- The kernel of `SL₂(C_n) → Isom(ℋ^{n+1})` is `{±1}` (via `Isometries.item5_kernel`). -/
theorem sl2Hom_eq_one_iff (g : SL2 p) : sl2Hom g = 1 ↔ mat g = 1 ∨ mat g = -1 := by
  constructor
  · intro h
    refine item5_kernel (mat_mem g) fun x hx => ?_
    obtain ⟨-, y, hy, -, -⟩ := item1_point (mat_gl g) (ofSL2 g).pseudodet_eq one_pos x hx
    have h1 : sl2Hom g (hypHomeo p ⟨x, hx⟩) = hypHomeo p ⟨x, hx⟩ := by
      rw [h, TauCeti.RiemannianIsometry.one_apply]
    have h2 := congrArg TauCeti.UpperHalfSpace.coe h1
    have h3 : toAmb y = toAmb x := (mobMap_hypHomeo (ofSL2 g) ⟨x, hx⟩ hy).symm.trans h2
    rw [← hy, toAmb.injective h3]
  · intro hg
    refine TauCeti.RiemannianIsometry.ext fun x => ?_
    rw [TauCeti.RiemannianIsometry.one_apply, sl2Hom_apply]
    exact mobMap_eq_self _ x fun w _ => gmap_pm hg w

theorem ker_sl2Hom : (sl2Hom (p := p)).ker = pmOne p :=
  Subgroup.ext fun g => by rw [MonoidHom.mem_ker, sl2Hom_eq_one_iff, mem_pmOne]

/-- **The injective homomorphism** `PSL₂(C_n) = SL₂(C_n)/{±1} ↪ Isom(UpperHalfSpace ℝⁿ)`
(toward item 5 of `thm:isometries-and-mobius`, line 3905). `PSL2 p` and `pmOne p` are those of
`IsometriesItem5`. Not proved: the image is the identity component `Isom(ℋ^{n+1})°`
(no topology on `Isom` is used, and surjectivity is not formalized). -/
def psl2Hom : PSL2 p →* TauCeti.Isom 𝓘(ℝ, Amb p) (UH p) :=
  (QuotientGroup.kerLift (sl2Hom (p := p))).comp
    (QuotientGroup.quotientMulEquivOfEq (ker_sl2Hom (p := p)).symm).toMonoidHom

theorem psl2Hom_mk (g : SL2 p) : psl2Hom (g : PSL2 p) = sl2Hom g := rfl

theorem psl2Hom_injective : Function.Injective (psl2Hom (p := p)) :=
  (QuotientGroup.kerLift_injective _).comp (MulEquiv.injective _)

end CliffAuto.Mobius.IsometriesRiemannian

