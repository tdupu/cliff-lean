import CliffAuto.Arithmeticity.Final
import CliffAuto.Representability.SymSpaceManifold

/-!
# `thm:arithmeticity-main`: the corollaries on `ℋ^{n+1}` itself (NIGHT-QUEUE item 83)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`thm:arithmeticity-main` (line 795):

> […] `PSL_2(𝒪)` can be identified with an arithmetic subgroup of `SO_{1,n+1}(ℝ)°` acting on
> `ℋ^{n+1}`, and the action is given by Möbius transformations. As a consequence the group
> `Γ = PSL_2(𝒪) ⊂ PSL_2(ℂ_n)` with its subspace topology is discrete, its orbits on `ℋ^{n+1}`
> are discrete in the subspace topology, and `Γ \ ℋ^{n+1}` has finite volume.

`Arithmeticity/Final.lean` states the corollaries on `O_Q(ℝ)°/K` for an arbitrary compact `K`.
This file takes `K` to be the stabilizer of the base point and identifies `O_Q(ℝ)°/K` with
`ℋ^{n+1}` (Tau Ceti's `UpperHalfSpace ℝⁿ`, `n = m + 1`), so that the corollaries are stated on
`ℋ^{n+1}` with `Γ` acting by Möbius isometries.

## Main declarations

* `hv`, `hypF`, `hypInvE`, `hypInv`, `sheet`: the hyperboloid model `MobiusSigma.hypU`
  (`hypU_eq_hv`) in explicit coordinates, and its inverse on the upper sheet
  `{Q = -1, v_2 > 0}` (`hv_hypInv`, `hypInv_hv`).
* `pos_smul`, `instMulActionGQ`, `hv_smul`, `instContinuousSMulGQ`: `O_Q(ℝ)°` preserves the upper
  sheet (connectedness), hence acts continuously on `ℋ^{n+1}` by `g · z = hyp⁻¹(g · hyp z)`.
* `Rso`, `sMat_Rso_hv`: `ρ ∘ τ⁻¹ : SL_2(C_n) → SO_Q(ℝ)` acts on the hyperboloid model by Möbius
  transformations (from `MobiusSigma.rho_hypW`); `span_hv`, `continuous_sMat_Rso`; `sect`, the
  continuous section `z ↦ ρ(τ⁻¹(√t, x/√t; 0, 1/√t))`, landing in `O_Q(ℝ)°` (`Rso_upperU_mem`,
  by connectedness of `ℋ^{n+1}`).
* **`Kst d`**: the stabilizer of `i_n` (equivalently of `hyp(i_n) = (0,1,1,0,…,0)`,
  `mem_Kst_iff`); **`isCompact_Kst`**, via the positive definite form `Q + (w_1+w_2)²/2`.
* **`homeoH`**: `O_Q(ℝ)°/K ≃ₜ ℋ^{n+1}` (`SymSpaceManifold.homeoOfSection`), equivariant
  (`homeoH_smul`); **`quotient_homeomorph_onH`**: the bundle, including `e(φ(γ)·y) = γ·e(y)` for
  the Möbius isometry of `γ` (`smul_mobius`).
* **`arithmeticity_main_properlyDiscontinuous_onH`**,
  **`arithmeticity_main_orbit_isDiscrete_onH`**, **`arithmeticity_main_finiteVolume_onH`**.

## Remaining hypotheses

* The black boxes `MorrisCommensurableImage` and `BorelHarishChandra`
  (`lean-auto/BLACKBOX-INVENTORY.md`), through `Final`.
* For finite volume: the measure data of `Final` (`MeasurableSpace`/`BorelSpace` on `O_Q(ℝ)°`,
  Haar `ν`, `Countable (φ Γ)`, `SMulInvariantMeasure`, `MeasurableConstSMul`, `μ` with
  `QuotientMeasureEqMeasurePreimage ν μ`, `HasFundamentalDomain`), and a Borel structure on
  `UpperHalfSpace` (none is installed globally). The conclusion is that `μ` and its push-forward to
  `φ(Γ)\ℋ^{n+1}` are finite measures. **Missing:** the identification of that push-forward with
  the hyperbolic (Riemannian) volume of `UpperHalfSpace`; this needs the `O_Q(ℝ)°`-invariant
  measure on `G/K` and its comparison with the Riemannian volume, neither of which is available.

## Divergences

* `q = diag d`, `d_j > 0`, supplied as an instance `[Fact (∀ i, 0 < d i)]` (so that the action of
  `O_Q(ℝ)°` on `UpperHalfSpace` can be an instance); `Final` takes it as `hd`.
* `ℋ^{n+1}` is `UpperHalfSpace ℝⁿ` (`UH m`); `Γ = SL_2(𝒪)` acts through `φ(Γ) = Γ.map φ ≤ O_Q(ℝ)°`
  and the Möbius action `IsometriesRiemannian.sl2Hom ∘ MobiusSigma.tauSL2` (`smul_mobius`); the
  discrete-orbit statement is about the Möbius orbit `{γ · z : γ ∈ Γ}`.
* Proper discontinuity is stated for `φ(Γ)` (the image of `PSL_2(𝒪)`), as in `Final`.
* "Finite volume" is as above.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 83) on 2026-11-17, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.FinalOnH

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders CliffAuto.Arithmeticity
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.Arithmeticity.ConstructPsi
open CliffAuto.Arithmeticity.MobiusSigma CliffAuto.Arithmeticity.PsiConnected
open CliffAuto.Mobius.Inverses CliffAuto.Mobius.IsometriesRiemannian CliffAuto.Domains.BubbleDomain
open CliffAuto.Representability.SymSpace CliffAuto.Representability.SymSpaceManifold
open CliffAuto.Domains.L4684 CliffAuto.Mobius.Isometries CliffAuto.Mobius.MagicCor
open MeasureTheory Topology
open scoped Matrix

set_option synthInstance.maxHeartbeats 200000

variable {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)

/-! ### Coordinates on `ℝ^{3+m}` -/

/-- The real matrix of `Q = x² - yz + q`, `q = Σ d_j x_j²`. -/
abbrev Uℝ : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ :=
  (bigU (Matrix.diagonal d)).map (Int.cast : ℤ → ℝ)

theorem quad_eq (w : Fin (3 + m) → ℝ) :
    w ⬝ᵥ Uℝ d *ᵥ w = w 0 * w 0 - w 1 * w 2 +
      ∑ i, (d i : ℝ) * (w (Fin.natAdd 3 i) * w (Fin.natAdd 3 i)) := by
  rw [bigU_quad, qR_diagonal]; ring

theorem app0 (a b c : ℝ) (f : Fin m → ℝ) : Fin.append ![a, b, c] f 0 = a := by
  rw [← c0, Fin.append_left]; rfl

theorem app1 (a b c : ℝ) (f : Fin m → ℝ) : Fin.append ![a, b, c] f 1 = b := by
  rw [← c1, Fin.append_left]; rfl

theorem app2 (a b c : ℝ) (f : Fin m → ℝ) : Fin.append ![a, b, c] f 2 = c := by
  rw [← c2, Fin.append_left]; rfl

theorem appN (a b c : ℝ) (f : Fin m → ℝ) (i : Fin m) :
    Fin.append ![a, b, c] f (Fin.natAdd 3 i) = f i := Fin.append_right _ _ _

/-- Every `w : ℝ^{3+m}` is `Fin.append ![w 0, w 1, w 2] (w ∘ natAdd 3)`. -/
theorem eq_append (w : Fin (3 + m) → ℝ) :
    w = Fin.append ![w 0, w 1, w 2] (fun i => w (Fin.natAdd 3 i)) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · rw [Fin.append_left]
    fin_cases j
    · rw [show (Fin.castAdd m ((⟨0, by omega⟩ : Fin 3))) = 0 from c0]; rfl
    · rw [show (Fin.castAdd m ((⟨1, by omega⟩ : Fin 3))) = 1 from c1]; rfl
    · rw [show (Fin.castAdd m ((⟨2, by omega⟩ : Fin 3))) = 2 from c2]; rfl
  · rw [Fin.append_right]

/-! ### The hyperboloid model in explicit coordinates and its inverse -/

/-- The hyperboloid point of `x = x_0 + x' + i_n t ∈ ℋ^{n+1}` in explicit coordinates:
`(-x_0/t, (t² + x_0² + |x'|²)/t, 1/t, (x'_j/(√d_j t))_j)`. -/
noncomputable def hypF (x : E (m + 1)) : Fin (3 + m) → ℝ :=
  Fin.append ![-(x.1 / ht x), (ht x ^ 2 + x.1 ^ 2 + ∑ i : Fin m, x.2 (Fin.castSucc i) ^ 2) / ht x,
    1 / ht x] (fun i => x.2 (Fin.castSucc i) / (Real.sqrt (d i : ℝ) * ht x))

include hd in
theorem hyp_eq_hypF (x : E (m + 1)) (hx : 0 < ht x) : hyp d hd x = hypF d x := by
  have hq := hyp_quad d hd x hx
  have ht0 : ht x ≠ 0 := hx.ne'
  have e : hyp d hd x = Fin.append ![-((ht x)⁻¹ * x.1), (ht x)⁻¹ * aX x, (ht x)⁻¹]
      (fun i => (ht x)⁻¹ * (x.2 (Fin.castSucc i) / Real.sqrt (d i : ℝ))) := by
    rw [hyp, hypW_eq, eVec_apply]
  have hs : ∀ i : Fin m, (d i : ℝ) * ((ht x)⁻¹ * (x.2 (Fin.castSucc i) / Real.sqrt (d i : ℝ)) *
      ((ht x)⁻¹ * (x.2 (Fin.castSucc i) / Real.sqrt (d i : ℝ)))) =
      (ht x)⁻¹ ^ 2 * x.2 (Fin.castSucc i) ^ 2 := by
    intro i
    have hr := sqrt_d_mul_self d hd i
    have hd0 : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i).ne'
    have hsq : Real.sqrt (d i : ℝ) ≠ 0 := (sqrt_d_pos d hd i).ne'
    field_simp
    rw [show Real.sqrt (d i : ℝ) ^ 2 = Real.sqrt (d i : ℝ) * Real.sqrt (d i : ℝ) by ring, hr]
    ring
  rw [e, quad_eq, app0, app1, app2] at hq
  simp only [appN] at hq
  rw [Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum] at hq
  have h1 : (ht x)⁻¹ * aX x =
      (ht x ^ 2 + x.1 ^ 2 + ∑ i : Fin m, x.2 (Fin.castSucc i) ^ 2) / ht x := by
    field_simp at hq
    rw [eq_div_iff ht0, mul_comm, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    linear_combination -hq
  rw [e, hypF, h1]
  congr 1
  · congr 1
    · rw [div_eq_inv_mul]
    · congr 1; rw [one_div]
  · funext i
    field_simp

/-- The inverse of the hyperboloid model, `v ↦ x` with `t = 1/v_2`, `x_0 = -v_0/v_2`,
`x'_j = √d_j v_{3+j}/v_2`. -/
noncomputable def hypInvE (v : Fin (3 + m) → ℝ) : E (m + 1) :=
  (-(v 0) / v 2, Fin.snoc (α := fun _ => ℝ)
    (fun i : Fin m => Real.sqrt (d i : ℝ) * v (Fin.natAdd 3 i) / v 2) (1 / v 2))

theorem ht_hypInvE (v : Fin (3 + m) → ℝ) : ht (hypInvE d v) = 1 / v 2 := by
  simp [ht, hypInvE]

theorem hypInvE_fst (v : Fin (3 + m) → ℝ) : (hypInvE d v).1 = -(v 0) / v 2 := rfl

theorem hypInvE_castSucc (v : Fin (3 + m) → ℝ) (i : Fin m) :
    (hypInvE d v).2 (Fin.castSucc i) = Real.sqrt (d i : ℝ) * v (Fin.natAdd 3 i) / v 2 := by
  simp [hypInvE]

include hd in
theorem hypInvE_hypF (x : E (m + 1)) (hx : 0 < ht x) : hypInvE d (hypF d x) = x := by
  have ht0 := hx.ne'
  refine Prod.ext ?_ (funext fun k => ?_)
  · rw [hypInvE_fst, hypF, app0, app2]; field_simp
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · change ht (hypInvE d (hypF d x)) = ht x
      rw [ht_hypInvE, hypF, app2]; field_simp
    · rw [hypInvE_castSucc, hypF, appN, app2]
      have := (sqrt_d_pos d hd i).ne'
      field_simp

/-- The upper sheet of the hyperboloid `Q = -1`: `{v : Q(v) = -1, v_2 > 0}`. -/
def sheet : Set (Fin (3 + m) → ℝ) := {v | v ⬝ᵥ Uℝ d *ᵥ v = -1 ∧ 0 < v 2}

include hd in
theorem hypF_hypInvE {v : Fin (3 + m) → ℝ} (hv : v ∈ sheet d) : hypF d (hypInvE d v) = v := by
  obtain ⟨hq, h2⟩ := hv
  have ht0 := h2.ne'
  rw [quad_eq] at hq
  conv_rhs => rw [eq_append v]
  rw [hypF, ht_hypInvE, hypInvE_fst]
  simp only [hypInvE_castSucc]
  congr 1
  · have hS : ∑ i : Fin m, (Real.sqrt (d i : ℝ) * v (Fin.natAdd 3 i) / v 2) ^ 2 =
        (∑ i : Fin m, (d i : ℝ) * (v (Fin.natAdd 3 i) * v (Fin.natAdd 3 i))) / v 2 ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (by exact_mod_cast (hd i).le)]
      ring
    rw [hS]
    generalize (∑ i : Fin m, (d i : ℝ) * (v (Fin.natAdd 3 i) * v (Fin.natAdd 3 i))) = S at hq ⊢
    have e1 : ((1 / v 2) ^ 2 + (-v 0 / v 2) ^ 2 + S / v 2 ^ 2) / (1 / v 2) = v 1 := by
      have hv1 : v 1 = (1 + v 0 * v 0 + S) / v 2 := by rw [eq_div_iff ht0]; linarith
      rw [hv1]
      field_simp
    rw [e1]
    congr 1
    · field_simp
    · congr 1
      field_simp
  · funext i
    have := (sqrt_d_pos d hd i).ne'
    field_simp

/-! ### The hyperboloid model on `UpperHalfSpace ℝⁿ`, without the `√d_j` proof argument -/

/-- The hyperboloid point of `z ∈ ℋ^{n+1}` (Tau Ceti's `UpperHalfSpace ℝⁿ`), in the coordinates
`(x, y, z, x_1, …, x_m)` of `Q = x² - yz + q`; it equals `MobiusSigma.hypU` (`hypU_eq_hv`). -/
noncomputable def hv (z : UH m) : Fin (3 + m) → ℝ := hypF d (toAmb.symm (z : Amb m))

theorem hypU_eq_hv (z : UH m) : hypU d hd z = hv d z :=
  hyp_eq_hypF d hd _ (pos_symm z)

include hd in
theorem hv_mem_sheet (z : UH m) : hv d z ∈ sheet d := by
  refine ⟨?_, ?_⟩
  · rw [← hypU_eq_hv d hd]; exact hyp_quad d hd _ (pos_symm z)
  · rw [hv, hypF, app2]; exact one_div_pos.2 (pos_symm z)

/-- The inverse of `hv` on the sheet. -/
noncomputable def hypInv (v : Fin (3 + m) → ℝ) (hv : 0 < v 2) : UH m :=
  hypHomeo m ⟨hypInvE d v, by
    change 0 < ht (hypInvE d v); rw [ht_hypInvE]; exact one_div_pos.2 hv⟩

include hd in
theorem hv_hypInv {v : Fin (3 + m) → ℝ} (h : v ∈ sheet d) : hv d (hypInv d v h.2) = v := by
  rw [hv, hypInv, coe_hypHomeo, LinearEquiv.symm_apply_apply, hypF_hypInvE d hd h]

include hd in
theorem hypInv_hv (z : UH m) (h : 0 < hv d z 2) : hypInv d (hv d z) h = z := by
  have e : hypInvE d (hv d z) = toAmb.symm (z : Amb m) := hypInvE_hypF d hd _ (pos_symm z)
  conv_rhs => rw [← (hypHomeo m).apply_symm_apply z]
  rw [hypInv]
  congr 1
  exact Subtype.ext e

include hd in
theorem hv_injective : Function.Injective (hv d (m := m)) := by
  intro z z' h
  have h1 := hypInv_hv d hd z (hv_mem_sheet d hd z).2
  have h2 := hypInv_hv d hd z' (hv_mem_sheet d hd z').2
  rw [← h1, ← h2]
  congr 1

/-! ### Continuity -/

theorem continuous_append3 {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    {f : X → Fin m → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hf : ∀ i, Continuous fun x => f x i) :
    Continuous fun x => Fin.append ![a x, b x, c x] (f x) := by
  refine continuous_pi fun k => ?_
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  · simp only [Fin.append_right]; exact hf i

theorem continuous_hv : Continuous (hv d (m := m)) := by
  let c : UH m → E (m + 1) := fun z => toAmbL.symm (z : Amb m)
  have hc : Continuous c :=
    toAmbL.symm.continuous.comp TauCeti.UpperHalfSpace.contMDiff_coe.continuous
  have ht' : Continuous fun z => ht (c z) := (continuous_apply _).comp (continuous_snd.comp hc)
  have h1 : Continuous fun z => (c z).1 := continuous_fst.comp hc
  have h2 : ∀ i, Continuous fun z => (c z).2 i :=
    fun i => (continuous_apply i).comp (continuous_snd.comp hc)
  have hne : ∀ z, ht (c z) ≠ 0 := fun z => (pos_symm z).ne'
  change Continuous fun z => hypF d (c z)
  refine continuous_append3 ((h1.div ht' hne).neg) ?_ (continuous_const.div ht' hne)
    (fun i => (((h2 _).div ht' hne).div_const _).congr fun z =>
      (div_mul_eq_div_div_swap _ _ _).symm)
  exact (((ht'.pow 2).add (h1.pow 2)).add
    (continuous_finsetSum _ fun i _ => (h2 _).pow 2)).div ht' hne

theorem continuous_hypInvE {X : Type*} [TopologicalSpace X] {w : X → Fin (3 + m) → ℝ}
    (hw : Continuous w) (hpos : ∀ x, w x 2 ≠ 0) : Continuous fun x => hypInvE d (w x) := by
  have h2 : Continuous fun x => w x 2 := (continuous_apply 2).comp hw
  refine Continuous.prodMk (((continuous_apply 0).comp hw).neg.div h2 hpos)
    (continuous_pi fun k => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.snoc_last]; exact continuous_const.div h2 hpos
  · simp only [Fin.snoc_castSucc]
    exact (continuous_const.mul ((continuous_apply _).comp hw)).div h2 hpos

theorem continuous_hypInv {X : Type*} [TopologicalSpace X] {w : X → Fin (3 + m) → ℝ}
    (hw : Continuous w) (hpos : ∀ x, 0 < w x 2) : Continuous fun x => hypInv d (w x) (hpos x) :=
  (hypHomeo m).continuous.comp
    ((continuous_hypInvE d hw fun x => (hpos x).ne').subtype_mk _)



/-! ### `O_Q(ℝ)°` acts on `ℋ^{n+1}` through the hyperboloid model -/

/-- `O_Q(ℝ)° = OQc (bigU (diag d))`. -/
noncomputable abbrev GQ (d : Fin m → ℤ) := OQc (bigU (Matrix.diagonal d))

/-- The matrix of an element of `SO_Q(ℝ)`. -/
abbrev sMat (g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ) : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ :=
  ((g : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ) : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)

theorem quad_sMat (g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ) (w : Fin (3 + m) → ℝ) :
    (sMat d g *ᵥ w) ⬝ᵥ Uℝ d *ᵥ (sMat d g *ᵥ w) = w ⬝ᵥ Uℝ d *ᵥ w := by
  have hg : (sMat d g).det = 1 ∧ QEquiv ((sMat d g)ᵀ * Uℝ d * sMat d g) (Uℝ d) := g.2
  exact (qequiv_iff_preserves _ _).1 hg.2 w

theorem two_ne_of_quad {w : Fin (3 + m) → ℝ} (hw : w ⬝ᵥ Uℝ d *ᵥ w = -1) (hd : ∀ i, 0 < d i) :
    w 2 ≠ 0 := by
  intro h
  rw [quad_eq, h, mul_zero, sub_zero] at hw
  have : 0 ≤ ∑ i, (d i : ℝ) * (w (Fin.natAdd 3 i) * w (Fin.natAdd 3 i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast (hd i).le) (mul_self_nonneg _)
  nlinarith [mul_self_nonneg (w 0)]

theorem continuous_sMat :
    Continuous fun g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ => sMat d g :=
  Units.continuous_val.comp continuous_subtype_val

theorem continuous_oMat : Continuous fun g : GQ d => oMat g :=
  (continuous_sMat d).comp continuous_subtype_val

include hd in
/-- **`O_Q(ℝ)°` preserves the upper sheet** `v_2 > 0`: the coordinate `v_2` of `g v` never
vanishes on `Q = -1`, and `O_Q(ℝ)°` is connected. -/
theorem pos_smul (g : GQ d) (z : UH m) : 0 < (oMat g *ᵥ hv d z) 2 := by
  set v := hv d z
  have hv := hv_mem_sheet d hd z
  let f : (SOQ (bigU (Matrix.diagonal d))).pts ℝ → ℝ := fun h => (sMat d h *ᵥ v) 2
  have hf : Continuous f :=
    (continuous_apply 2).comp ((continuous_sMat d).matrix_mulVec continuous_const)
  have hne : ∀ h, f h ≠ 0 := fun h => two_ne_of_quad d (w := sMat d h *ᵥ v) (by rw [quad_sMat]; exact hv.1) hd
  have h1 : f 1 = v 2 := by simp [f, sMat]
  have hg : (g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ) ∈ connectedComponent 1 := g.2
  by_contra hneg'
  have hneg := not_lt.1 hneg'
  obtain ⟨h, -, hh0⟩ := isPreconnected_connectedComponent.intermediate_value hg
    mem_connectedComponent hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f g) (f 1) from
      ⟨hneg, by rw [h1]; exact hv.2.le⟩)
  exact hne h hh0

include hd in
theorem oMat_hv_mem (g : GQ d) (z : UH m) : oMat g *ᵥ hv d z ∈ sheet d :=
  ⟨by rw [quad_sMat d (g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ)]; exact (hv_mem_sheet d hd z).1,
    pos_smul d hd g z⟩

/-- The action `g · z = hyp⁻¹(g · hyp z)` of `O_Q(ℝ)°` on `ℋ^{n+1}`. -/
noncomputable def act (g : GQ d) (z : UH m) : UH m :=
  hypInv d (oMat g *ᵥ hv d z) (pos_smul d hd g z)

theorem hv_act (g : GQ d) (z : UH m) : hv d (act d hd g z) = oMat g *ᵥ hv d z :=
  hv_hypInv d hd (oMat_hv_mem d hd g z)

/-- **The action of `O_Q(ℝ)°` on `ℋ^{n+1}`** (via the hyperboloid model `hv = hypU`); the
positivity `d_j > 0` is supplied as a `Fact`. -/
noncomputable instance instMulActionGQ [hdF : Fact (∀ i, 0 < d i)] : MulAction (GQ d) (UH m) where
  smul := act d hdF.out
  one_smul z := by
    change act d hdF.out 1 z = z
    apply hv_injective d hdF.out
    rw [hv_act]
    exact Matrix.one_mulVec _
  mul_smul g h z := by
    change act d hdF.out (g * h) z = act d hdF.out g (act d hdF.out h z)
    apply hv_injective d hdF.out
    rw [hv_act, hv_act, hv_act]
    exact (Matrix.mulVec_mulVec _ _ _).symm

section Action

variable [hdF : Fact (∀ i, 0 < d i)]

theorem smul_def (g : GQ d) (z : UH m) : g • z = act d hdF.out g z := rfl

theorem hv_smul (g : GQ d) (z : UH m) : hv d (g • z) = oMat g *ᵥ hv d z := hv_act d _ g z

theorem continuous_smul_GQ : Continuous fun q : GQ d × UH m => q.1 • q.2 :=
  continuous_hypInv d (((continuous_oMat d).comp continuous_fst).matrix_mulVec
    ((continuous_hv d).comp continuous_snd)) fun q => pos_smul d hdF.out q.1 q.2

instance instContinuousSMulGQ : ContinuousSMul (GQ d) (UH m) := ⟨continuous_smul_GQ d⟩

end Action


/-! ### `SL_2(C_n) → SO_Q(ℝ)`: the real vector representation, and its Möbius property -/

/-- `SL_2(C_n) → SL_2(Clf_q(ℝ))`, `i_j ↦ i_j/√d_j` (inverse of `MobiusSigma.tauD`). -/
noncomputable def tauInv (g : SL2 m) : glgSL2Subgroup (qR (Matrix.diagonal d) ℝ) :=
  have h := tauM_mem_glgSL2 (scaleIso d hd).symm (mat_mem g)
  ⟨⟨_, (glgGL2Submonoid_mem _).2 h.1⟩, (glgSL2Subgroup_mem_iff _).2 h⟩

theorem gm_tauInv (g : SL2 m) :
    gm (Matrix.diagonal d) (tauInv d hd g) = tauM (scaleIso d hd).symm (mat g) := rfl

/-- `R(g) = ρ(τ⁻¹ g) ∈ SO_Q(ℝ)` for `g ∈ SL_2(C_n)`. -/
noncomputable def Rso (g : SL2 m) : (SOQ (bigU (Matrix.diagonal d))).pts ℝ :=
  rhoSO (Matrix.diagonal d) ℝ (det_diagonal_ne d hd) (tauInv d hd g)

theorem sMat_Rso (g : SL2 m) :
    sMat d (Rso d hd g) = rhoMat (Matrix.diagonal d) (tauM (scaleIso d hd).symm (mat g)) := rfl

/-- **`R(g)` acts on the hyperboloid model as the Möbius transformation of `g`**:
`R(g) · hyp(z) = hyp(g · z)`. -/
theorem sMat_Rso_hv (g : SL2 m) (z : UH m) :
    sMat d (Rso d hd g) *ᵥ hv d z = hv d (sl2Hom g z) := by
  rw [← hypU_eq_hv d hd, ← hypU_eq_hv d hd, sMat_Rso]
  obtain ⟨y, hy, -, h⟩ := rho_hypW d hd (A := tauM (scaleIso d hd).symm (mat g))
    (tauM_mem_glgSL2 (scaleIso d hd).symm (mat_mem g)) (toAmb.symm (z : Amb m)) (pos_symm z)
  rw [tauM_apply_symm_apply] at hy
  rw [hypU, hyp, rhoMat_mulVec, LinearEquiv.symm_apply_apply, h, hypU, sl2Hom_apply,
    coe_mobMap_eq (ofSL2 g) z (y := y) hy, LinearEquiv.symm_apply_apply]
  rfl

include hd in
/-- The hyperboloid model spans `ℝ^{n+2}`. -/
theorem span_hv : Submodule.span ℝ (Set.range (hv d (m := m))) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf0
  let L : (Fin (3 + m) → ℝ) →ₗ[ℝ] (Fin (3 + m) → ℝ) := f.smulRight (fun _ => (1 : ℝ))
  have hD : LinearMap.toMatrix' L = 0 := hyp_ext d hd fun x hx => by
    rw [LinearMap.toMatrix'_mulVec]
    have hmem : hyp d hd x ∈ Submodule.span ℝ (Set.range (hv d (m := m))) :=
      Submodule.subset_span ⟨hypHomeo m ⟨x, hx⟩, by
        rw [← hypU_eq_hv d hd, hypU, coe_hypHomeo, LinearEquiv.symm_apply_apply]⟩
    have h0 : f (hyp d hd x) = 0 := LinearMap.mem_ker.1 (hle hmem)
    simp [L, h0]
  refine LinearMap.ext fun v => ?_
  have h1 := congrArg (fun A => A *ᵥ v) hD
  simp only [LinearMap.toMatrix'_mulVec, Matrix.zero_mulVec] at h1
  have h2 := congrFun h1 0
  simpa [L] using h2

/-- Continuity of `z ↦ R(F z)` for a family `F` whose Möbius maps depend continuously on `z`. -/
theorem continuous_sMat_Rso {X : Type*} [TopologicalSpace X] (F : X → SL2 m)
    (hF : ∀ x : UH m, Continuous fun z => sl2Hom (F z) x) :
    Continuous fun z => sMat d (Rso d hd (F z)) := by
  have hv' : ∀ v, Continuous fun z => sMat d (Rso d hd (F z)) *ᵥ v := by
    intro v
    have hmem : v ∈ Submodule.span ℝ (Set.range (hv d (m := m))) := by
      rw [span_hv d hd]; trivial
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      simp only [sMat_Rso_hv]
      exact (continuous_hv d).comp (hF x)
    | zero => simp only [Matrix.mulVec_zero]; exact continuous_const
    | add a b _ _ ha hb => simp only [Matrix.mulVec_add]; exact ha.add hb
    | smul c a _ ha => simp only [Matrix.mulVec_smul]; exact ha.const_smul c
  refine continuous_matrix fun i j => ?_
  refine ((continuous_apply i).comp (hv' (Pi.single j 1))).congr fun z => ?_
  simp [Matrix.col_apply]

/-- A map into `SO_Q(ℝ)` is continuous if its matrix is (the inverse is the adjugate). -/
theorem continuous_SOQ_of_sMat {X : Type*} [TopologicalSpace X]
    (f : X → (SOQ (bigU (Matrix.diagonal d))).pts ℝ) (hf : Continuous fun x => sMat d (f x)) :
    Continuous f := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hf, ?_⟩)
  have e : ∀ x, ((((f x : (SOQ (bigU (Matrix.diagonal d))).pts ℝ) :
      (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ)⁻¹ : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ) :
      Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) = (sMat d (f x)).adjugate := by
    intro x
    have hx : (sMat d (f x)).det = 1 ∧ _ := (f x).2
    rw [Matrix.coe_units_inv, Matrix.inv_def, hx.1, Ring.inverse_one, one_smul]
  exact hf.matrix_adjugate.congr fun x => (e x).symm

/-! ### The continuous section `z ↦ R(upper z)` and the homeomorphism `O_Q(ℝ)°/K ≃ₜ ℋ^{n+1}` -/

/-- The upper triangular element `(√t, z/√t; 0, 1/√t) ∈ SL_2(C_n)` sending `i_n` to `z`. -/
noncomputable def upperU (z : UH m) : SL2 m := SymSpace.upper ((hypE m).symm z)

section SL2Topology

-- The topology of `sl2U` (as in `SymSpaceManifold`): the norm topology of `M_2(C_n)`.
attribute [local instance] normedRingC normedAlgebraC completeSpaceC normedRingM normedAlgebraM
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

theorem continuous_sl2Hom_upperU (x : UH m) : Continuous fun z => sl2Hom (upperU z) x := by
  have h := (contMDiff_sl2U_smul (p := m)).continuous.comp
    ((continuous_sectSL2 (p := m)).prodMk (continuous_const (y := x)))
  refine h.congr fun z => ?_
  change sectSL2 m z • x = _
  rw [sl2U_smul_def, sectSL2, MulEquiv.symm_apply_apply, smul_eq_sl2Hom]
  rfl

end SL2Topology

theorem upper_iN : SymSpace.upper (iN : Hyp m) = 1 := by
  have h1 : ht (iN : Hyp m).1 = 1 := eN_last m
  have h0 : zpart (iN : Hyp m).1 = 0 := zpart_eN
  refine Subtype.ext (Subtype.ext ?_)
  change (!![algebraMap ℝ (C m) (Real.sqrt (ht (iN : Hyp m).1)),
    (Real.sqrt (ht (iN : Hyp m).1))⁻¹ • zpart (iN : Hyp m).1; 0,
    algebraMap ℝ (C m) (Real.sqrt (ht (iN : Hyp m).1))⁻¹] : Matrix (Fin 2) (Fin 2) (C m)) = 1
  rw [h1, h0, Real.sqrt_one, inv_one, smul_zero, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem upperU_base : upperU (base m) = 1 := by
  rw [upperU, base, Homeomorph.symm_apply_apply, upper_iN]

theorem Rso_one : Rso d hd 1 = 1 := by
  have : tauInv d hd 1 = 1 := Subtype.ext (Subtype.ext (by
    change tauM (scaleIso d hd).symm (mat (1 : SL2 m)) = 1
    rw [show mat (1 : SL2 m) = 1 from rfl, map_one]))
  rw [Rso, this, map_one]

instance instPreconnectedUH : PreconnectedSpace (UH m) := by
  have : PreconnectedSpace {x : E (m + 1) // 0 < x.2 (Fin.last m)} :=
    Subtype.preconnectedSpace (convex_halfSpace_gt (f := fun x : E (m + 1) => x.2 (Fin.last m))
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).isPreconnected
  have := isPreconnected_range (hypHomeo m).continuous
  rw [(hypHomeo m).range_coe] at this
  exact ⟨this⟩

instance instLocallyCompactUH : LocallyCompactSpace (UH m) := by
  have ho : IsOpen {x : E (m + 1) | 0 < x.2 (Fin.last m)} :=
    isOpen_lt continuous_const ((continuous_apply _).comp continuous_snd)
  exact (ho.isOpenEmbedding_subtypeVal.comp (hypHomeo m).symm.isOpenEmbedding).locallyCompactSpace

theorem continuous_Rso_upperU : Continuous fun z : UH m => Rso d hd (upperU z) :=
  continuous_SOQ_of_sMat d _ (continuous_sMat_Rso d hd upperU continuous_sl2Hom_upperU)

theorem Rso_upperU_mem (z : UH m) : Rso d hd (upperU z) ∈ GQ d := by
  have h := (isPreconnected_range (continuous_Rso_upperU d hd)).subset_connectedComponent
    (x := 1) ⟨base m, show Rso d hd (upperU (base m)) = 1 by rw [upperU_base, Rso_one]⟩
  exact h ⟨z, rfl⟩

/-- **The continuous section** `ℋ^{n+1} → O_Q(ℝ)°`, `z ↦ R((√t, x/√t; 0, 1/√t))`. -/
noncomputable def sect (z : UH m) : GQ d := ⟨Rso d hd (upperU z), Rso_upperU_mem d hd z⟩

theorem continuous_sect : Continuous (sect d hd (m := m)) :=
  (continuous_Rso_upperU d hd).subtype_mk _

theorem oMat_sect (z : UH m) : oMat (sect d hd z) = sMat d (Rso d hd (upperU z)) := rfl

section Homeo

variable [hdF : Fact (∀ i, 0 < d i)]

theorem sect_smul (z : UH m) : sect d hdF.out z • base m = z := by
  apply hv_injective d hdF.out
  rw [hv_smul, oMat_sect, sMat_Rso_hv, ← smul_eq_sl2Hom, smul_UH_def, base,
    Homeomorph.symm_apply_apply, upperU, upper_smul, Homeomorph.apply_symm_apply]

theorem continuous_orbit : Continuous fun g : GQ d => g • base m := by
  change Continuous fun g : GQ d => act d hdF.out g (base m)
  exact continuous_hypInv d ((continuous_oMat d).matrix_mulVec continuous_const) fun g =>
    pos_smul d hdF.out g (base m)

/-- **`K`**: the stabilizer in `O_Q(ℝ)°` of the base point `i_n` of `ℋ^{n+1}`, i.e. of the base
point `hyp(i_n) = (0, 1, 1, 0, …, 0)` of the hyperboloid model (`mem_Kst_iff`). -/
noncomputable abbrev Kst (d : Fin m → ℤ) [Fact (∀ i, 0 < d i)] : Subgroup (GQ d) :=
  MulAction.stabilizer (GQ d) (base m)

/-- **`O_Q(ℝ)°/K ≃ₜ ℋ^{n+1}`**, `[g] ↦ g · i_n` (quotient topology). -/
noncomputable def homeoH : GQ d ⧸ Kst d ≃ₜ UH m :=
  homeoOfSection (base m) (continuous_orbit d) (sect d hdF.out) (continuous_sect d hdF.out)
    (sect_smul d)

theorem homeoH_mk (g : GQ d) : homeoH d (g : GQ d ⧸ Kst d) = g • base m := rfl

/-- `homeoH` is `O_Q(ℝ)°`-equivariant. -/
theorem homeoH_smul (g : GQ d) (y : GQ d ⧸ Kst d) : homeoH d (g • y) = g • homeoH d y :=
  homeoOfSection_smul _ _ _ _ _ g y

end Homeo


/-! ### `K` is compact -/

section Compact

variable [hdF : Fact (∀ i, 0 < d i)]

/-- The base point of the hyperboloid model, `hyp(i_n) = (0, 1, 1, 0, …, 0)`. -/
abbrev v0 (m : ℕ) : Fin (3 + m) → ℝ := Fin.append ![0, 1, 1] (0 : Fin m → ℝ)

omit hdF in
theorem hv_base : hv d (base m) = v0 m := by
  have h1 : ht (iN : Hyp m).1 = 1 := eN_last m
  have h0 : (iN : Hyp m).1.1 = 0 := rfl
  have hc : ∀ i : Fin m, (iN : Hyp m).1.2 (Fin.castSucc i) = 0 := fun i => by
    simp [iN, eN, Fin.castSucc_ne_last]
  rw [hv, base, coe_hypE, LinearEquiv.symm_apply_apply, hypF, h1, h0]
  simp only [hc]
  congr 1
  · simp
  · funext i; simp

theorem mem_Kst_iff (g : GQ d) : g ∈ Kst d ↔ oMat g *ᵥ v0 m = v0 m := by
  rw [MulAction.mem_stabilizer_iff, ← (hv_injective d hdF.out).eq_iff, hv_smul, hv_base]

/-- `P(w) = Q(w) + (w_1 + w_2)²/2 = w_0² + (w_1² + w_2²)/2 + Σ d_j w_{3+j}²`, a positive definite
form preserved by `K`. -/
noncomputable def Pq (w : Fin (3 + m) → ℝ) : ℝ :=
  w 0 * w 0 + (w 1 * w 1 + w 2 * w 2) / 2 +
    ∑ i, (d i : ℝ) * (w (Fin.natAdd 3 i) * w (Fin.natAdd 3 i))

omit hdF in
theorem Pq_eq (w : Fin (3 + m) → ℝ) : Pq d w = w ⬝ᵥ Uℝ d *ᵥ w + (w 1 + w 2) ^ 2 / 2 := by
  rw [quad_eq, Pq]; ring

omit hdF in
theorem quad_add_v0 (a : Fin (3 + m) → ℝ) :
    (a + v0 m) ⬝ᵥ Uℝ d *ᵥ (a + v0 m) = a ⬝ᵥ Uℝ d *ᵥ a - (a 1 + a 2) - 1 := by
  rw [quad_eq, quad_eq]
  simp only [Pi.add_apply, app0, app1, app2, appN, Pi.zero_apply, add_zero]
  ring

omit hdF in
theorem Pq_sMat {g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ} (hg : sMat d g *ᵥ v0 m = v0 m)
    (a : Fin (3 + m) → ℝ) : Pq d (sMat d g *ᵥ a) = Pq d a := by
  have h1 := quad_sMat d g (a + v0 m)
  rw [Matrix.mulVec_add, hg, quad_add_v0, quad_add_v0, quad_sMat] at h1
  have hL : (sMat d g *ᵥ a) 1 + (sMat d g *ᵥ a) 2 = a 1 + a 2 := by linarith
  rw [Pq_eq, Pq_eq, quad_sMat, hL]

theorem sq_le_Pq (w : Fin (3 + m) → ℝ) (i : Fin (3 + m)) : w i * w i ≤ 2 * Pq d w := by
  have hS : 0 ≤ ∑ i, (d i : ℝ) * (w (Fin.natAdd 3 i) * w (Fin.natAdd 3 i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast (hdF.out i).le) (mul_self_nonneg _)
  have h0 := mul_self_nonneg (w 0)
  have h1 := mul_self_nonneg (w 1)
  have h2 := mul_self_nonneg (w 2)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · rw [show (Fin.castAdd m ((⟨0, by omega⟩ : Fin 3))) = 0 from c0, Pq]; linarith
    · rw [show (Fin.castAdd m ((⟨1, by omega⟩ : Fin 3))) = 1 from c1, Pq]; linarith
    · rw [show (Fin.castAdd m ((⟨2, by omega⟩ : Fin 3))) = 2 from c2, Pq]; linarith
  · have hj : (d j : ℝ) * (w (Fin.natAdd 3 j) * w (Fin.natAdd 3 j)) ≤
        ∑ i, (d i : ℝ) * (w (Fin.natAdd 3 i) * w (Fin.natAdd 3 i)) :=
      Finset.single_le_sum (f := fun i => (d i : ℝ) * (w (Fin.natAdd 3 i) * w (Fin.natAdd 3 i)))
        (fun i _ => mul_nonneg (by exact_mod_cast (hdF.out i).le) (mul_self_nonneg _))
        (Finset.mem_univ j)
    have hd1 : (1 : ℝ) ≤ d j := by
      have := hdF.out j
      exact_mod_cast (show (1 : ℤ) ≤ d j by omega)
    have := le_mul_of_one_le_left (mul_self_nonneg (w (Fin.natAdd 3 j))) hd1
    rw [Pq]; linarith

/-- The bound `2 + Σ d_j` for `P` on the standard basis. -/
noncomputable def Cst (d : Fin m → ℤ) : ℝ := 2 + ∑ i, (d i : ℝ)

theorem Pq_single (k : Fin (3 + m)) : Pq d (Pi.single k 1) ≤ Cst d := by
  have hle : ∀ i, (Pi.single k (1 : ℝ) : Fin (3 + m) → ℝ) i *
      (Pi.single k (1 : ℝ) : Fin (3 + m) → ℝ) i ≤ 1 := by
    intro i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  have hs : ∑ i : Fin m, (d i : ℝ) * ((Pi.single k (1 : ℝ) : Fin (3 + m) → ℝ) (Fin.natAdd 3 i) *
      (Pi.single k (1 : ℝ) : Fin (3 + m) → ℝ) (Fin.natAdd 3 i)) ≤ ∑ i, (d i : ℝ) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (by exact_mod_cast (hdF.out i).le) (hle _)
  rw [Pq, Cst]
  linarith [hle 0, hle 1, hle 2]

/-- The entry bound `√(2 (2 + Σ d_j))`. -/
noncomputable def Rb (d : Fin m → ℤ) : ℝ := Real.sqrt (2 * Cst d)

theorem abs_entry_le {g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ}
    (hg : sMat d g *ᵥ v0 m = v0 m) (i k : Fin (3 + m)) : |sMat d g i k| ≤ Rb d := by
  have e : sMat d g i k = (sMat d g *ᵥ Pi.single k 1) i := by
    simp [Matrix.col_apply]
  refine Real.abs_le_sqrt ?_
  rw [e, sq]
  calc _ ≤ 2 * Pq d (sMat d g *ᵥ Pi.single k 1) := sq_le_Pq d _ i
    _ = 2 * Pq d (Pi.single k 1) := by rw [Pq_sMat d hg]
    _ ≤ 2 * Cst d := by linarith [Pq_single d k]

omit hdF in
theorem isClosed_SOQ : IsClosed ((SOQ (bigU (Matrix.diagonal d))).pts ℝ :
    Set (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ) := by
  have e : ((SOQ (bigU (Matrix.diagonal d))).pts ℝ : Set (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ) =
      {u : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ | (u : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ).det = 1} ∩
        ⋂ x : Fin (3 + m) → ℝ, {u : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ | ((u : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) *ᵥ x) ⬝ᵥ Uℝ d *ᵥ
          ((u : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) *ᵥ x) = x ⬝ᵥ Uℝ d *ᵥ x} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    change ((u : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ).det = 1 ∧
      QEquiv ((u : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ᵀ * Uℝ d *
        (u : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)) (Uℝ d)) ↔ _
    rw [qequiv_iff_preserves]
  rw [e]
  exact (isClosed_eq Units.continuous_val.matrix_det continuous_const).inter
    (isClosed_iInter fun x => isClosed_eq ((Units.continuous_val.matrix_mulVec
      continuous_const).dotProduct (continuous_const.matrix_mulVec
        (Units.continuous_val.matrix_mulVec continuous_const))) continuous_const)

/-- **`K` is compact.** It is closed, and its elements and their inverses fix `hyp(i_n)` and
preserve `Q`, hence the positive definite form `P = Q + (w_1 + w_2)²/2`, so their entries are
bounded by `Rb d`. -/
theorem isCompact_Kst : IsCompact (Kst d : Set (GQ d)) := by
  let ι : GQ d → (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ :=
    fun g => ((g : (SOQ (bigU (Matrix.diagonal d))).pts ℝ) : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ)
  have hG : IsClosed ((GQ d : Subgroup ((SOQ (bigU (Matrix.diagonal d))).pts ℝ)) :
      Set ((SOQ (bigU (Matrix.diagonal d))).pts ℝ)) := isClosed_connectedComponent
  have hι : IsClosedEmbedding ι :=
    (isClosed_SOQ d).isClosedEmbedding_subtypeVal.comp hG.isClosedEmbedding_subtypeVal
  let B : Set (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-Rb d) (Rb d)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let T : Set (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ :=
    Units.embedProduct _ ⁻¹' (B ×ˢ (MulOpposite.op '' B))
  have hT : IsCompact T := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hB.prod (hB.image MulOpposite.continuous_op))
  have hB' : ∀ k : GQ d, k ∈ Kst d → ((ι k : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ) :
      Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) ∈ B := fun k hk =>
    Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j =>
      abs_le.1 (abs_entry_le d (g := (k : (SOQ (bigU (Matrix.diagonal d))).pts ℝ))
        ((mem_Kst_iff d k).1 hk) i j)
  have hsub : (Kst d : Set (GQ d)) ⊆ ι ⁻¹' T := fun g hg =>
    ⟨hB' g hg, ((ι g⁻¹ : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)ˣ) :
      Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ), hB' g⁻¹ (inv_mem hg), rfl⟩
  have hKc : IsClosed (Kst d : Set (GQ d)) := isClosed_eq (continuous_orbit d) continuous_const
  exact (hι.isCompact_preimage hT).of_isClosed_subset hKc hsub

end Compact


/-! ### Transport of proper discontinuity along an equivariant homeomorphism -/

theorem properlyDiscontinuousSMul_of_homeomorph {Γ X Y : Type*} [Group Γ] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction Γ X] [MulAction Γ Y] [ProperlyDiscontinuousSMul Γ X]
    (e : X ≃ₜ Y) (he : ∀ (γ : Γ) (x : X), e (γ • x) = γ • e x) :
    ProperlyDiscontinuousSMul Γ Y where
  finite_disjoint_inter_image {K L} hK hL := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (hK.image e.symm.continuous) (hL.image e.symm.continuous)).subset ?_
    intro γ hγ
    obtain ⟨y, ⟨x, hx, rfl⟩, hyL⟩ := hγ
    refine ⟨e.symm (γ • x), ⟨e.symm x, ⟨x, hx, rfl⟩, ?_⟩, ⟨γ • x, hyL, rfl⟩⟩
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]

/-! ### The Möbius action of `Γ` and the corollaries on `ℋ^{n+1}` -/

section Corollaries

open CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox

variable [hdF : Fact (∀ i, 0 < d i)]

/-- For a Möbius representation `φ`, `φ(γ)` acts on `ℋ^{n+1}` as the Möbius isometry of `γ`. -/
theorem smul_mobius {φ : SL2Q (Matrix.diagonal d) →* GQ d} (hφ : IsMobiusRep d hdF.out φ)
    (γ : SL2Q (Matrix.diagonal d)) (z : UH m) : φ γ • z = sl2Hom (tauSL2 d hdF.out γ) z := by
  apply hv_injective d hdF.out
  rw [hv_smul, ← hypU_eq_hv d hdF.out, ← hypU_eq_hv d hdF.out]
  exact hφ γ z

/-- **`O_Q(ℝ)°/K ≃ₜ ℋ^{n+1}`, equivariantly.** `K` (the stabilizer of `i_n`, equivalently of
`hyp(i_n) = (0,1,1,0,…,0)`) is compact, and `[g] ↦ g · i_n` is a homeomorphism
`O_Q(ℝ)°/K ≃ₜ UpperHalfSpace ℝⁿ` that is `O_Q(ℝ)°`-equivariant and intertwines the action of
`φ(γ)` with the Möbius isometry of `γ`, for every Möbius representation `φ`. -/
theorem quotient_homeomorph_onH {φ : SL2Q (Matrix.diagonal d) →* GQ d}
    (hφ : IsMobiusRep d hdF.out φ) :
    IsCompact (Kst d : Set (GQ d)) ∧ ∃ e : GQ d ⧸ Kst d ≃ₜ UH m,
      (∀ g : GQ d, e (g : GQ d ⧸ Kst d) = g • base m) ∧
      (∀ (g : GQ d) (y : GQ d ⧸ Kst d), e (g • y) = g • e y) ∧
      ∀ (γ : SL2Q (Matrix.diagonal d)) (y : GQ d ⧸ Kst d),
        e (φ γ • y) = sl2Hom (tauSL2 d hdF.out γ) (e y) :=
  ⟨isCompact_Kst d, homeoH d, homeoH_mk d, homeoH_smul d, fun γ y => by
    rw [homeoH_smul, smul_mobius d hφ]⟩

/-- The orbit of `z` under `φ(Γ)` (acting through `O_Q(ℝ)°`) is its Möbius orbit under `Γ`. -/
theorem orbit_eq_mobius {φ : SL2Q (Matrix.diagonal d) →* GQ d} (hφ : IsMobiusRep d hdF.out φ)
    (Γ : Subgroup (SL2Q (Matrix.diagonal d))) (z : UH m) :
    MulAction.orbit (Γ.map φ) z = {w | ∃ γ ∈ Γ, sl2Hom (tauSL2 d hdF.out γ) z = w} := by
  ext w
  constructor
  · rintro ⟨⟨_, γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, (smul_mobius d hφ γ z).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨φ γ, γ, hγ, rfl⟩, smul_mobius d hφ γ z⟩

instance instContinuousConstSMulSub (H : Subgroup (GQ d)) : ContinuousConstSMul H (UH m) :=
  ⟨fun γ => by
    change Continuous fun z => (γ : GQ d) • z
    exact continuous_const_smul _⟩

/-- **`thm:arithmeticity-main`, proper discontinuity on `ℋ^{n+1}`** (auto tex line 795): `φ(Γ)`,
`Γ = SL_2(𝒪)`, acts properly discontinuously on `ℋ^{n+1} = UpperHalfSpace ℝⁿ`, where `φ(γ)`
acts by the Möbius isometry of `γ` (`smul_mobius`). **Remaining hypotheses:** the black boxes
`MorrisCommensurableImage` and `BorelHarishChandra` (listed in `lean-auto/BLACKBOX-INVENTORY.md`).
-/
theorem arithmeticity_main_properlyDiscontinuous_onH (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* GQ d) (hφ : IsMobiusRep d hdF.out φ) :
    ProperlyDiscontinuousSMul (Γ.map φ) (UH m) := by
  have h := (Final.arithmeticity_main_properlyDiscontinuous_final d hdF.out hMorrisBB hBHC O hO
    hOs Γ hΓ φ hφ (Kst d) (isCompact_Kst d)).2
  exact properlyDiscontinuousSMul_of_homeomorph (homeoH d) fun γ y => homeoH_smul d (γ : GQ d) y

/-- **`thm:arithmeticity-main`, discrete orbits on `ℋ^{n+1}`** (auto tex line 795): "its orbits
on `ℋ^{n+1}` are discrete in the subspace topology". For `z ∈ ℋ^{n+1}`, the Möbius orbit
`{γ · z : γ ∈ Γ}` is discrete (and it is the orbit of `z` under `φ(Γ)`, `orbit_eq_mobius`).
**Remaining hypotheses:** the black boxes `MorrisCommensurableImage` and `BorelHarishChandra`. -/
theorem arithmeticity_main_orbit_isDiscrete_onH (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* GQ d) (hφ : IsMobiusRep d hdF.out φ) (z : UH m) :
    IsDiscrete {w | ∃ γ ∈ Γ, sl2Hom (tauSL2 d hdF.out γ) z = w} := by
  have := arithmeticity_main_properlyDiscontinuous_onH d hMorrisBB hBHC O hO hOs Γ hΓ φ hφ
  rw [← orbit_eq_mobius d hφ]
  exact DiscreteOrbits.orbit_isDiscrete z

/-- The map `φ(Γ)\O_Q(ℝ)° → φ(Γ)\ℋ^{n+1}`, `[g] ↦ [g · i_n]`. -/
noncomputable def piH (H : Subgroup (GQ d)) :
    Quotient (MulAction.orbitRel H (GQ d)) → Quotient (MulAction.orbitRel H (UH m)) :=
  Quotient.map' (fun g => g • base m) fun a b hab => by
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 hab
    refine MulAction.orbitRel_apply.2 ⟨γ, ?_⟩
    rw [← hγ]
    exact (mul_smul (γ : GQ d) b (base m)).symm

theorem piH_mk (H : Subgroup (GQ d)) (g : GQ d) :
    piH d H (Quotient.mk'' g) = Quotient.mk'' (g • base m) := rfl

theorem piH_surjective (H : Subgroup (GQ d)) : Function.Surjective (piH d H) := by
  intro w
  induction w using Quotient.inductionOn' with
  | h z => exact ⟨Quotient.mk'' (sect d hdF.out z), by rw [piH_mk, sect_smul]⟩

/-- **`thm:arithmeticity-main`, finite volume, on `ℋ^{n+1}`** (auto tex line 795):
"`Γ \ ℋ^{n+1}` has finite volume". The quotient measure `μ` on `φ(Γ)\O_Q(ℝ)°` of a Haar
measure `ν` is finite, and so is its push-forward to `φ(Γ)\ℋ^{n+1}` along the measurable
surjection `piH` induced by `g ↦ g · i_n`.
**Remaining hypotheses:** the black boxes `MorrisCommensurableImage` and `BorelHarishChandra`
(listed in `lean-auto/BLACKBOX-INVENTORY.md`), and the measure-theoretic data of `Final`
(`MeasurableSpace`/`BorelSpace` on `O_Q(ℝ)°`, Haar `ν`, `Countable`, invariance and measurability
instances, `μ` with `QuotientMeasureEqMeasurePreimage ν μ`, `HasFundamentalDomain`), plus a Borel
structure on `ℋ^{n+1}`. **Not proved:** that the push-forward measure is (a multiple of) the
hyperbolic Riemannian volume of `Γ\ℋ^{n+1}`; that needs the `G`-invariant measure on `G/K` and its
comparison with the Riemannian volume of `UpperHalfSpace`, neither of which is available. -/
theorem arithmeticity_main_finiteVolume_onH (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* GQ d) (hφ : IsMobiusRep d hdF.out φ)
    [MeasurableSpace (GQ d)] [BorelSpace (GQ d)]
    (ν : Measure (GQ d)) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (GQ d) ν]
    [MeasurableConstSMul (Γ.map φ) (GQ d)]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (GQ d))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (GQ d) ν]
    [MeasurableSpace (UH m)] [BorelSpace (UH m)] :
    IsFiniteMeasure μ ∧ IsFiniteMeasure (μ.map (piH d (Γ.map φ))) ∧
      Measurable (piH d (Γ.map φ)) ∧ Function.Surjective (piH d (Γ.map φ)) := by
  have hfin := Final.arithmeticity_main_finiteVolume_final d hdF.out hMorrisBB hBHC O hO hOs Γ hΓ
    φ hφ (Kst d) ν μ
  have hdq : Measurable (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) (Kst d)) :=
    measurable_from_quotient.2 (measurable_quotient_mk''.comp measurable_quotient_mk'')
  have hμ : IsFiniteMeasure μ := ⟨by
    have := hfin.measure_univ_lt_top
    rwa [Measure.map_apply hdq MeasurableSet.univ, Set.preimage_univ] at this⟩
  refine ⟨hμ, inferInstance, ?_, piH_surjective d _⟩
  exact measurable_from_quotient.2 (measurable_quotient_mk''.comp (continuous_orbit d).measurable)

end Corollaries


/-! ### The same statements for *the* Möbius representation `Final.mobiusRep` -/

section MobiusRep

open CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox

variable [hdF : Fact (∀ i, 0 < d i)]

/-- `thm:arithmeticity-main` on `ℋ^{n+1}` for `φ = Final.mobiusRep` (no `φ` quantified): proper
discontinuity of `φ(Γ)` on `ℋ^{n+1}` and discreteness of every Möbius orbit `{γ · z : γ ∈ Γ}`.
**Remaining hypotheses:** `MorrisCommensurableImage`, `BorelHarishChandra`. -/
theorem arithmeticity_main_onH_mobiusRep (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O) :
    ProperlyDiscontinuousSMul (Γ.map (Final.mobiusRep d hdF.out)) (UH m) ∧
      ∀ z : UH m, IsDiscrete {w | ∃ γ ∈ Γ, sl2Hom (tauSL2 d hdF.out γ) z = w} :=
  ⟨arithmeticity_main_properlyDiscontinuous_onH d hMorrisBB hBHC O hO hOs Γ hΓ _
      (Final.mobiusRep_isMobiusRep d hdF.out),
    arithmeticity_main_orbit_isDiscrete_onH d hMorrisBB hBHC O hO hOs Γ hΓ _
      (Final.mobiusRep_isMobiusRep d hdF.out)⟩

end MobiusRep

end CliffAuto.Arithmeticity.FinalOnH

