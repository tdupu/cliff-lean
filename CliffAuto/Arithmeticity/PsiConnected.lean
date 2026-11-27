import CliffAuto.Arithmeticity.ConstructPsi
import CliffAuto.Mobius.IsometriesItem5
import CliffAuto.Intro
import CliffAuto.Representability.SpinPerpStandard

/-!
# `thm:arithmeticity`: discharging `hconn` (NIGHT-QUEUE item 80)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, proof of
`thm:arithmeticity` (theorem at line 4322): `ψ = Ψ_ℝ ∘ ι` takes values in `O_Q(ℝ)°`.

`ConstructPsi.lean` (item 77) proves the arithmeticity theorems for `Ψ = ρ ∘ ψ` under the
hypothesis `hconn : ∀ g, Ψ_ℝ(ι g) ∈ O_Q(ℝ)°`, where `O_Q(ℝ)° = OQc (bigU M)` is Mathlib's
`Subgroup.connectedComponentOfOne` of `SO_Q(ℝ) = (SOQ (bigU M)).pts ℝ` (matrix topology). This
file proves `hconn` when `q_ℝ` is positive definite.

## Main declarations

* `conjMat K : (V ≃ₗ V) →* GL_n(ℝ)`, `T ↦ [K T K⁻¹]` (standard basis), continuous for the
  topology `topGL` of `Mobius/IsometriesItem5.lean` (`continuous_conjMat`).
* `soMap M hpos : SO(QQ m) →* SO_Q(ℝ)`, the continuous isomorphism-on-the-nose transport along
  the isometry `E : Q_{q_M} ≅ Q_{sumSq}` (`glgQIsometry` of `qR_isometry_sumSq`, `Intro.lean`);
  `continuous_soMap`.
* `rhoSO_eq_soMap`: for `A ∈ SL_2(Clf(q_ℝ))`, `ρ_A = soMap (π(y))` with
  `y = E_*(ψ(A)) ∈ Spin(QQ m)` (`SpinTransport.equiv_mem_glgSpin`).
* **`rhoSO_mem_OQc`**, **`Psi_map_mem_OQc`**, **`hconn_Psi`**: the discharge of `hconn`.
* `thm_arithmeticity_Psi_conn`, `thm_arithmeticity_Psi_psi_conn`,
  `arithmeticity_main_discrete_Psi_conn`, `arithmeticity_main_properlyDiscontinuous_Psi_conn`,
  `arithmeticity_main_orbit_isDiscrete_Psi_conn`, `arithmeticity_main_finiteVolume_Psi_conn`:
  the `*_Psi` theorems of `ConstructPsi.lean` without `hconn`.

## Proof

Route (a) of the queue row, by transport rather than by re-proving the time-orientation
argument: since `q_ℝ` is positive definite, `q_ℝ ≅ sumSq` and hence `glgQ(q_ℝ) ≅ glgQ(sumSq)`
(`E`). For `A ∈ SL_2(Clf(q_ℝ))`, `x = ψ(A) ∈ Spin(glgQ q_ℝ)`; `y = E_* x ∈ Spin(glgQ sumSq)`
and `E ∘ ρ_A ∘ E⁻¹ = π(y)` (compare `ι(E ρ_A v) = y ι(E v) y^*`). By `mem_Rg_iff_mem_Cg`
(`IsometriesItem5`: the image of `Spin` in `SO(QQ)` is `SO(QQ)°`), `π(y) ∈ SO(QQ)°`. The map
`T ↦ [eVec E⁻¹ T E eVec⁻¹]` is a continuous homomorphism `SO(QQ) → SO_Q(ℝ)`, so it maps the
identity component into the identity component; its value at `π(y)` is `rhoMat A`.

## Divergences / added hypotheses

* Added hypothesis `hpos : (qR M ℝ).PosDef` (the paper's `q` is positive definite; for an
  indefinite `q` the statement is not proved here).
* `hM : det(M + Mᵀ) ≠ 0` is kept because `Psi M hM` takes it (it follows from `hpos` but is not
  derived here).
* `hG` is kept (item 79 is not imported; `SL2Semisimple` is not imported).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 80) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.PsiConnected

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders CliffAuto.Arithmeticity
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.Arithmeticity.ConstructPsi
open CliffAuto.Mobius.IsometriesItem5 CliffAuto.BlackBox Matrix CliffordAlgebra

attribute [local instance] invTwo topGL isTopologicalGroup_GL

section Conj

variable {p n : ℕ}

/-- `T ↦ K T K⁻¹`. -/
noncomputable def conjE {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (K : V ≃ₗ[ℝ] W) : (V ≃ₗ[ℝ] V) →* (W ≃ₗ[ℝ] W) where
  toFun T := K.symm.trans (T.trans K)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- `T ↦ [K T K⁻¹] ∈ GL_n(ℝ)` (standard basis). -/
noncomputable def conjMat (K : VQ p ≃ₗ[ℝ] (Fin n → ℝ)) :
    (VQ p ≃ₗ[ℝ] VQ p) →* (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  (Units.map (LinearMap.toMatrixAlgEquiv' : Module.End ℝ (Fin n → ℝ) ≃ₐ[ℝ] _).toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin n → ℝ)).symm.toMonoidHom.comp
      (conjE K))

theorem conjMat_val (K : VQ p ≃ₗ[ℝ] (Fin n → ℝ)) (T : VQ p ≃ₗ[ℝ] VQ p) :
    ((conjMat K T : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix' (K.toLinearMap ∘ₗ T.toLinearMap ∘ₗ K.symm.toLinearMap) := rfl

theorem continuous_apply_lin (φ : VQ p →ₗ[ℝ] ℝ) (w : VQ p) :
    Continuous fun T : VQ p ≃ₗ[ℝ] VQ p => φ (T w) := by
  have h : ∀ T : VQ p ≃ₗ[ℝ] VQ p, φ (T w) = ∑ l, ∑ k,
      (bQ p).repr w l * ((bQ p).repr (T (bQ p l)) k * φ (bQ p k)) := by
    intro T
    conv_lhs => rw [← (bQ p).sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← (bQ p).sum_repr (T (bQ p l))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  simp_rw [h]
  exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((continuous_entry k l).mul continuous_const)

theorem continuous_conjMat (K : VQ p ≃ₗ[ℝ] (Fin n → ℝ)) : Continuous (conjMat K) := by
  have hval : ∀ K : VQ p ≃ₗ[ℝ] (Fin n → ℝ), Continuous fun T =>
      ((conjMat K T : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    intro K
    refine continuous_matrix fun i j => ?_
    simp only [conjMat_val, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact continuous_apply_lin ((LinearMap.proj i).comp K.toLinearMap) _
  refine Units.continuous_iff.2 ⟨hval K, ?_⟩
  have : (fun T => (((conjMat K T)⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) =
      (fun T => ((conjMat K T : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) ∘
        (fun T => T⁻¹) := by
    funext T; simp [map_inv]
  rw [this]
  exact (hval K).comp continuous_inv

end Conj

section Transport

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (hpos : (qR M ℝ).PosDef)

/-- The isometry `glgQ(q_ℝ) ≅ glgQ(sumSq) = QQ m`. -/
noncomputable def isoE : (glgQ (qR M ℝ)).IsometryEquiv (QQ m) :=
  CliffAuto.Intro.glgQIsometry (Classical.choice (CliffAuto.Intro.qR_isometry_sumSq M hpos))

/-- The coordinates `eVec ∘ E⁻¹ : VQ m → ℝ^{3+m}`. -/
noncomputable def coordK : VQ m ≃ₗ[ℝ] (Fin (3 + m) → ℝ) :=
  (isoE M hpos).symm.toLinearEquiv.trans eVec

theorem coordK_apply (u : VQ m) : coordK M hpos u = eVec ((isoE M hpos).symm u) := rfl

theorem conjMat_mem (T : SO m) :
    conjMat (coordK M hpos) (T : VQ m ≃ₗ[ℝ] VQ m) ∈ (SOQ (bigU M)).pts ℝ := by
  obtain ⟨hTo, hTd⟩ := TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.1 T.2
  have hG := conjMat_val (coordK M hpos) (T : VQ m ≃ₗ[ℝ] VQ m)
  refine ⟨?_, ?_⟩
  · rw [hG, LinearMap.det_toMatrix']
    have := LinearMap.det_conj (T : VQ m ≃ₗ[ℝ] VQ m).toLinearMap (coordK M hpos)
    rw [this, ← LinearEquiv.coe_det, hTd, Units.val_one]
  · refine (qequiv_iff_preserves _ _).2 fun x => ?_
    rw [hG, LinearMap.toMatrix'_mulVec]
    obtain ⟨u, rfl⟩ := (coordK M hpos).surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [coordK_apply, quad_eVec, QuadraticMap.IsometryEquiv.map_app]
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff.1 hTo u]

/-- The transport `SO(QQ m) → SO_Q(ℝ)`, `T ↦ [eVec E⁻¹ T E eVec⁻¹]`. -/
noncomputable def soMap : SO m →* (SOQ (bigU M)).pts ℝ :=
  ((conjMat (coordK M hpos)).comp (SO m).subtype).codRestrict _ (conjMat_mem M hpos)

theorem continuous_soMap : Continuous (soMap M hpos) :=
  ((continuous_conjMat (coordK M hpos)).comp continuous_subtype_val).subtype_mk _

variable (hM : (M + Mᵀ).det ≠ 0)

theorem rhoSO_eq_soMap (a : glgSL2Subgroup (qR M ℝ)) :
    ∃ T : SO m, T ∈ Subgroup.connectedComponentOfOne (SO m) ∧ rhoSO M ℝ hM a = soMap M hpos T := by
  set E := isoE M hpos
  have hA : gm M a ∈ glgSL2 (qR M ℝ) := (glgSL2Subgroup_mem_iff _).1 a.2
  set x := glgPsiC (qR M ℝ) (gm M a)
  have hx : x ∈ glgSpin (glgQ (qR M ℝ)) := (glgPsiC_mem_spin_iff _).2 hA
  have hy : equivOfIsometry E x ∈ glgSpin (QQ m) := SpinTransport.equiv_mem_glgSpin E hx
  have hys : equivOfIsometry E x ∈ (spinGroup (QQ m) : Set (CliffordAlgebra (QQ m))) := by
    rw [← SpinGroupBridge.glgSpin_eq_spinGroup QQ_nondegenerate QQ_isUnit]; exact hy
  let y : spinGroup (QQ m) := ⟨_, hys⟩
  have hkey : ∀ v, E (rho M (gm M a) v) = (piO y : VQ m ≃ₗ[ℝ] VQ m) (E v) := by
    intro v
    apply ι_injective (QQ m)
    rw [ι_piO, SpinGroupBridge.star_eq_reverse_of_even hy.1]
    have h1 := ι_rho M (presX_of_mem M hA.1) v
    have h2 := congrArg (equivOfIsometry E) h1
    rw [map_mul, map_mul, SpinTransport.equiv_reverse, equivOfIsometry_apply, map_apply_ι,
      equivOfIsometry_apply (e := E) (ι _ v), map_apply_ι] at h2
    exact h2
  refine ⟨piSO y, ?_, ?_⟩
  · rw [← mem_Cg_iff, ← mem_Rg_iff_mem_Cg]
    exact ⟨y, rfl⟩
  · refine Subtype.ext (Units.ext ?_)
    rw [rhoSO_val]
    change rhoMat M (gm M a) = LinearMap.toMatrix' _
    rw [rhoMat]
    congr 1
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (eVec : WQ m ℝ ≃ₗ[ℝ] _).surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have hEE' : ∀ w, E.symm (E w) = w := fun w => E.toLinearEquiv.symm_apply_apply w
    have hEE : E.symm (E v) = v := hEE' v
    have hK : (coordK M hpos).symm (eVec v) = E v := by
      rw [LinearEquiv.symm_apply_eq, coordK_apply, hEE]
    change eVec (rho M (gm M a) v) =
      coordK M hpos ((piO y : VQ m ≃ₗ[ℝ] VQ m) ((coordK M hpos).symm (eVec v)))
    rw [hK, coordK_apply, ← hkey, hEE']

include hpos in
/-- **`ρ ∘ ψ_ℝ` takes values in `O_Q(ℝ)°`** for positive definite `q_ℝ`. -/
theorem rhoSO_mem_OQc (a : glgSL2Subgroup (qR M ℝ)) : rhoSO M ℝ hM a ∈ OQc (bigU M) := by
  obtain ⟨T, hT, he⟩ := rhoSO_eq_soMap M hpos hM a
  rw [he]
  have h := (continuous_soMap M hpos).image_connectedComponent_subset (1 : SO m) ⟨T, hT, rfl⟩
  rw [map_one] at h
  exact h

include hpos in
/-- `Ψ_ℝ` takes values in `O_Q(ℝ)°`. -/
theorem Psi_map_mem_OQc (g : (SL2C M).pts ℝ) : (Psi M hM).map ℝ g ∈ OQc (bigU M) := by
  rw [Psi_map_apply]
  exact rhoSO_mem_OQc M hpos hM _

include hpos in
/-- **`hconn` discharged** (for positive definite `q_ℝ`). -/
theorem hconn_Psi : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M) :=
  fun _ => Psi_map_mem_OQc M hpos hM _

end Transport

section Packaged

open SOSemisimple MeasureTheory CliffAuto.Orders.ClosedUnderConj

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (hpos : (qR M ℝ).PosDef)
  (hM : (M + Mᵀ).det ≠ 0)

/-- **`thm:arithmeticity`** (line 4322) with `Ψ`, `hΨ` and `hconn` discharged; added
hypothesis `hpos : q_ℝ` positive definite. Remaining: `MorrisCommensurableImage`, `hM`, `hG`,
`hσ`. -/
theorem thm_arithmeticity_Psi_conn (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M),
      ∀ g, σ (psiOf M (Psi M hM) (hconn_Psi M hpos hM) g) = φ g) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map φ) :=
  thm_arithmeticity_Psi M hM hMorrisBB O hO hOs Γ hΓ hG (hconn_Psi M hpos hM) φ hσ

/-- `thm:arithmeticity` for `φ = ψ = Ψ_ℝ ∘ ι` (no `hσ`, no `hconn`). -/
theorem thm_arithmeticity_Psi_psi_conn (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M)) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map (psiOf M (Psi M hM) (hconn_Psi M hpos hM))) :=
  thm_arithmeticity_Psi_psi M hM hMorrisBB O hO hOs Γ hΓ hG (hconn_Psi M hpos hM)

/-- `thm:arithmeticity-main`, discreteness, without `hconn`. -/
theorem arithmeticity_main_discrete_Psi_conn (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M),
      ∀ g, σ (psiOf M (Psi M hM) (hconn_Psi M hpos hM) g) = φ g) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU M))) : Set (OQc (bigU M))) :=
  arithmeticity_main_discrete_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ hG (hconn_Psi M hpos hM) φ hσ

set_option synthInstance.maxHeartbeats 200000 in
/-- Proper discontinuity, without `hconn`. -/
theorem arithmeticity_main_properlyDiscontinuous_Psi_conn (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M),
      ∀ g, σ (psiOf M (Psi M hM) (hconn_Psi M hpos hM) g) = φ g)
    (K : Subgroup (OQc (bigU M))) (hK : IsCompact (K : Set (OQc (bigU M)))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M)) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ hG
    (hconn_Psi M hpos hM) φ hσ K hK

set_option synthInstance.maxHeartbeats 200000 in
/-- Discrete orbits on `O_Q(ℝ)°/K`, without `hconn`. -/
theorem arithmeticity_main_orbit_isDiscrete_Psi_conn (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M),
      ∀ g, σ (psiOf M (Psi M hM) (hconn_Psi M hpos hM) g) = φ g)
    (K : Subgroup (OQc (bigU M))) [T2Space (OQc (bigU M) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU M) ⧸ K)] (hK : IsCompact (K : Set (OQc (bigU M))))
    (x : OQc (bigU M) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  arithmeticity_main_orbit_isDiscrete_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ hG
    (hconn_Psi M hpos hM) φ hσ K hK x

/-- Finite volume, without `hconn`. -/
theorem arithmeticity_main_finiteVolume_Psi_conn (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M),
      ∀ g, σ (psiOf M (Psi M hM) (hconn_Psi M hpos hM) g) = φ g)
    (K : Subgroup (OQc (bigU M)))
    [MeasurableSpace (OQc (bigU M))] [BorelSpace (OQc (bigU M))]
    (ν : Measure (OQc (bigU M))) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (OQc (bigU M)) ν]
    [MeasurableConstSMul (Γ.map φ) (OQc (bigU M))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (OQc (bigU M)))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (OQc (bigU M)) ν] :
    IsFiniteMeasure (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) K)) :=
  arithmeticity_main_finiteVolume_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ hG
    (hconn_Psi M hpos hM) φ hσ K ν μ

end Packaged


end CliffAuto.Arithmeticity.PsiConnected
