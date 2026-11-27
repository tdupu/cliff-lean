import CliffAuto.Representability.SymSpaceManifold
import TauCeti.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Subgroup.LieGroup
import TauCeti.Geometry.Lie.Subgroup.Atlas

/-!
# `ℋ^{n+1} ≅ SL_2(C_n)/SU_2(C_n) ≅ Spin_Q(ℝ)/K` as manifolds, without black boxes

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:symmetric-space`: `T:symmetric-space-clifford` (line 3973, "As symmetric spaces we have
`ℋ^{n+1} ≅ SL_2(C_n)/SU_2(C_n)`") and `thm:h-as-sym-space` (line 3999,
"`ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K = Spin_{n+1}(ℝ)` is a maximal compact subgroup").

`Representability/SymSpaceManifold.lean` derived the manifold forms of both theorems
(`T_symmetric_space_clifford_manifold`, `thm_h_as_sym_space_manifold`) from the black boxes
`HomogeneousSpaceManifold` and `OrbitTheorem` of `BlackBox/HomogeneousSpace.lean`. This file
proves the same conclusions **unconditionally** for our `G ⧸ K` (NIGHT-QUEUE item 87):
`T_symmetric_space_clifford_diffeo` and `thm_h_as_sym_space_diffeo` have exactly the statements
of those two theorems, with no hypotheses.

## Method

The quotient `G ⧸ K` (quotient topology) is homeomorphic to `X = UpperHalfSpace ℝⁿ` by
`SymSpaceManifold.homeoOfSection` (`[g] ↦ g • i_n`, continuous section `σ`). We give `G ⧸ K` the
manifold structure **transported from `X`** along this homeomorphism (`transportCS`: charts
`e ≫ c`; `transport_isManifold`, `transportDiffeo`). Then:

* the homeomorphism is a diffeomorphism by construction, and `[g] ↦ g • i_n` is it;
* the projection is `G → X → G ⧸ K`, the orbit map followed by the inverse diffeomorphism, so it
  is smooth;
* it is a submersion: for `g ∈ G` put `c = g σ(g • i_n)⁻¹` and `τ(y) = c σ(c⁻¹ • y)`; then `τ` is
  smooth, `orbit ∘ τ = id` and `τ(g • i_n) = g`, so `d(orbit)_g ∘ dτ = id` and `d(orbit)_g` is
  onto (`surjective_mfderiv_orbit`);
* the `G`-action on `G ⧸ K` is `(g, q) ↦ Φ⁻¹(g • Φ q)`, smooth.

The one non-formal input is the **smoothness of the section** `σ(x) = (√ζ, z/√ζ; 0, 1/√ζ)` as a
map into the Lie group `G` (whose structure is the one chosen by the closed-subgroup theorem,
`sl2Data`/`spinData`). Its composite with `G ⊂ M_2(C_n)ˣ` (resp. `Clf(Q)ˣ`) is visibly smooth
(`contMDiff_mat_sect`); `contMDiff_of_comp_subtypeVal` lifts this to `G` for **any**
embedded-Lie-subgroup structure on a closed subgroup, by comparing with Tau Ceti's slice-chart
structure (where the lift is `Subgroup.contMDiff_iff_comp_subtypeVal_chartedSpaceOfIsSliceChart`)
through the identity, a continuous homomorphism of Lie groups and hence smooth
(`TauCeti.Lie.contMDiff_of_continuous_monoidHom`).

## Main declarations

* `transportCS`, `transport_isManifold`, `transportDiffeo`: transport of a manifold structure
  along a homeomorphism.
* `contMDiff_of_comp_subtypeVal`: smooth maps into a closed subgroup with any
  embedded-Lie-subgroup structure.
* `surjective_mfderiv_orbit`, `quotCS`, `quotient_smooth`: the generic result for a smooth action
  with a smooth section of the orbit map.
* `contMDiff_sectSL2`, `contMDiff_sectSpin`: the sections are smooth.
* `sl2_quotient_smooth`, `spin_quotient_smooth`: all conclusions of the black box
  `HomogeneousSpaceManifold` (smooth manifold, smooth submersive projection, smooth action) plus
  the orbit diffeomorphism, for `SL_2(C_n)/SU_2(C_n)` and `Spin_Q(ℝ)/K`.
* `T_symmetric_space_clifford_diffeo`, `thm_h_as_sym_space_diffeo`: the statements of
  `SymSpaceManifold.T_symmetric_space_clifford_manifold` / `thm_h_as_sym_space_manifold` without
  black-box hypotheses.

## Remarks and divergences

* **Uniqueness (stated, not proved).** The transported structure is the unique smooth structure
  on `G ⧸ K` for which the projection `G → G ⧸ K` is a smooth submersion (a smooth submersion is
  a quotient map in the smooth category, so two such structures make the identity smooth both
  ways). Hence it is *the* homogeneous-space structure of Lee, ISM 2nd ed., Ch. 21 (theorem
  number unverified). Uniqueness is not formalized here.
* The model space of `G ⧸ K` is `Amb p = WithLp 2 (ℝⁿ × ℝ)`, the model of `UpperHalfSpace ℝⁿ`.
* All other conventions and divergences are those of `SymSpaceManifold` (norm topologies,
  `K` as the centralizer of `u`, "as symmetric spaces" read via the isometric action, maximal
  compactness proved elsewhere).
* To build, the four Tau Ceti modules `Manifold.Algebra.SMul`, `Lie.Exponential.Classification`,
  `Manifold.Algebra.Monoid` and `Lie.AutomaticSmoothness` were compiled (they had no oleans).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 87) on 2026-11-17, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Representability.SymSpaceDiffeo

open CliffAuto.Representability.SymSpaceManifold
open scoped Manifold ContDiff

/-! ### Transporting a manifold structure along a homeomorphism -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {Y : Type*} [TopologicalSpace Y]

/-- The `X`-valued single chart `e` on `Y`. -/
@[reducible] def chartedSpaceX (e : Y ≃ₜ X) : ChartedSpace X Y :=
  e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-- The manifold structure on `Y` transported from `X` along `e`: charts `e ≫ c`. -/
@[reducible] def transportCS (e : Y ≃ₜ X) : ChartedSpace E Y :=
  @ChartedSpace.comp E _ X _ Y _ _ (chartedSpaceX e)

theorem transport_isManifold [IsManifold 𝓘(ℝ, E) ∞ X] (e : Y ≃ₜ X) :
    letI := transportCS (E := E) e; IsManifold 𝓘(ℝ, E) ∞ Y := by
  let _ := transportCS (E := E) e
  exact
  { compatible := by
      rintro _ _ ⟨a, ha, c, hc, rfl⟩ ⟨a', ha', c', hc', rfl⟩
      have h1 : a = e.toOpenPartialHomeomorph := ha
      have h2 : a' = e.toOpenPartialHomeomorph := ha'
      subst h1 h2
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm,
        Homeomorph.toOpenPartialHomeomorph_symm_trans_self, OpenPartialHomeomorph.refl_trans]
      exact HasGroupoid.compatible hc hc' }

/-- `e` is a diffeomorphism for the transported structure. -/
def transportDiffeo [IsManifold 𝓘(ℝ, E) ∞ X] (e : Y ≃ₜ X) :
    letI := transportCS (E := E) e; Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Y X ∞ :=
  letI : ChartedSpace X Y := chartedSpaceX e
  letI := transportCS (E := E) e
  { toEquiv := e.toEquiv
    contMDiff_toFun := fun y => TauCeti.contMDiffAt_chartAt_comp (I := 𝓘(ℝ, E)) (X := X) y
    contMDiff_invFun := by
      intro x
      have key : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt X (e.symm x)).symm
          (chartAt X (e.symm x) (e.symm x)) := by
        refine contMDiffAt_iff.2 ⟨(chartAt X (e.symm x)).continuousAt_symm
          (mem_chart_target X (e.symm x)), ?_⟩
        refine contDiffWithinAt_id.congr_of_eventuallyEq ?_
          (writtenInExtChartAt_chartAt_symm_comp (I := 𝓘(ℝ, E)) (e.symm x)
            (mem_extChartAt_target (I := 𝓘(ℝ, E)) (e.symm x)))
        filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, E)) (e.symm x)] with z hz
        exact writtenInExtChartAt_chartAt_symm_comp (I := 𝓘(ℝ, E)) (e.symm x) hz
      have hx : chartAt X (e.symm x) (e.symm x) = x := e.apply_symm_apply x
      rw [hx] at key
      exact key }

theorem coe_transportDiffeo [IsManifold 𝓘(ℝ, E) ∞ X] (e : Y ≃ₜ X) :
    ⇑(transportDiffeo (E := E) e) = e := rfl

end Transport

/-! ### Smooth maps into an embedded Lie subgroup -/

section Embedded

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type w} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A type synonym for a subgroup, to carry a second (slice-chart) manifold structure. -/
def SliceK (K : Subgroup G) : Type w := K

instance (K : Subgroup G) : Group (SliceK K) := inferInstanceAs (Group K)
instance (K : Subgroup G) : TopologicalSpace (SliceK K) := inferInstanceAs (TopologicalSpace K)

/-- **Smooth maps into a closed subgroup.** For any embedded-Lie-subgroup structure `d` on a
closed subgroup `K` (finite-dimensional model), a map `f : M → K` is smooth as soon as its
composite with the inclusion `K ⊂ G` is. Proof: Tau Ceti's slice-chart structure on `K` has this
property, and the identity of `K` from the slice-chart structure to `d` is a continuous
homomorphism of Lie groups, hence smooth (Tau Ceti's automatic smoothness). -/
theorem contMDiff_of_comp_subtypeVal {K : Subgroup G} (hK : IsClosed (K : Set G))
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, E) K E')
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
    (f : M → K) (hf : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, E) ∞ (fun x => (f x : G))) :
    letI := d.chartedSpace; ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, E') ∞ f := by
  let _ : T2Space G := t2Space_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let _ : ContinuousMul G := continuousMul_of_contMDiffMul 𝓘(ℝ, E) ∞
  have hex := TauCeti.Lie.exists_isSliceChart_of_isClosed_subgroup (I := 𝓘(ℝ, E)) hK
  obtain ⟨q, Φ, -, h1, hslice, hΦ, hΦsymm⟩ := hex
  let S := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K).toSubmodule
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : FiniteDimensional ℝ S := inferInstance
  let cS : ChartedSpace S (SliceK K) := Subgroup.chartedSpaceOfIsSliceChart K Φ hslice h1
  let _ : LieGroup 𝓘(ℝ, S) ∞ (SliceK K) :=
    Subgroup.lieGroup_chartedSpaceOfIsSliceChart (I := 𝓘(ℝ, E)) K Φ hslice h1 hΦ hΦsymm
  let fs : M → SliceK K := f
  have hfs : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, S) ∞ fs :=
    (Subgroup.contMDiff_iff_comp_subtypeVal_chartedSpaceOfIsSliceChart (I := 𝓘(ℝ, E)) K Φ
      hslice h1 hΦ hΦsymm f).2 hf
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let idK : SliceK K →* K := MonoidHom.id K
  have hid : ContMDiff 𝓘(ℝ, S) 𝓘(ℝ, E') ∞ idK :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom idK continuous_id
  exact hid.comp hfs

end Embedded

/-! ### Right inverses and surjective differentials -/

section Surj

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {N : Type*} [TopologicalSpace N] [ChartedSpace EN N]

/-- If `f ∘ s = id` with `f`, `s` differentiable, then `df` is surjective at `s y`. -/
theorem surjective_mfderiv_of_comp_eq_id {f : M → N} {s : N → M} (y : N)
    (hf : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EN) f (s y))
    (hs : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, EM) s y) (h : f ∘ s = id) :
    Function.Surjective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) f (s y)) := by
  intro v
  refine ⟨mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) s y v, ?_⟩
  have hc := mfderiv_comp y hf hs
  rw [h, mfderiv_id] at hc
  have := congrArg (fun L => L v) hc
  exact this.symm

end Surj

/-! ### The homogeneous space `G ⧸ Stab(x₀)` from a smooth section -/

section Quotient

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {G : Type*} [TopologicalSpace G] [ChartedSpace EG G] [Group G] [LieGroup 𝓘(ℝ, EG) ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [MulAction G X]

omit [LieGroup 𝓘(ℝ, EG) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem contMDiff_orbit
    (hact : ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : G × X => q.1 • q.2)) (x₀ : X) :
    ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, E) ∞ (fun g : G => g • x₀) :=
  hact.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The orbit map `g ↦ g • x₀` is a submersion when it has a smooth section. -/
theorem surjective_mfderiv_orbit
    (hact : ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : G × X => q.1 • q.2))
    (x₀ : X) (σ : X → G) (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ σ) (hσx : ∀ x, σ x • x₀ = x)
    (g : G) : Function.Surjective (mfderiv 𝓘(ℝ, EG) 𝓘(ℝ, E) (fun g : G => g • x₀) g) := by
  set o : G → X := fun g => g • x₀
  set c : G := g * (σ (o g))⁻¹
  let τ : X → G := fun y => c * σ (c⁻¹ • y)
  have hτ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ τ :=
    contMDiff_const.mul (hσ.comp (hact.comp (contMDiff_const.prodMk contMDiff_id)))
  have hoτ : o ∘ τ = id := by
    funext y
    simp only [Function.comp_apply, id, τ, o, mul_smul, hσx, smul_inv_smul]
  have hτg : τ (o g) = g := by
    have h1 : c⁻¹ • o g = o g := by
      simp only [c, o, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, hσx]
    simp only [τ, h1, c, inv_mul_cancel_right]
  have key := surjective_mfderiv_of_comp_eq_id (o g)
    ((contMDiff_orbit hact x₀ (τ (o g))).mdifferentiableAt (by simp))
    ((hτ (o g)).mdifferentiableAt (by simp)) hoτ
  rw [hτg] at key
  exact key

variable (hact : ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : G × X => q.1 • q.2))
  (x₀ : X) (σ : X → G) (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ σ) (hσx : ∀ x, σ x • x₀ = x)

/-- The homeomorphism `G ⧸ Stab(x₀) ≃ₜ X`, `[g] ↦ g • x₀`. -/
def quotHomeo : G ⧸ MulAction.stabilizer G x₀ ≃ₜ X :=
  homeoOfSection x₀ (contMDiff_orbit hact x₀).continuous σ hσ.continuous hσx

/-- **The manifold structure on `G ⧸ Stab(x₀)`**, transported from `X` along `quotHomeo`. -/
@[reducible] def quotCS : ChartedSpace E (G ⧸ MulAction.stabilizer G x₀) :=
  transportCS (E := E) (quotHomeo hact x₀ σ hσ hσx)

/-- **Main generic theorem.** With the transported structure, `G ⧸ Stab(x₀)` is a smooth manifold,
the projection is smooth and a submersion, the `G`-action is smooth, and `[g] ↦ g • x₀` is a
diffeomorphism onto `X`. -/
theorem quotient_smooth :
    letI := quotCS hact x₀ σ hσ hσx
    IsManifold 𝓘(ℝ, E) ∞ (G ⧸ MulAction.stabilizer G x₀) ∧
    ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, E) ∞ (QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x₀) ∧
    (∀ g : G, Function.Surjective (mfderiv 𝓘(ℝ, EG) 𝓘(ℝ, E)
      (QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x₀) g)) ∧
    ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun q : G × (G ⧸ MulAction.stabilizer G x₀) => q.1 • q.2) ∧
    ∃ Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (G ⧸ MulAction.stabilizer G x₀) X ∞,
      ∀ g : G, Φ (g : G ⧸ MulAction.stabilizer G x₀) = g • x₀ := by
  let _ := quotCS hact x₀ σ hσ hσx
  have hman : IsManifold 𝓘(ℝ, E) ∞ (G ⧸ MulAction.stabilizer G x₀) :=
    transport_isManifold (quotHomeo hact x₀ σ hσ hσx)
  let Φ := transportDiffeo (E := E) (quotHomeo hact x₀ σ hσ hσx)
  have hΦ : ∀ g : G, Φ (g : G ⧸ MulAction.stabilizer G x₀) = g • x₀ := fun g => rfl
  have hmk : (QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x₀) =
      Φ.symm ∘ fun g : G => g • x₀ := by
    funext g; exact (Φ.symm_apply_apply (g : G ⧸ MulAction.stabilizer G x₀)).symm
  have hsmk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, E) ∞
      (QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x₀) := by
    rw [hmk]; exact Φ.symm.contMDiff.comp (contMDiff_orbit hact x₀)
  refine ⟨hman, hsmk, fun g => ?_, ?_, Φ, hΦ⟩
  · -- `mk = Φ⁻¹ ∘ orbit`; both differentials are surjective
    have hΦs : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm
        (Φ (g : G ⧸ MulAction.stabilizer G x₀))) :=
      surjective_mfderiv_of_comp_eq_id (g : G ⧸ MulAction.stabilizer G x₀)
        ((Φ.symm.contMDiff _).mdifferentiableAt (by simp))
        ((Φ.contMDiff _).mdifferentiableAt (by simp))
        (funext fun q => Φ.symm_apply_apply q)
    rw [hmk, mfderiv_comp g ((Φ.symm.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_orbit hact x₀ g).mdifferentiableAt (by simp))]
    exact hΦs.comp (surjective_mfderiv_orbit hact x₀ σ hσ hσx g)
  · -- `g • q = Φ⁻¹ (g • Φ q)`
    have heq : (fun q : G × (G ⧸ MulAction.stabilizer G x₀) => q.1 • q.2) =
        fun q => Φ.symm (q.1 • Φ q.2) := by
      funext q
      have h2 := Φ.apply_symm_apply (q.1 • Φ q.2)
      exact Φ.injective ((homeoOfSection_smul x₀ (contMDiff_orbit hact x₀).continuous σ
        hσ.continuous hσx q.1 q.2).trans h2.symm)
    rw [heq]
    exact Φ.symm.contMDiff.comp (hact.comp (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)))

end Quotient

/-! ### The section `x ↦ (√ζ, z/√ζ; 0, 1/√ζ)` is smooth -/

section Concrete

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Representability.SymSpace
open CliffAuto.Mobius.IsometriesRiemannian
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)
local notation "CQ" => CliffordAlgebra (glgQ (sumSq (Fin p)))

attribute [local instance] normedRingC normedAlgebraC completeSpaceC
attribute [local instance] normedRingM normedAlgebraM completeSpaceM
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace
attribute [local instance] SpinKCompact.finCQ normedRingCQ normedAlgebraCQ completeSpaceCQ

variable (p) in
/-- The matrix of the section, `y ↦ (√ζ, z/√ζ; 0, 1/√ζ)` for `y = z + i_n ζ`, on all of
`V_{n+1}` (meaningful for `ζ > 0`). -/
def secF (y : E (p + 1)) : M₂ :=
  Real.sqrt (ht y) • (!![1, 0; 0, 0] : M₂) + (Real.sqrt (ht y))⁻¹ • upL p (zpart y) +
    (Real.sqrt (ht y))⁻¹ • (!![0, 0; 0, 1] : M₂)

theorem mat_upper_eq_secF (x : Hyp p) : mat (upper x) = secF p x.1 := mat_upper x

theorem contDiffAt_secF {y : E (p + 1)} (hy : 0 < ht y) : ContDiffAt ℝ ∞ (secF p) y := by
  have hs : ContDiffAt ℝ ∞ (fun y : E (p + 1) => Real.sqrt (ht y)) y :=
    contDiff_ht.contDiffAt.sqrt hy.ne'
  have hsi : ContDiffAt ℝ ∞ (fun y : E (p + 1) => (Real.sqrt (ht y))⁻¹) y :=
    hs.inv (Real.sqrt_pos.2 hy).ne'
  have hz : ContDiff ℝ ∞ (fun y : E (p + 1) => upL p (zpart y)) :=
    (contDiff_lin (upL p)).comp (contDiff_lin (zpartL p))
  exact ((hs.smul contDiffAt_const).add (hsi.smul hz.contDiffAt)).add (hsi.smul contDiffAt_const)

/-- `x ↦ mat(σ(x))` is smooth on `UpperHalfSpace ℝⁿ`. -/
theorem contMDiff_mat_sect :
    ContMDiff 𝓘(ℝ, Amb p) 𝓘(ℝ, M₂) ∞ fun x : UH p => mat (upper ((hypE p).symm x)) := by
  intro x
  have hpos : 0 < ht (toAmb.symm (x : Amb p)) := by
    have := ((hypE p).symm x).2
    rwa [coe_hypE_symm] at this
  have hin : ContMDiff 𝓘(ℝ, Amb p) 𝓘(ℝ, E (p + 1)) ∞
      (fun x : UH p => toAmbL.symm (x : Amb p)) :=
    (toAmbL (p := p)).symm.contDiff.contMDiff.comp
      (TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top)
  have heq : (fun x : UH p => mat (upper ((hypE p).symm x))) =
      secF p ∘ fun x : UH p => toAmbL.symm (x : Amb p) := by
    funext x; rw [mat_upper_eq_secF, coe_hypE_symm]; rfl
  rw [heq]
  exact (contDiffAt_secF hpos).contMDiffAt.comp x (hin x)

/-- **The section `sectSL2 : ℋ^{n+1} → SL_2(C_n)` is smooth** (for the Lie group structure
`sl2Data`). -/
theorem contMDiff_sectSL2 : ContMDiff 𝓘(ℝ, Amb p) 𝓘(ℝ, Esl p) ∞ (sectSL2 p) := by
  refine contMDiff_of_comp_subtypeVal isClosed_sl2U (sl2Data p) (sectSL2 p) ?_
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  exact contMDiff_mat_sect

/-- **The section `sectSpin : ℋ^{n+1} → Spin_Q(ℝ)` is smooth** (for `spinData`). -/
theorem contMDiff_sectSpin : ContMDiff 𝓘(ℝ, Amb p) 𝓘(ℝ, Espin p) ∞ (sectSpin p) := by
  refine contMDiff_of_comp_subtypeVal isClosed_spinU (spinData p) (sectSpin p) ?_
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  exact (contDiff_lin (SpinKCompact.psiLin p)).contMDiff.comp contMDiff_mat_sect

/-! ### The manuscript statements without black boxes -/

/-- **`SL_2(C_n)/SU_2(C_n)` as a smooth manifold**, with all the conclusions of the black box
`HomogeneousSpaceManifold` for this quotient, and the orbit diffeomorphism. -/
theorem sl2_quotient_smooth :
    ∃ (_ : ChartedSpace (Amb p) (sl2U p ⧸ su2U p)),
      IsManifold 𝓘(ℝ, Amb p) ∞ (sl2U p ⧸ su2U p) ∧
      ContMDiff 𝓘(ℝ, Esl p) 𝓘(ℝ, Amb p) ∞ (QuotientGroup.mk : sl2U p → sl2U p ⧸ su2U p) ∧
      (∀ g : sl2U p, Function.Surjective (mfderiv 𝓘(ℝ, Esl p) 𝓘(ℝ, Amb p)
        (QuotientGroup.mk : sl2U p → sl2U p ⧸ su2U p) g)) ∧
      ContMDiff (𝓘(ℝ, Esl p).prod 𝓘(ℝ, Amb p)) 𝓘(ℝ, Amb p) ∞
        (fun q : sl2U p × (sl2U p ⧸ su2U p) => q.1 • q.2) ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (sl2U p ⧸ su2U p) (UH p) ∞,
        ∀ g : sl2U p, Φ (g : sl2U p ⧸ su2U p) = g • base p := by
  rw [← stabilizer_sl2U]
  exact ⟨quotCS contMDiff_sl2U_smul (base p) (sectSL2 p) contMDiff_sectSL2 sectSL2_smul,
    quotient_smooth contMDiff_sl2U_smul (base p) (sectSL2 p) contMDiff_sectSL2 sectSL2_smul⟩

/-- **`Spin_Q(ℝ)/K` as a smooth manifold**, with the conclusions of `HomogeneousSpaceManifold`
and the orbit diffeomorphism. -/
theorem spin_quotient_smooth :
    ∃ (_ : ChartedSpace (Amb p) (spinU p ⧸ KU p)),
      IsManifold 𝓘(ℝ, Amb p) ∞ (spinU p ⧸ KU p) ∧
      ContMDiff 𝓘(ℝ, Espin p) 𝓘(ℝ, Amb p) ∞ (QuotientGroup.mk : spinU p → spinU p ⧸ KU p) ∧
      (∀ g : spinU p, Function.Surjective (mfderiv 𝓘(ℝ, Espin p) 𝓘(ℝ, Amb p)
        (QuotientGroup.mk : spinU p → spinU p ⧸ KU p) g)) ∧
      ContMDiff (𝓘(ℝ, Espin p).prod 𝓘(ℝ, Amb p)) 𝓘(ℝ, Amb p) ∞
        (fun q : spinU p × (spinU p ⧸ KU p) => q.1 • q.2) ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, Amb p) 𝓘(ℝ, Amb p) (spinU p ⧸ KU p) (UH p) ∞,
        ∀ z : spinU p, Φ (z : spinU p ⧸ KU p) = z • base p := by
  rw [← stabilizer_spinU]
  exact ⟨quotCS contMDiff_spinU_smul (base p) (sectSpin p) contMDiff_sectSpin sectSpin_smul,
    quotient_smooth contMDiff_spinU_smul (base p) (sectSpin p) contMDiff_sectSpin sectSpin_smul⟩

/-- **`T:symmetric-space-clifford`, manifold form, unconditional** (auto tex, label
`T:symmetric-space-clifford`, line 3973):

> As symmetric spaces we have `ℋ^{n+1} ≅ SL_2(C_n)/SU_2(C_n)`.

Exactly the conclusion of `SymSpaceManifold.T_symmetric_space_clifford_manifold`, without the
hypotheses `HomogeneousSpaceManifold`, `OrbitTheorem`: `SL_2(C_n)/SU_2(C_n)` is a smooth
manifold (model `F = Amb p`, structure transported from `ℋ^{n+1}`), the projection is smooth,
and `[g] ↦ g · i_n` is a diffeomorphism onto `UpperHalfSpace ℝⁿ = ℋ^{n+1}`. The projection is
moreover a submersion and the action smooth (`sl2_quotient_smooth`); the structure is the unique
one with submersive projection (not formalized). -/
theorem T_symmetric_space_clifford_diffeo :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (sl2U p ⧸ su2U p)),
      IsManifold 𝓘(ℝ, F) ∞ (sl2U p ⧸ su2U p) ∧
      ContMDiff 𝓘(ℝ, Esl p) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : sl2U p → sl2U p ⧸ su2U p) ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, Amb p) (sl2U p ⧸ su2U p) (UH p) ∞,
        ∀ g : sl2U p, Φ (g : sl2U p ⧸ su2U p) = g • base p := by
  obtain ⟨c, h1, h2, -, -, Φ, hΦ⟩ := sl2_quotient_smooth (p := p)
  exact ⟨Amb p, inferInstance, inferInstance, c, h1, h2, Φ, hΦ⟩

/-- **`thm:h-as-sym-space`, manifold form, unconditional** (auto tex, label
`thm:h-as-sym-space`, line 3999):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K = Spin_{n+1}(ℝ)` is a maximal compact subgroup of
> `Spin_{1,n+1}(ℝ)`.

Exactly the conclusion of `SymSpaceManifold.thm_h_as_sym_space_manifold`, without black-box
hypotheses: `Spin_Q(ℝ)/K` (`K = KU`, the centralizer of `u`) is a smooth manifold with smooth
projection, and `[z] ↦ z · i_n` is a diffeomorphism onto `UpperHalfSpace ℝⁿ`. Submersivity of
the projection and smoothness of the action: `spin_quotient_smooth`. Maximal compactness of `K`
is not part of this statement (see `SymSpaceManifold`, `SpinKCompact`). -/
theorem thm_h_as_sym_space_diffeo :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : ChartedSpace F (spinU p ⧸ KU p)),
      IsManifold 𝓘(ℝ, F) ∞ (spinU p ⧸ KU p) ∧
      ContMDiff 𝓘(ℝ, Espin p) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : spinU p → spinU p ⧸ KU p) ∧
      ∃ Φ : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, Amb p) (spinU p ⧸ KU p) (UH p) ∞,
        ∀ z : spinU p, Φ (z : spinU p ⧸ KU p) = z • base p := by
  obtain ⟨c, h1, h2, -, -, Φ, hΦ⟩ := spin_quotient_smooth (p := p)
  exact ⟨Amb p, inferInstance, inferInstance, c, h1, h2, Φ, hΦ⟩

end Concrete


end CliffAuto.Representability.SymSpaceDiffeo

