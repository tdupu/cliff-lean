import CliffAuto.Arithmeticity.FinalOnH
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# `thm:arithmeticity-main`: finite *hyperbolic* volume of `Γ \ ℋ^{n+1}` (NIGHT-QUEUE item 85)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`thm:arithmeticity-main` (line 795):

> […] As a consequence the group `Γ = PSL_2(𝒪) ⊂ PSL_2(ℂ_n)` with its subspace topology is
> discrete, its orbits on `ℋ^{n+1}` are discrete in the subspace topology, and `Γ \ ℋ^{n+1}` has
> finite volume.

`Arithmeticity/FinalOnH.lean` proves finiteness for the push-forward of the quotient measure of a
Haar measure of `G = O_Q(ℝ)°`. This file proves it for the **hyperbolic volume** of `ℋ^{n+1}`: the
Riemannian volume measure (Tau Ceti `TauCeti.riemannianVolume`) of `UpperHalfSpace ℝⁿ` with its
hyperbolic metric `(‖dx‖² + dt²)/t²`.

## Method (no black box)

1. `affGroup`: `ℋ^{n+1}` is the affine group `ℝⁿ ⋊ ℝ_{>0}`, `(x, t)(y, s) = (x + t y, t s)`, a
   locally compact second countable topological group (`isTopologicalGroup_aff`). Left
   multiplication by `z` is Tau Ceti's similarity isometry `affL z`, so the hyperbolic volume is a
   left invariant measure, finite on compacts (`isMulLeftInvariant_hypVol`).
2. `sl2Hom_upperU`, `sect_smul_eq_affL`: the section `sect z = ρ(τ⁻¹(√t, x/√t; 0, 1/√t)) ∈ O_Q(ℝ)°`
   acts on `ℋ^{n+1}` as left multiplication by `z`. Hence the push-forward `orb_* ν` of a Haar
   measure `ν` of `G` along `g ↦ g · i_n` (equivalently along `G → G/K ≃ₜ ℋ^{n+1}`, `homeoH`) is
   `G`-invariant (`map_smul_orbMeasure`) and a Haar measure of the affine group
   (`isHaarMeasure_orbMeasure`; finite on compacts because `orb⁻¹(C) ⊆ sect(C)·K`, `K` compact).
3. Uniqueness of Haar measure (Mathlib `Measure.isMulLeftInvariant_eq_smul`) on the affine
   group gives **`hypVol_eq_smul`**: `vol = c • orb_* ν`. In particular the hyperbolic volume is
   `O_Q(ℝ)°`-invariant (`smulInvariantMeasure_hypVol`). Uniqueness for `G/K` itself is not needed:
   the simply transitive affine subgroup reduces it to uniqueness of Haar measure on a group.
4. `isFundamentalDomain_preimage_orb`: if `c ≠ 0`, the preimage of a fundamental domain of
   `H ≤ G` on `(ℋ^{n+1}, vol)` is a fundamental domain of `H` on `(G, ν)`; its `ν`-measure is the
   total mass of the quotient measure `μ`, finite by `FinalOnH`. If `c = 0`, `vol = 0`.

## Main declarations

* **`arithmeticity_main_hypVolume_fundamentalDomain_lt_top`**: every fundamental domain
  `A ⊆ ℋ^{n+1}` of `φ(Γ)` for the hyperbolic volume has `vol A < ∞`.
* **`arithmeticity_main_finiteHypVolume_onH`**: `vol` is `φ(Γ)`-invariant, every fundamental
  domain has finite volume, and `covolume (φ Γ) ℋ^{n+1} vol < ∞`.
* `hypVol_eq_smul`, `smulInvariantMeasure_hypVol`, `isHaarMeasure_orbMeasure`,
  `isFundamentalDomain_preimage_orb`, `sl2Hom_upperU`.

## Remaining hypotheses

* The black boxes `MorrisCommensurableImage` and `BorelHarishChandra` and the measure data of
  `FinalOnH.arithmeticity_main_finiteVolume_onH` (Borel structure and Haar `ν` on `O_Q(ℝ)°`,
  `Countable`, invariance and measurability instances, `μ` with
  `QuotientMeasureEqMeasurePreimage ν μ`, `HasFundamentalDomain (φ Γ) G ν`), and a Borel structure
  on `ℋ^{n+1}`. No new black box.
* **Existence** of a fundamental domain of `φ(Γ)` on `ℋ^{n+1}` for the hyperbolic volume is not
  proved (a Dirichlet domain; it needs that fixed-point sets of nontrivial elements are null). The
  first main theorem quantifies over fundamental domains; `covolume` is Mathlib's, which is `0`
  when none exists.
* Positivity of the constant `c` (equivalently `vol ≠ 0`) is not proved; it is not needed for
  finiteness.

## Divergences

* As in `FinalOnH`: `q = diag d`, `d_j > 0` (as `Fact`), `ℋ^{n+1} = UpperHalfSpace ℝⁿ`, and `Γ`
  acts through `φ(Γ) = Γ.map φ ≤ O_Q(ℝ)°` (`φ` any Möbius representation, `IsMobiusRep`).
* "`Γ \ ℋ^{n+1}` has finite volume" is formalized as finite hyperbolic volume of fundamental
  domains of `φ(Γ)` (and finite Mathlib `covolume`), for the measure-theoretic notion
  `MeasureTheory.IsFundamentalDomain` (a.e. covering, a.e. disjoint translates).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 85) on 2026-11-17, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.FinalVolume

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders CliffAuto.Arithmeticity
open CliffAuto.Arithmeticity.FinalOnH CliffAuto.Arithmeticity.MobiusSigma
open CliffAuto.Mobius.Inverses CliffAuto.Mobius.IsometriesRiemannian CliffAuto.Domains.BubbleDomain
open CliffAuto.Representability.SymSpace CliffAuto.Representability.SymSpaceManifold
open CliffAuto.Domains.L4684 CliffAuto.Mobius.MagicCor
open TauCeti TauCeti.UpperHalfSpace
open MeasureTheory Topology Pointwise
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 200000

variable {m : ℕ}

/-! ### The affine group structure on `ℋ^{n+1}` -/

/-- Left multiplication by `z = (x, t)`: the similarity `y ↦ t y + x`. -/
noncomputable def affL (z : UH m) : Isom 𝓘(ℝ, Amb m) (UH m) :=
  similarity (height z) (height_pos z) (LinearIsometryEquiv.refl ℝ (ET m)) (z : Amb m).fst

theorem coe_affL (z y : UH m) : (affL z y : Amb m) =
    WithLp.toLp 2 (height z • (y : Amb m).fst + (z : Amb m).fst, height z * height y) := by
  simp [affL]

theorem fst_affL (z y : UH m) :
    (affL z y : Amb m).fst = height z • (y : Amb m).fst + (z : Amb m).fst := by
  rw [coe_affL]; rfl

theorem height_affL (z y : UH m) : height (affL z y) = height z * height y := by
  simp [affL]

/-- The unit `(0, 1)`. -/
noncomputable def affOne : UH m := mk (WithLp.toLp 2 (0, 1)) (by simp)

/-- The inverse `(x, t)⁻¹ = (-t⁻¹ x, t⁻¹)`. -/
noncomputable def affInv (z : UH m) : UH m :=
  mk (WithLp.toLp 2 (-((height z)⁻¹ • (z : Amb m).fst), (height z)⁻¹))
    (by simpa using height_pos z)

theorem fst_affOne : ((affOne : UH m) : Amb m).fst = 0 := rfl
theorem height_affOne : height (affOne : UH m) = 1 := rfl
theorem fst_affInv (z : UH m) : (affInv z : Amb m).fst = -((height z)⁻¹ • (z : Amb m).fst) := rfl
theorem height_affInv (z : UH m) : height (affInv z) = (height z)⁻¹ := rfl

/-- **The affine group `ℝⁿ ⋊ ℝ_{>0}` structure on `ℋ^{n+1}`**: `(x, t) (y, s) = (x + t y, t s)`.
It acts simply transitively on itself by the similarities `affL z`. -/
@[instance_reducible]
noncomputable def affGroup : Group (UH m) where
  mul z y := affL z y
  one := affOne
  inv := affInv
  mul_assoc a b c := by
    refine ext_fst_height ?_ ?_
    · change (affL (affL a b) c : Amb m).fst = (affL a (affL b c) : Amb m).fst
      simp only [fst_affL, height_affL, smul_add, smul_smul, add_assoc]
    · change height (affL (affL a b) c) = height (affL a (affL b c))
      simp only [height_affL, mul_assoc]
  one_mul a := by
    refine ext_fst_height ?_ ?_
    · change (affL affOne a : Amb m).fst = _
      simp [fst_affL, fst_affOne, height_affOne]
    · change height (affL affOne a) = _
      simp [height_affL, height_affOne]
  mul_one a := by
    refine ext_fst_height ?_ ?_
    · change (affL a affOne : Amb m).fst = _
      simp [fst_affL, fst_affOne]
    · change height (affL a affOne) = _
      simp [height_affL, height_affOne]
  inv_mul_cancel a := by
    have h := (height_pos a).ne'
    refine ext_fst_height ?_ ?_
    · change (affL (affInv a) a : Amb m).fst = ((affOne : UH m) : Amb m).fst
      simp [fst_affL, fst_affInv, height_affInv, fst_affOne]
    · change height (affL (affInv a) a) = height affOne
      simp [height_affL, height_affInv, height_affOne, h]

/-! ### The section `z ↦ (√t, x/√t; 0, 1/√t)` acts by the affine left multiplication -/

attribute [local instance] normedRingC normedAlgebraC completeSpaceC in
/-- **`upperU z = (√t, x/√t; 0, 1/√t)` acts on `ℋ^{n+1}` as `y ↦ t y + x`** (`z = (x, t)`). -/
theorem sl2Hom_upperU (z y : UH m) : sl2Hom (upperU z) y = affL z y := by
  set x := (hypE m).symm z with hx
  set w := toAmb.symm (y : Amb m) with hw
  set s := Real.sqrt (ht x.1) with hs_def
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 x.2).ne'
  have hss : s * s = ht x.1 := Real.mul_self_sqrt x.2.le
  let x0 : E (m + 1) := (x.1.1, Fin.snoc (Fin.init x.1.2) 0)
  have hvec0 : vec (m + 1) x0 = step m (zpart x.1) := by
    rw [vec_split]
    simp [x0, zpart, Fin.init_snoc]
  have hunit : IsUnit (algebraMap ℝ (C (m + 1)) s⁻¹) :=
    (IsUnit.mk0 _ (inv_ne_zero hs0)).map (algebraMap ℝ (C (m + 1)))
  have hy : vec (m + 1) (ht x.1 • w + x0) =
      gmap (ofSL2 (upperU z)).G (toAmb.symm (y : Amb m)) := by
    change _ = gmap ((!![algebraMap ℝ (C m) s, s⁻¹ • zpart x.1; 0,
      algebraMap ℝ (C m) s⁻¹] : Matrix (Fin 2) (Fin 2) (C m)).map (incl m 1)) w
    simp only [gmap, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, AlgHom.commutes, map_smul,
      map_zero, zero_mul, zero_add]
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit, map_add, map_smul, hvec0, incl_one,
      ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_add, smul_smul, ← hss]
    congr 1
    rw [show s⁻¹ * (s * s) = s by field_simp]
  apply UpperHalfSpace.ext
  rw [sl2Hom_apply, coe_mobMap_eq (ofSL2 (upperU z)) y hy, coe_affL, map_add, map_smul, hw,
    LinearEquiv.apply_symm_apply]
  have ht' : ht x.1 = height z := by
    rw [hx, coe_hypE_symm, ht, toAmb_symm_last, snd_coe]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · have hz : (z : Amb m) = toAmb x.1 := by
      rw [← coe_hypE, hx, Homeomorph.apply_symm_apply]
    rw [ht', hz]
    change height z • (y : Amb m).fst + (toAmb x0).fst = height z • (y : Amb m).fst + _
    congr 1
    rw [toAmb_fst, toAmb_fst]
    congr 2
    funext j
    simp [x0, Fin.init]
  · rw [ht']
    change height z * height y + x0.2 (Fin.last m) = _
    simp [x0]

section Action

variable (d : Fin m → ℤ) [hdF : Fact (∀ i, 0 < d i)]

/-- `sect z ∈ O_Q(ℝ)°` acts on `ℋ^{n+1}` as the affine left multiplication by `z`. -/
theorem sect_smul_eq_affL (z y : UH m) : sect d hdF.out z • y = affL z y := by
  apply hv_injective d hdF.out
  rw [hv_smul, oMat_sect, sMat_Rso_hv, sl2Hom_upperU]

end Action

instance instSecondCountableUH : SecondCountableTopology (UH m) :=
  inferInstanceAs (SecondCountableTopology (upperHalfSpaceOpens (ET m)))

/-! ### `ℋ^{n+1}` as a locally compact second countable topological group -/

section AffTop

attribute [local instance] affGroup

theorem aff_mul_def (z y : UH m) : z * y = affL z y := rfl

theorem continuous_coeUH : Continuous fun z : UH m => (z : Amb m) := contMDiff_coe.continuous

theorem continuous_heightUH : Continuous fun z : UH m => height z :=
  (WithLp.continuous_snd 2 _ _).comp continuous_coeUH

theorem continuous_fstUH : Continuous fun z : UH m => (z : Amb m).fst :=
  (WithLp.continuous_fst 2 _ _).comp continuous_coeUH

theorem continuous_mkUH {X : Type*} [TopologicalSpace X] {f : X → Amb m} (hf : Continuous f)
    (h : ∀ x, 0 < (f x).snd) : Continuous fun x => mk (f x) (h x) := by
  change Continuous fun x => (⟨f x, h x⟩ : upperHalfSpaceOpens (ET m))
  exact hf.subtype_mk _

theorem isTopologicalGroup_aff : IsTopologicalGroup (UH m) where
  continuous_mul := by
    refine (continuous_mkUH (f := fun p : UH m × UH m => WithLp.toLp 2
      (height p.1 • (p.2 : Amb m).fst + (p.1 : Amb m).fst, height p.1 * height p.2))
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((((continuous_heightUH.comp continuous_fst).smul (continuous_fstUH.comp continuous_snd)).add
          (continuous_fstUH.comp continuous_fst)).prodMk
          ((continuous_heightUH.comp continuous_fst).mul (continuous_heightUH.comp continuous_snd))))
      (fun p => mul_pos (height_pos p.1) (height_pos p.2))).congr fun p => ?_
    apply UpperHalfSpace.ext
    rw [aff_mul_def, coe_affL]; rfl
  continuous_inv := by
    refine (continuous_mkUH (f := fun z : UH m => WithLp.toLp 2
      (-((height z)⁻¹ • (z : Amb m).fst), (height z)⁻¹))
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((((continuous_heightUH.inv₀ fun z => (height_pos z).ne').smul continuous_fstUH).neg).prodMk
          (continuous_heightUH.inv₀ fun z => (height_pos z).ne')))
      (fun z => inv_pos.2 (height_pos z))).congr fun z => rfl

attribute [local instance] isTopologicalGroup_aff

/-! ### The hyperbolic volume is left invariant -/

variable [MeasurableSpace (UH m)] [BorelSpace (UH m)]

variable (m) in
/-- **The hyperbolic volume** of `ℋ^{n+1}`: the Riemannian volume measure (Tau Ceti's
`riemannianVolume`) of `UpperHalfSpace ℝⁿ` with its hyperbolic metric `(‖dx‖² + dt²)/t²`. -/
noncomputable abbrev hypVol : Measure (UH m) := riemannianVolume 𝓘(ℝ, Amb m) (UH m)

/-- The hyperbolic volume is invariant under the similarities `affL z`, i.e. it is a left
invariant measure for the affine group structure. -/
theorem isMulLeftInvariant_hypVol : (hypVol m).IsMulLeftInvariant :=
  ⟨fun z => (RiemannianIsometry.measurePreserving_riemannianVolume (affL z)).map_eq⟩


end AffTop

/-! ### The push-forward of a Haar measure of `O_Q(ℝ)°`, and uniqueness -/

section Orbit

attribute [local instance] affGroup isTopologicalGroup_aff

variable (d : Fin m → ℤ) [hdF : Fact (∀ i, 0 < d i)]

/-- The orbit map `O_Q(ℝ)° → ℋ^{n+1}`, `g ↦ g · i_n` (`homeoH` composed with `G → G/K`). -/
noncomputable def orb (g : GQ d) : UH m := g • base m

theorem continuous_orb : Continuous (orb d (m := m)) := continuous_orbit d

theorem orb_mul (g h : GQ d) : orb d (g * h) = g • orb d h := mul_smul g h (base m)

theorem orb_sect_mul (z : UH m) (g : GQ d) : orb d (sect d hdF.out z * g) = z * orb d g := by
  rw [orb_mul, sect_smul_eq_affL]; rfl

theorem orb_surjective : Function.Surjective (orb d (m := m)) :=
  fun z => ⟨sect d hdF.out z, sect_smul d z⟩

/-- The fibre of the orbit map over a set `C` is contained in `sect(C) · K`. -/
theorem orb_preimage_subset (C : Set (UH m)) :
    orb d ⁻¹' C ⊆ (fun p : UH m × GQ d => sect d hdF.out p.1 * p.2) '' (C ×ˢ (Kst d : Set (GQ d))) := by
  intro g hg
  refine ⟨(orb d g, (sect d hdF.out (orb d g))⁻¹ * g), ⟨hg, ?_⟩, by simp⟩
  change ((sect d hdF.out (orb d g))⁻¹ * g) • base m = base m
  rw [mul_smul, inv_smul_eq_iff]
  exact (sect_smul d (orb d g)).symm

variable [MeasurableSpace (GQ d)] [BorelSpace (GQ d)] [MeasurableSpace (UH m)] [BorelSpace (UH m)]
  (ν : Measure (GQ d)) [ν.IsHaarMeasure]

/-- The push-forward `λ = orb_* ν` of a Haar measure `ν` of `O_Q(ℝ)°` to `ℋ^{n+1} = G/K`. -/
noncomputable abbrev orbMeasure : Measure (UH m) := ν.map (orb d)

/-- `orb_* ν` is invariant under `O_Q(ℝ)°`. -/
theorem map_smul_orbMeasure (g : GQ d) :
    (orbMeasure d ν).map (fun z => g • z) = orbMeasure d ν := by
  rw [Measure.map_map ((continuous_const_smul g).measurable) (continuous_orb d).measurable]
  have : (fun z => g • z) ∘ orb d = orb d ∘ (fun h => g * h) := funext fun h => (orb_mul d g h).symm
  rw [this, ← Measure.map_map (continuous_orb d).measurable (measurable_const_mul g),
    map_mul_left_eq_self]

/-- **`orb_* ν` is a Haar measure for the affine group structure on `ℋ^{n+1}`.** -/
theorem isHaarMeasure_orbMeasure : (orbMeasure d ν).IsHaarMeasure where
  map_mul_left_eq_self z := by
    rw [Measure.map_map (measurable_const_mul z) (continuous_orb d).measurable]
    have : (fun y => z * y) ∘ orb d = orb d ∘ (fun g => sect d hdF.out z * g) :=
      funext fun g => (orb_sect_mul d z g).symm
    rw [this, ← Measure.map_map (continuous_orb d).measurable (measurable_const_mul _),
      map_mul_left_eq_self]
  lt_top_of_isCompact C hC := by
    rw [Measure.map_apply (continuous_orb d).measurable hC.isClosed.measurableSet]
    refine (measure_mono (orb_preimage_subset d C)).trans_lt ?_
    exact ((hC.prod (isCompact_Kst d)).image (((continuous_sect d hdF.out).comp
      continuous_fst).mul continuous_snd)).measure_lt_top
  open_pos U hU hne := by
    rw [Measure.map_apply (continuous_orb d).measurable hU.measurableSet]
    obtain ⟨z, hz⟩ := hne
    exact (hU.preimage (continuous_orb d)).measure_ne_zero ν ⟨sect d hdF.out z, by
      change orb d (sect d hdF.out z) ∈ U
      rw [orb, sect_smul]; exact hz⟩

attribute [local instance] isHaarMeasure_orbMeasure isMulLeftInvariant_hypVol

/-- **Uniqueness**: the hyperbolic volume is a constant multiple of `orb_* ν`. -/
theorem hypVol_eq_smul :
    hypVol m = Measure.haarScalarFactor (hypVol m) (orbMeasure d ν) • orbMeasure d ν := by
  exact Measure.isMulLeftInvariant_eq_smul _ _

include ν in
/-- **The hyperbolic volume is `O_Q(ℝ)°`-invariant** (so in particular every element of the compact
stabilizer `K` preserves it), being a multiple of the invariant measure `orb_* ν`. -/
theorem smulInvariantMeasure_hypVol : SMulInvariantMeasure (GQ d) (UH m) (hypVol m) := by
  refine ⟨fun g A hA => ?_⟩
  rw [hypVol_eq_smul d ν, Measure.smul_apply, Measure.smul_apply,
    ← Measure.map_apply (continuous_const_smul g).measurable hA, map_smul_orbMeasure]

/-- The orbit map is quasi-measure-preserving from `ν` to the hyperbolic volume, provided the
hyperbolic volume is not the zero multiple of `orb_* ν`. -/
theorem quasiMeasurePreserving_orb (hc : Measure.haarScalarFactor (hypVol m) (orbMeasure d ν) ≠ 0) :
    QuasiMeasurePreserving (orb d) ν (hypVol m) := by
  refine ⟨(continuous_orb d).measurable, fun s hs => ?_⟩
  rw [hypVol_eq_smul d ν, Measure.smul_apply, smul_eq_zero] at hs
  exact hs.resolve_left hc

/-- **Transfer of fundamental domains** `ℋ^{n+1} → O_Q(ℝ)°`: the preimage under the orbit map of a
fundamental domain (for the hyperbolic volume) of a subgroup `H ≤ O_Q(ℝ)°` is a fundamental domain
for `ν`. -/
theorem isFundamentalDomain_preimage_orb (hc : Measure.haarScalarFactor (hypVol m) (orbMeasure d ν) ≠ 0)
    (H : Subgroup (GQ d)) {A : Set (UH m)} (hA : IsFundamentalDomain H A (hypVol m)) :
    IsFundamentalDomain H (orb d ⁻¹' A) ν := by
  have hq := quasiMeasurePreserving_orb d ν hc
  have horb : ∀ (γ : H) (g : GQ d), orb d (γ • g) = γ • orb d g := fun γ g => orb_mul d γ g
  have hpre : ∀ γ : H, γ • (orb d ⁻¹' A) = orb d ⁻¹' (γ • A) := by
    intro γ
    ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
      Set.mem_smul_set_iff_inv_smul_mem, horb]
  refine ⟨hA.nullMeasurableSet.preimage hq, ?_, fun a b hab => ?_⟩
  · filter_upwards [hq.ae hA.ae_covers] with g hg
    obtain ⟨γ, hγ⟩ := hg
    exact ⟨γ, by rw [Set.mem_preimage, horb]; exact hγ⟩
  · change ν ((a • (orb d ⁻¹' A)) ∩ (b • (orb d ⁻¹' A))) = 0
    rw [hpre, hpre, ← Set.preimage_inter]
    exact hq.preimage_null (hA.aedisjoint hab)

end Orbit

/-! ### `thm:arithmeticity-main`: finite hyperbolic volume of `Γ \ ℋ^{n+1}` -/

section Main

open CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox

attribute [local instance] affGroup isTopologicalGroup_aff isHaarMeasure_orbMeasure
  isMulLeftInvariant_hypVol

variable (d : Fin m → ℤ) [hdF : Fact (∀ i, 0 < d i)]

/-- **`thm:arithmeticity-main`, finite volume, for the hyperbolic volume** (auto tex line 795):
"`Γ \ ℋ^{n+1}` has finite volume". Every fundamental domain `A ⊆ ℋ^{n+1}` of `φ(Γ)` for the
hyperbolic (Riemannian) volume of `ℋ^{n+1}` has finite hyperbolic volume. -/
theorem arithmeticity_main_hypVolume_fundamentalDomain_lt_top
    (hMorrisBB : MorrisCommensurableImage) (hBHC : BorelHarishChandra)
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
    [MeasurableSpace (UH m)] [BorelSpace (UH m)]
    {A : Set (UH m)} (hA : IsFundamentalDomain (Γ.map φ) A (hypVol m)) :
    hypVol m A < ⊤ := by
  have hμ := (arithmeticity_main_finiteVolume_onH d hMorrisBB hBHC O hO hOs Γ hΓ φ hφ ν μ).1
  by_cases hc : Measure.haarScalarFactor (hypVol m) (orbMeasure d ν) = 0
  · rw [hypVol_eq_smul d ν, hc, zero_smul]
    exact ENNReal.zero_lt_top
  · have hF := isFundamentalDomain_preimage_orb d ν hc _ hA
    have hq := quasiMeasurePreserving_orb d ν hc
    have h1 : ν (orb d ⁻¹' A) = μ Set.univ := by
      rw [QuotientMeasureEqMeasurePreimage.projection_respects_measure' (ν := ν) (μ := μ) _ hF,
        Measure.map_apply (f := Quotient.mk (MulAction.orbitRel (Γ.map φ) (GQ d)))
          measurable_quotient_mk'' MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    rw [hypVol_eq_smul d ν, Measure.smul_apply,
      Measure.map_apply₀ (continuous_orb d).aemeasurable
        (hA.nullMeasurableSet.mono_ac hq.absolutelyContinuous), h1, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ _)

/-- **`thm:arithmeticity-main`, finite volume of `Γ \ ℋ^{n+1}` for the hyperbolic volume**
(auto tex line 795). The hyperbolic volume of `ℋ^{n+1}` is invariant under `φ(Γ)` (indeed under all of
`O_Q(ℝ)°`), every fundamental domain of `φ(Γ)` has finite hyperbolic volume (all of them have the
same volume, by invariance), and the covolume of `φ(Γ)` on `ℋ^{n+1}` is finite. -/
theorem arithmeticity_main_finiteHypVolume_onH
    (hMorrisBB : MorrisCommensurableImage) (hBHC : BorelHarishChandra)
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
    SMulInvariantMeasure (Γ.map φ) (UH m) (hypVol m) ∧
      (∀ A : Set (UH m), IsFundamentalDomain (Γ.map φ) A (hypVol m) → hypVol m A < ⊤) ∧
      covolume (Γ.map φ) (UH m) (hypVol m) < ⊤ := by
  have hA : ∀ A : Set (UH m), IsFundamentalDomain (Γ.map φ) A (hypVol m) → hypVol m A < ⊤ :=
    fun A hA => arithmeticity_main_hypVolume_fundamentalDomain_lt_top d hMorrisBB hBHC O hO hOs
      Γ hΓ φ hφ ν μ hA
  refine ⟨⟨fun γ B hB => (smulInvariantMeasure_hypVol d ν).measure_preimage_smul (γ : GQ d) hB⟩,
    hA, ?_⟩
  unfold covolume
  split_ifs with h
  · exact hA _ h.ExistsIsFundamentalDomain.choose_spec
  · exact ENNReal.zero_lt_top

end Main

end CliffAuto.Arithmeticity.FinalVolume

