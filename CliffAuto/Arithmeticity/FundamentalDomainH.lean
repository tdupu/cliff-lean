import CliffAuto.Arithmeticity.FinalVolume

/-!
# A fundamental domain of `φ(Γ)` in `ℋ^{n+1}` (NIGHT-QUEUE item 88)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`thm:arithmeticity-main` (line 795):

> […] As a consequence the group `Γ = PSL_2(𝒪) ⊂ PSL_2(ℂ_n)` with its subspace topology is
> discrete, its orbits on `ℋ^{n+1}` are discrete in the subspace topology, and `Γ \ ℋ^{n+1}` has
> finite volume.

`Arithmeticity/FinalVolume.lean` proves that every fundamental domain of `φ(Γ)` in `ℋ^{n+1}` has
finite hyperbolic volume, but does not prove that one exists. This file proves existence, so the
finite-volume statement is non-vacuous, and proves that the Haar scalar `c` of `FinalVolume` is
positive. No black box is added.

## Method

1. `exists_isFundamentalDomain` (general): a countable group acting properly discontinuously by
   homeomorphisms on a locally compact, second countable Hausdorff space has a measurable
   fundamental domain for any measure for which the fixed-point set of every nontrivial element is
   null. Each point with trivial stabilizer has a *small* open neighbourhood `B` (`g B ∩ B = ∅`
   for `g ≠ 1`, `exists_small_nhds`); countably many cover the free points (`exists_small_cover`);
   and `A = ⋃ₙ (Bₙ \ ⋃_{k<n} G·B_k)` (`fd`) is a fundamental domain (exactly disjoint translates,
   covering every free point).
2. `hypVol_fixedSet_null`: for `g ≠ 1` in `O_Q(ℝ)°`, the fixed set `{z | g · z = z}` lies in
   `{z | ℓ(hyp z) = 0}` for a nonzero row `ℓ` of `oMat g - 1` (`fixedSet_subset`). In upper
   half-space coordinates `z = (X, t)`, `t · ℓ(hyp z) = b (‖X‖² + t²) + ⟪β, X⟫ + c`
   (`dot_hv_mul_height`), not identically zero because the hyperboloid model spans
   (`eq_zero_of_dot_hv`, from `FinalOnH.span_hv`).
3. `hypVol_quadF_null`: such a zero set (a hemisphere orthogonal to the boundary, or a vertical
   hyperplane) is null: uncountably many of its images under the affine similarities `affL w`
   (dilations about its centre, resp. horizontal translations) are pairwise disjoint, they all have
   the same volume (`affL w` is a Riemannian isometry), and the hyperbolic volume is `σ`-finite
   (`Measure.countable_meas_pos_of_disjoint_iUnion₀`, `hypVol_null_of_family`). No comparison with
   Lebesgue measure is needed.
4. `hypVol_ne_zero` (from Tau Ceti `chartRiemannianVolume_pos`), hence `haarScalarFactor_pos`.

## Main declarations

* `exists_isFundamentalDomain` (general), `hypVol_fixedSet_null`, `hypVol_quadF_null`.
* **`exists_isFundamentalDomain_hypVol`**: every countable `H ≤ O_Q(ℝ)°` acting properly
  discontinuously on `ℋ^{n+1}` has a measurable fundamental domain for the hyperbolic volume.
* **`haarScalarFactor_pos`**: `0 < c` in `hypVol = c • orb_* ν`; `hypVol_ne_zero`.
* **`arithmeticity_main_existsFundamentalDomain_finiteHypVolume`**: `∃ A` measurable,
  `IsFundamentalDomain (φ Γ) A vol`, `0 < vol A < ∞`, and `covolume (φ Γ) ℋ^{n+1} vol = vol A`;
  `arithmeticity_main_covolume_pos_lt_top`.

## Remaining hypotheses

* The black boxes `MorrisCommensurableImage` and `BorelHarishChandra` (through `FinalOnH` and
  `FinalVolume`); no new black box.
* Measure data: a Borel structure on `O_Q(ℝ)°` with a Haar measure `ν`, a Borel structure on
  `ℋ^{n+1}`, and `[Countable (φ Γ)]`. The hypotheses `SMulInvariantMeasure`,
  `MeasurableConstSMul`, `μ` with `QuotientMeasureEqMeasurePreimage ν μ`, and
  `HasFundamentalDomain (φ Γ) G ν` of `FinalVolume` are discharged here.

## Divergences

* As in `FinalOnH` and `FinalVolume`: `q = diag d`, `d_j > 0` (as `Fact`),
  `ℋ^{n+1} = UpperHalfSpace ℝⁿ`, `Γ` acts through `φ(Γ) = Γ.map φ ≤ O_Q(ℝ)°` (`IsMobiusRep`), and
  "`Γ \ ℋ^{n+1}` has finite volume" is formalized as a measurable fundamental domain (Mathlib's
  `IsFundamentalDomain`, a.e. covering and a.e. disjoint translates) of finite positive hyperbolic
  volume. The fundamental domain constructed is not the Dirichlet domain of the manuscript's
  proof sketch, which is not needed for the measure-theoretic statement.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 88) on 2026-11-17, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.FundamentalDomainH

open MeasureTheory Topology Pointwise Set

set_option synthInstance.maxHeartbeats 200000

section Generic

variable {G X : Type*} [Group G] [MulAction G X]

variable (G) in
/-- A set `B` is *`G`-small* if no nontrivial `g ∈ G` maps a point of `B` into `B`. -/
def IsSmall (B : Set X) : Prop :=
  ∀ g : G, g ≠ 1 → ∀ y ∈ B, g • y ∉ B

/-- At a point with trivial stabilizer, a properly discontinuous action has a small open
neighbourhood. -/
theorem exists_small_nhds [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] {x : X} (hx : ∀ g : G, g ≠ 1 → g • x ≠ x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ IsSmall G U := by
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have hS : {γ : G | ((γ • ·) '' K ∩ K).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  have hV : ∀ γ : G, ∃ V ∈ 𝓝 x, γ ≠ 1 → ∀ y ∈ V, γ • y ∉ V := by
    intro γ
    by_cases hγ : γ = 1
    · exact ⟨univ, Filter.univ_mem, fun h => absurd hγ h⟩
    · obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation (hx γ hγ)
      refine ⟨U₂ ∩ (γ • ·) ⁻¹' U₁, Filter.inter_mem (hU₂.mem_nhds h2)
        ((hU₁.preimage (continuous_const_smul γ)).mem_nhds h1), fun _ y hy hy' => ?_⟩
      exact Set.disjoint_left.1 hdisj hy.2 hy'.1
  choose V hVx hVs using hV
  let W := K ∩ ⋂ γ ∈ {γ : G | ((γ • ·) '' K ∩ K).Nonempty}, V γ
  have hW : W ∈ 𝓝 x := Filter.inter_mem hKx ((Filter.biInter_mem hS).2 fun γ _ => hVx γ)
  refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW, fun γ hγ y hy hy' => ?_⟩
  have hy := interior_subset hy
  have hy' := interior_subset hy'
  have hγS : γ ∈ {γ : G | ((γ • ·) '' K ∩ K).Nonempty} :=
    ⟨γ • y, ⟨y, hy.1, rfl⟩, hy'.1⟩
  exact hVs γ hγ y (mem_iInter₂.1 hy.2 γ hγS) (mem_iInter₂.1 hy'.2 γ hγS)

/-- The points with trivial stabilizer are covered by countably many small open sets. -/
theorem exists_small_cover [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] :
    ∃ B : ℕ → Set X, (∀ n, IsOpen (B n) ∧ IsSmall G (B n)) ∧
      {x | ∀ g : G, g ≠ 1 → g • x ≠ x} ⊆ ⋃ n, B n := by
  let S : Set (Set X) := {U | IsOpen U ∧ IsSmall G U}
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S fun U hU => hU.1
  have h0 : (∅ : Set X) ∈ S := ⟨isOpen_empty, fun _ _ _ hy => hy.elim⟩
  obtain ⟨B, hB⟩ := (hTc.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨B, fun n => ?_, fun x hx => ?_⟩
  · have : B n ∈ insert ∅ T := hB ▸ mem_range_self n
    rcases this with h | h
    · rw [h]; exact h0
    · exact hTS h
  · obtain ⟨U, hU, hxU, hUs⟩ := exists_small_nhds hx
    have hxT : x ∈ ⋃₀ T := by rw [hTU]; exact ⟨U, ⟨hU, hUs⟩, hxU⟩
    obtain ⟨V, hV, hxV⟩ := hxT
    have : V ∈ range B := hB ▸ mem_insert_of_mem _ hV
    obtain ⟨n, rfl⟩ := this
    exact mem_iUnion.2 ⟨n, hxV⟩

variable (G) in
/-- The saturation `G · B = {x | ∃ g, g • x ∈ B}`. -/
def sat (B : Set X) : Set X := {x | ∃ g : G, g • x ∈ B}

theorem smul_mem_sat {B : Set X} (g : G) {x : X} : g • x ∈ sat G B ↔ x ∈ sat G B :=
  ⟨fun ⟨h, hh⟩ => ⟨h * g, by rwa [mul_smul]⟩,
    fun ⟨h, hh⟩ => ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

variable (G) in
/-- The fundamental domain built from a sequence of small sets:
`⋃ n, B n \ ⋃_{k < n} G · B k`. -/
def fd (B : ℕ → Set X) : Set X := ⋃ n, (B n \ ⋃ k, ⋃ (_ : k < n), sat G (B k))

theorem exists_smul_mem_fd {B : ℕ → Set X} {x : X} (h : ∃ n, x ∈ sat G (B n)) :
    ∃ g : G, g • x ∈ fd G B := by
  classical
  obtain ⟨g, hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.2 ⟨Nat.find h, hg, ?_⟩⟩
  simp only [mem_iUnion, not_exists]
  intro k hk hks
  exact Nat.find_min h hk ((smul_mem_sat g).1 hks)

theorem fd_disjoint {B : ℕ → Set X} (hB : ∀ n, IsSmall G (B n)) (g : G) (hg : g ≠ 1) {x : X}
    (hx : x ∈ fd G B) (hgx : g • x ∈ fd G B) : False := by
  obtain ⟨n, hxn, hxn'⟩ := mem_iUnion.1 hx
  obtain ⟨n', hy, hy'⟩ := mem_iUnion.1 hgx
  simp only [mem_iUnion, not_exists] at hxn' hy'
  rcases lt_trichotomy n n' with h | rfl | h
  · exact hy' n h ⟨g⁻¹, by rwa [inv_smul_smul]⟩
  · exact hB n g hg x hxn hy
  · exact hxn' n' h ⟨g, hy⟩

/-- **Existence of a fundamental domain** for a countable group acting properly discontinuously
on a locally compact, second countable Hausdorff space, when the fixed-point set of every
nontrivial element is null. -/
theorem exists_isFundamentalDomain [Countable G] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (μ : Measure X)
    (hfix : ∀ g : G, g ≠ 1 → μ {x | g • x = x} = 0) :
    ∃ A, MeasurableSet A ∧ IsFundamentalDomain G A μ := by
  obtain ⟨B, hB, hcov⟩ := exists_small_cover (G := G) (X := X)
  have hsat : ∀ n, MeasurableSet (sat G (B n)) := by
    intro n
    have : sat G (B n) = ⋃ g : G, (g • ·) ⁻¹' B n := by ext x; simp [sat]
    rw [this]
    exact MeasurableSet.iUnion fun g =>
      (hB n).1.measurableSet.preimage (continuous_const_smul g).measurable
  have hA : MeasurableSet (fd G B) := MeasurableSet.iUnion fun n =>
    (hB n).1.measurableSet.diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hsat k)
  refine ⟨fd G B, hA, hA.nullMeasurableSet, ?_, ?_⟩
  · have hfree : ∀ᵐ x ∂μ, ∀ g : G, g ≠ 1 → g • x ≠ x := by
      rw [ae_all_iff]
      intro g
      by_cases hg : g = 1
      · exact Filter.Eventually.of_forall fun _ h => absurd hg h
      · rw [ae_iff]
        simpa [hg] using hfix g hg
    filter_upwards [hfree] with x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hx)
    exact exists_smul_mem_fd ⟨n, 1, by rwa [one_smul]⟩
  · intro a b hab
    change AEDisjoint μ (a • fd G B) (b • fd G B)
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun y hya hyb => ?_)
    rw [mem_smul_set_iff_inv_smul_mem] at hya hyb
    have e : (a⁻¹ * b) • (b⁻¹ • y) = a⁻¹ • y := by rw [mul_smul, smul_inv_smul]
    exact fd_disjoint (fun n => (hB n).2) (a⁻¹ * b) (fun h => hab (inv_mul_eq_one.1 h)) hyb
      (e ▸ hya)

end Generic

/-! ### Quadrics in `ℋ^{n+1}` are null for the hyperbolic volume -/

section Quadric

open CliffAuto.Arithmeticity.FinalOnH CliffAuto.Arithmeticity.FinalVolume
open CliffAuto.Arithmeticity.MobiusSigma CliffAuto.Mobius.IsometriesRiemannian
open CliffAuto.Domains.BubbleDomain
open TauCeti TauCeti.UpperHalfSpace
open scoped Manifold
open scoped Matrix

variable {m : ℕ}

/-- The function `z = (X, t) ↦ b (‖X‖² + t²) + ⟪β, X⟫ + c` on `ℋ^{n+1}`. -/
noncomputable def quadF (b c : ℝ) (β : ET m) (z : UH m) : ℝ :=
  b * (‖(z : Amb m).fst‖ ^ 2 + height z ^ 2) + inner ℝ β (z : Amb m).fst + c

theorem continuous_quadF (b c : ℝ) (β : ET m) : Continuous (quadF b c β) := by
  unfold quadF
  exact ((continuous_const.mul ((continuous_fstUH.norm.pow 2).add (continuous_heightUH.pow 2))).add
    (continuous_const.inner continuous_fstUH)).add continuous_const

variable [MeasurableSpace (UH m)] [BorelSpace (UH m)]

/-- If uncountably many left translates `affL (w s)⁻¹ Z` are pairwise disjoint, then `Z` is null
for the (left invariant, `σ`-finite) hyperbolic volume. -/
theorem hypVol_null_of_family {Z : Set (UH m)} (hZ : MeasurableSet Z) (w : ℝ → UH m)
    (hw : ∀ s s', s ≠ s' → ∀ z, affL (w s) z ∈ Z → affL (w s') z ∈ Z → False) :
    hypVol m Z = 0 := by
  by_contra h0
  have hpos : 0 < hypVol m Z := pos_iff_ne_zero.2 h0
  have hmp := fun s => RiemannianIsometry.measurePreserving_riemannianVolume (affL (w s))
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := hypVol m)
    (As := fun s => affL (w s) ⁻¹' Z) (fun s => (hZ.preimage (hmp s).measurable).nullMeasurableSet)
    (fun s s' hss' => Disjoint.aedisjoint (Set.disjoint_left.2 fun z h1 h2 => hw s s' hss' z h1 h2))
  have huniv : {s : ℝ | 0 < hypVol m (affL (w s) ⁻¹' Z)} = univ := by
    ext s
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rw [(hmp s).measure_preimage hZ.nullMeasurableSet]
    exact hpos
  rw [huniv] at hc
  exact not_countable_univ hc

omit [MeasurableSpace (UH m)] [BorelSpace (UH m)] in
theorem quad_complete (b c : ℝ) (β Y : ET m) (τ : ℝ) (hb : b ≠ 0) :
    b * (‖Y‖ ^ 2 + τ ^ 2) + inner ℝ β Y + c =
      b * (‖Y + (2 * b)⁻¹ • β‖ ^ 2 + τ ^ 2) + (c - b * ‖(2 * b)⁻¹ • β‖ ^ 2) := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- **The zero set of a nonzero `b (‖X‖² + t²) + ⟪β, X⟫ + c` is null** for the hyperbolic volume:
it is a hemisphere orthogonal to the boundary or a vertical hyperplane, and uncountably many of its
dilates (resp. horizontal translates) are pairwise disjoint. -/
theorem hypVol_quadF_null (b c : ℝ) (β : ET m) (h : b ≠ 0 ∨ β ≠ 0 ∨ c ≠ 0) :
    hypVol m {z | quadF b c β z = 0} = 0 := by
  have hZ : MeasurableSet {z : UH m | quadF b c β z = 0} :=
    (isClosed_eq (continuous_quadF b c β) continuous_const).measurableSet
  by_cases hb : b = 0
  · by_cases hβ : β = 0
    · have hc : c ≠ 0 := by tauto
      have : {z : UH m | quadF b c β z = 0} = ∅ := by
        ext z
        simp [quadF, hb, hβ, hc]
      rw [this, measure_empty]
    · refine hypVol_null_of_family hZ (fun s => mk (WithLp.toLp 2 (s • β, 1)) one_pos) ?_
      intro s s' hss' z h1 h2
      have hf : ∀ u : ℝ, (affL (mk (WithLp.toLp 2 (u • β, 1)) one_pos) z : Amb m).fst =
          (z : Amb m).fst + u • β := by
        intro u
        rw [fst_affL]
        change (1 : ℝ) • (z : Amb m).fst + u • β = _
        rw [one_smul]
      simp only [mem_ofPred_eq, quadF, hb, zero_mul, zero_add, hf, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq] at h1 h2
      have hn : ‖β‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hβ)
      exact hss' (mul_right_cancel₀ hn (by linarith))
  · set β' : ET m := (2 * b)⁻¹ • β
    refine hypVol_null_of_family hZ
      (fun s => mk (WithLp.toLp 2 ((Real.exp s - 1) • β', Real.exp s)) (Real.exp_pos s)) ?_
    intro s s' hss' z h1 h2
    simp only [mem_ofPred_eq, quadF] at h1 h2
    rw [quad_complete b c β _ _ hb] at h1 h2
    have hf : ∀ u : ℝ, (affL (mk (WithLp.toLp 2 ((Real.exp u - 1) • β', Real.exp u))
        (Real.exp_pos u)) z : Amb m).fst + β' = Real.exp u • ((z : Amb m).fst + β') := by
      intro u
      rw [fst_affL]
      change Real.exp u • (z : Amb m).fst + (Real.exp u - 1) • β' + β' = _
      rw [sub_smul, one_smul, smul_add]
      abel
    have hh : ∀ u : ℝ, height (affL (mk (WithLp.toLp 2 ((Real.exp u - 1) • β', Real.exp u))
        (Real.exp_pos u)) z) = Real.exp u * height z := fun u => by rw [height_affL]; rfl
    rw [hf, hh] at h1 h2
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, mul_pow, mul_pow,
      ← mul_add] at h1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s').le, mul_pow, mul_pow,
      ← mul_add] at h2
    have hN : 0 < ‖(z : Amb m).fst + β'‖ ^ 2 + height z ^ 2 := by
      have := height_pos z; positivity
    have h3 : Real.exp s ^ 2 = Real.exp s' ^ 2 := by
      have := mul_left_cancel₀ hb (by linarith : b * (Real.exp s ^ 2 * (‖(z : Amb m).fst + β'‖ ^ 2 +
        height z ^ 2)) = b * (Real.exp s' ^ 2 * (‖(z : Amb m).fst + β'‖ ^ 2 + height z ^ 2)))
      exact mul_right_cancel₀ hN.ne' this
    exact hss' (Real.exp_injective
      ((pow_left_inj₀ (Real.exp_pos s).le (Real.exp_pos s').le two_ne_zero).1 h3))

end Quadric

/-! ### Fixed-point sets of nontrivial elements of `O_Q(ℝ)°` are null -/

section FixedSet

open CliffAuto.Arithmeticity.FinalOnH CliffAuto.Arithmeticity.FinalVolume
open CliffAuto.Arithmeticity.MobiusSigma CliffAuto.Mobius.IsometriesRiemannian
open CliffAuto.Domains.BubbleDomain
open TauCeti TauCeti.UpperHalfSpace
open scoped Manifold
open scoped Matrix

variable {m : ℕ} (d : Fin m → ℤ)

/-- The horizontal coefficient vector of the functional `v ↦ r ⬝ᵥ v` in upper half-space
coordinates. -/
noncomputable def betaR (r : Fin (3 + m) → ℝ) : ET m :=
  WithLp.toLp 2 (Fin.cons (-r (Fin.castAdd m 0))
    (fun i : Fin m => r (Fin.natAdd 3 i) / Real.sqrt (d i)) : Fin (m + 1) → ℝ)

/-- In upper half-space coordinates `z = (X, t)`, `t · (r ⬝ᵥ hyp z)` is
`r₁ (‖X‖² + t²) + ⟪β_r, X⟫ + r₂`. -/
theorem dot_hv_mul_height (hd : ∀ i, 0 < d i) (r : Fin (3 + m) → ℝ) (z : UH m) :
    (r ⬝ᵥ hv d z) * height z =
      quadF (r (Fin.castAdd m 1)) (r (Fin.castAdd m 2)) (betaR d r) z := by
  have hne := (height_pos z).ne'
  set X := (z : Amb m).fst with hXdef
  have h1 : (toAmb.symm (z : Amb m)).1 = X 0 := rfl
  have h2 : ∀ i : Fin m, (toAmb.symm (z : Amb m)).2 (Fin.castSucc i) = X i.succ := by
    intro i
    change (Fin.snoc (fun j : Fin m => (WithLp.ofLp (z : Amb m)).1 j.succ) (WithLp.ofLp (z : Amb m)).2 :
      Fin (m + 1) → ℝ) (Fin.castSucc i) = _
    rw [Fin.snoc_castSucc]; rfl
  have h3 : ht (toAmb.symm (z : Amb m)) = height z := by rw [ht, toAmb_symm_last, snd_coe]
  have hX : ‖X‖ ^ 2 = X 0 ^ 2 + ∑ i : Fin m, X i.succ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have hin : inner ℝ (betaR d r) X = -r (Fin.castAdd m 0) * X 0 +
      ∑ i : Fin m, r (Fin.natAdd 3 i) / Real.sqrt (d i) * X i.succ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [betaR, mul_comm]
  have hsq : ∀ i : Fin m, Real.sqrt (d i) ≠ 0 := fun i => (sqrt_d_pos d hd i).ne'
  have hs : ∑ i : Fin m, r (Fin.natAdd 3 i) * (X i.succ / (Real.sqrt (d i) * height z)) =
      (∑ i : Fin m, r (Fin.natAdd 3 i) / Real.sqrt (d i) * X i.succ) / height z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hsq i
    field_simp
  rw [quadF, ← hXdef, hX, hin, dotProduct, Fin.sum_univ_add, Fin.sum_univ_three, hv, hypF]
  simp only [Fin.append_left, Fin.append_right, h1, h2, h3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hs]
  field_simp
  ring

/-- A functional vanishing on the hyperboloid model `hv(ℋ^{n+1})` is zero (`span_hv`). -/
theorem eq_zero_of_dot_hv (hd : ∀ i, 0 < d i) {r : Fin (3 + m) → ℝ}
    (h : ∀ z : UH m, r ⬝ᵥ hv d z = 0) : r = 0 := by
  let f : (Fin (3 + m) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => r ⬝ᵥ v
      map_add' := dotProduct_add r
      map_smul' := fun c v => dotProduct_smul c r v }
  have hf : f = 0 := LinearMap.ext_on_range (span_hv d hd) fun z => h z
  funext k
  have := LinearMap.congr_fun hf (Pi.single k 1)
  simpa [f] using this

/-- The matrix of `g ∈ O_Q(ℝ)°` determines `g`. -/
theorem oMat_injective {g : GQ d} (h : oMat g = 1) : g = 1 :=
  Subtype.ext (Subtype.ext (Units.ext h))

variable [hdF : Fact (∀ i, 0 < d i)]

/-- The fixed-point set of `g ∈ O_Q(ℝ)°` lies in the zero set of `quadF` for every row of
`oMat g - 1`. -/
theorem fixedSet_subset (g : GQ d) (i : Fin (3 + m)) :
    {z : UH m | g • z = z} ⊆
      {z | quadF ((oMat g - 1) i (Fin.castAdd m 1)) ((oMat g - 1) i (Fin.castAdd m 2))
        (betaR d ((oMat g - 1) i)) z = 0} := by
  intro z hz
  have h1 : oMat g *ᵥ hv d z = hv d z := by rw [← hv_smul, show g • z = z from hz]
  have h2 : ((oMat g - 1) *ᵥ hv d z) i = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_self, Pi.zero_apply]
  change quadF _ _ _ z = 0
  rw [← dot_hv_mul_height d hdF.out]
  change ((oMat g - 1) *ᵥ hv d z) i * height z = 0
  rw [h2, zero_mul]

/-- **The fixed-point set of a nontrivial `g ∈ O_Q(ℝ)°` in `ℋ^{n+1}` is null** for the hyperbolic
volume. It lies in `{z | ℓ(hyp z) = 0}` for a nonzero row `ℓ` of `oMat g - 1`, which in upper
half-space coordinates is the zero set of a nonzero `b (‖X‖² + t²) + ⟪β, X⟫ + c`. -/
theorem hypVol_fixedSet_null [MeasurableSpace (UH m)] [BorelSpace (UH m)] (g : GQ d)
    (hg : g ≠ 1) : hypVol m {z : UH m | g • z = z} = 0 := by
  have hM : oMat g - 1 ≠ 0 := fun h => hg (oMat_injective d (sub_eq_zero.1 h))
  obtain ⟨i, hi⟩ : ∃ i, (oMat g - 1) i ≠ 0 := by
    by_contra! h
    exact hM (funext fun i => h i)
  refine measure_mono_null (fixedSet_subset d g i) (hypVol_quadF_null _ _ _ ?_)
  by_contra! h0
  obtain ⟨hb, hβ, hc⟩ := h0
  refine hi (eq_zero_of_dot_hv d hdF.out fun z => ?_)
  have := dot_hv_mul_height d hdF.out ((oMat g - 1) i) z
  rw [quadF, hb, hβ, hc] at this
  simp only [zero_mul, inner_zero_left, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (height_pos z).ne'

end FixedSet

/-! ### Existence of a fundamental domain of `φ(Γ)` in `ℋ^{n+1}` -/

section Exists

open CliffAuto.Arithmeticity.FinalOnH CliffAuto.Arithmeticity.FinalVolume
open CliffAuto.Representability.SymSpaceManifold
open CliffAuto.Mobius.IsometriesRiemannian
open TauCeti TauCeti.UpperHalfSpace
open scoped Manifold

variable {m : ℕ} (d : Fin m → ℤ) [hdF : Fact (∀ i, 0 < d i)]
  [MeasurableSpace (UH m)] [BorelSpace (UH m)]

/-- **Every countable subgroup of `O_Q(ℝ)°` acting properly discontinuously on `ℋ^{n+1}` has a
measurable fundamental domain** for the hyperbolic volume. -/
theorem exists_isFundamentalDomain_hypVol (H : Subgroup (GQ d)) [Countable H]
    [ProperlyDiscontinuousSMul H (UH m)] :
    ∃ A : Set (UH m), MeasurableSet A ∧ IsFundamentalDomain H A (hypVol m) :=
  exists_isFundamentalDomain (hypVol m) fun γ hγ =>
    hypVol_fixedSet_null d (γ : GQ d) (fun h => hγ (Subtype.ext h))

/-- The hyperbolic volume of `ℋ^{n+1}` is not the zero measure. -/
theorem hypVol_ne_zero : hypVol m ≠ 0 := by
  intro h
  have hpos := chartRiemannianVolume_pos (I := 𝓘(ℝ, Amb m)) (M := UH m) (base m)
  rw [← riemannianVolume_apply_of_subset subset_rfl] at hpos
  change 0 < hypVol m _ at hpos
  rw [h] at hpos
  simp at hpos

end Exists

/-! ### `thm:arithmeticity-main`: finite hyperbolic volume of `Γ \ ℋ^{n+1}`, non-vacuously -/

section Main

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders CliffAuto.Arithmeticity
open CliffAuto.Arithmeticity.FinalOnH CliffAuto.Arithmeticity.MobiusSigma
open CliffAuto.Arithmeticity.FinalVolume
open CliffAuto.Mobius.Inverses CliffAuto.Mobius.IsometriesRiemannian CliffAuto.Domains.BubbleDomain
open CliffAuto.Representability.SymSpace CliffAuto.Representability.SymSpaceManifold
open CliffAuto.Domains.L4684 CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox
open TauCeti TauCeti.UpperHalfSpace

attribute [local instance] affGroup isTopologicalGroup_aff isHaarMeasure_orbMeasure
  isMulLeftInvariant_hypVol

variable {m : ℕ} (d : Fin m → ℤ) [hdF : Fact (∀ i, 0 < d i)]

/-- **Positivity of the Haar scalar** `c` in `hypVol = c • orb_* ν` (`FinalVolume.hypVol_eq_smul`). -/
theorem haarScalarFactor_pos [MeasurableSpace (GQ d)] [BorelSpace (GQ d)]
    [MeasurableSpace (UH m)] [BorelSpace (UH m)] (ν : Measure (GQ d)) [ν.IsHaarMeasure] :
    0 < Measure.haarScalarFactor (hypVol m) (orbMeasure d ν) := by
  refine pos_iff_ne_zero.2 fun hc => hypVol_ne_zero (m := m) ?_
  rw [hypVol_eq_smul d ν, hc, zero_smul]

/-- **`thm:arithmeticity-main`, finite volume of `Γ \ ℋ^{n+1}`, non-vacuously** (auto tex
line 795): "`Γ \ ℋ^{n+1}` has finite volume". There is a measurable fundamental domain
`A ⊆ ℋ^{n+1}` of `φ(Γ)` for the hyperbolic (Riemannian) volume, its volume is positive and finite,
and it equals Mathlib's `covolume` of `φ(Γ)` on `ℋ^{n+1}`.

Compared with `FinalVolume.arithmeticity_main_finiteHypVolume_onH`, the hypotheses
`[SMulInvariantMeasure (φ Γ) G ν]`, `[MeasurableConstSMul (φ Γ) G]`, the quotient measure `μ` with
`[QuotientMeasureEqMeasurePreimage ν μ]`, and `[HasFundamentalDomain (φ Γ) G ν]` are discharged:
the first two are instances, and the preimage in `G = O_Q(ℝ)°` of the fundamental domain built
here is a fundamental domain for `ν` (`FinalVolume.isFundamentalDomain_preimage_orb`, using
`haarScalarFactor_pos`), whose quotient measure is taken as `μ`. -/
theorem arithmeticity_main_existsFundamentalDomain_finiteHypVolume
    (hMorrisBB : MorrisCommensurableImage) (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* GQ d) (hφ : IsMobiusRep d hdF.out φ)
    [MeasurableSpace (GQ d)] [BorelSpace (GQ d)]
    (ν : Measure (GQ d)) [ν.IsHaarMeasure] [Countable (Γ.map φ)]
    [MeasurableSpace (UH m)] [BorelSpace (UH m)] :
    ∃ A : Set (UH m), MeasurableSet A ∧ IsFundamentalDomain (Γ.map φ) A (hypVol m) ∧
      0 < hypVol m A ∧ hypVol m A < ⊤ ∧ covolume (Γ.map φ) (UH m) (hypVol m) = hypVol m A := by
  have := arithmeticity_main_properlyDiscontinuous_onH d hMorrisBB hBHC O hO hOs Γ hΓ φ hφ
  obtain ⟨A, hAm, hA⟩ := exists_isFundamentalDomain_hypVol d (Γ.map φ)
  have hc := (haarScalarFactor_pos d ν).ne'
  have hF := isFundamentalDomain_preimage_orb d ν hc (Γ.map φ) hA
  have : HasFundamentalDomain (Γ.map φ) (GQ d) ν := hF.hasFundamentalDomain ν
  let μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (GQ d))) :=
    (ν.restrict (orb d ⁻¹' A)).map (Quotient.mk _)
  have : QuotientMeasureEqMeasurePreimage ν μ := ⟨fun t ht => (ht.quotientMeasure_eq ν hF).symm⟩
  obtain ⟨hinv, hfin, -⟩ :=
    _root_.CliffAuto.Arithmeticity.FinalVolume.arithmeticity_main_finiteHypVolume_onH d hMorrisBB
      hBHC O hO hOs Γ hΓ φ hφ ν μ
  have := hinv
  exact ⟨A, hAm, hA, pos_iff_ne_zero.2 (hA.measure_ne_zero hypVol_ne_zero), hfin A hA,
    hA.covolume_eq_volume (hypVol m)⟩

/-- `covolume (φ Γ) ℋ^{n+1} vol` is positive and finite, under the hypotheses of
`arithmeticity_main_existsFundamentalDomain_finiteHypVolume`. -/
theorem arithmeticity_main_covolume_pos_lt_top
    (hMorrisBB : MorrisCommensurableImage) (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* GQ d) (hφ : IsMobiusRep d hdF.out φ)
    [MeasurableSpace (GQ d)] [BorelSpace (GQ d)]
    (ν : Measure (GQ d)) [ν.IsHaarMeasure] [Countable (Γ.map φ)]
    [MeasurableSpace (UH m)] [BorelSpace (UH m)] :
    0 < covolume (Γ.map φ) (UH m) (hypVol m) ∧ covolume (Γ.map φ) (UH m) (hypVol m) < ⊤ := by
  obtain ⟨A, -, -, h0, h1, h2⟩ := arithmeticity_main_existsFundamentalDomain_finiteHypVolume d
    hMorrisBB hBHC O hO hOs Γ hΓ φ hφ ν
  exact h2 ▸ ⟨h0, h1⟩

end Main

end CliffAuto.Arithmeticity.FundamentalDomainH

