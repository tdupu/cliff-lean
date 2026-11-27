import CliffAuto.Arithmeticity.SL2Semisimple
import CliffAuto.Arithmeticity.PsiConnected
import CliffAuto.Arithmeticity.MobiusSigma

/-!
# `thm:arithmeticity` and `thm:arithmeticity-main`: final statements (NIGHT-QUEUE item 81)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`.

`thm:arithmeticity` (line 4322):

> Let `φ : PSL_2(ℂ_n) → O_{1,n+1}(ℝ)°` be the isomorphism of groups given first by acting via
> Möbius transformations on `ℋ^{n+1}` and then by identifying orientation-preserving isometries
> of `ℋ^{n+1}` with `O_{1,n+1}(ℝ)°`. Let `q = d_1x_1² + ⋯ + d_{n-1}x_{n-1}²` be a positive
> definite quadratic form over `ℤ`, let `𝒪` be an order in `(-d_1,…,-d_{n-1} / ℚ)` which is
> closed under `*` (for example `𝒪 = (-d_1,…,-d_{n-1} / ℤ)`), and let `Γ = PSL_2(𝒪)` be the
> image of `SL_2(𝒪)` in `PSL_2(ℂ_n)`. The group `φ(Γ)` is an arithmetic subgroup of `O_Q(ℝ)°`
> where `Q = x² - yz + q`.

`thm:arithmeticity-main` (line 795):

> For `𝒪` an order in `(-d_1,-d_2,…,-d_{n-1} / ℚ)` which is closed under `*`, the groups
> `PSL_2(𝒪)` are arithmetic. More precisely, `PSL_2(𝒪)` can be identified with an arithmetic
> subgroup of `SO_{1,n+1}(ℝ)°` acting on `ℋ^{n+1}`, and the action is given by Möbius
> transformations. As a consequence the group `Γ = PSL_2(𝒪) ⊂ PSL_2(ℂ_n)` with its subspace
> topology is discrete, its orbits on `ℋ^{n+1}` are discrete in the subspace topology, and
> `Γ \ ℋ^{n+1}` has finite volume.

This file assembles the separately proved discharges:

* `G = SL2C M`, `ι`, `hι`, `hψ` (`DischargePsi`), `Ψ`, `hΨ` (`ConstructPsi`),
  `hss` (`SOSemisimple`);
* `hG : IsSemisimpleScheme (SL2C M)` (`SL2Semisimple.isSemisimpleScheme_SL2C`);
* `hconn` (`PsiConnected.hconn_Psi`, from positive definiteness, proved here for diagonal `d > 0`
  as `posDef_diagonal`);
* `hσ` with `σ = id` for the Möbius representation (`MobiusSigma.hσ_mobius`), and
  `hM : det(M + Mᵀ) ≠ 0` for `M = diag d` (`MobiusSigma.det_diagonal_ne`).

## Hypotheses that remain

* **`MorrisCommensurableImage`** (all statements) and **`BorelHarishChandra`** (the four
  corollaries): the two arithmetic-group black boxes, both listed in
  `lean-auto/BLACKBOX-INVENTORY.md` (section A).
* For the corollaries, exactly the data that the existing corollaries of `FromBlackBoxes` take:
  a compact subgroup `K` of `O_Q(ℝ)°` (the quotient `O_Q(ℝ)°/K` stands for `ℋ^{n+1}`; it is not
  identified with `ℋ^{n+1}` here), the instances `T2Space`/`LocallyCompactSpace` on `O_Q(ℝ)°/K`
  for discrete orbits, and for finite volume the measurable structure, a Haar measure `ν`,
  countability of `φ(Γ)`, invariance/measurability instances, a measure `μ` on `φ(Γ)\O_Q(ℝ)°`
  with `QuotientMeasureEqMeasurePreimage ν μ`, and a fundamental domain instance.

## Divergences

* `q = diag(d)` is `qR (Matrix.diagonal d)`, `m = n - 1` variables, `d_j > 0` (this is
  "positive definite" for a diagonal form). `ℋ^{n+1}` is `UH m` (`n = m + 1`).
* `Γ` is `SL_2(𝒪)` as a subgroup of `SL_2(Clf_q(ℚ))` (`hΓ`), and `φ` is a homomorphism
  `SL_2(Clf_q(ℚ)) → O_Q(ℝ)°` (not `PSL_2(ℂ_n) → O_Q(ℝ)°`); `φ(Γ) = Γ.map φ` is the same set as
  the image of `PSL_2(𝒪)`, since `φ` factors through `PSL_2`.
* "`φ` is the Möbius representation" is `MobiusSigma.IsMobiusRep d hd φ`: `φ(g)` acts on the
  hyperboloid model of `ℋ^{n+1}` as the Möbius transformation of `g` acts on `ℋ^{n+1}`.
* The target group is `O_Q(ℝ)° = OQc (bigU (diag d))` (identity component of `SO_Q(ℝ)`),
  `Q = x² - yz + q`, for all statements (the main theorem's `SO_{1,n+1}(ℝ)°`).
* "Discrete orbits on `ℋ^{n+1}`" and "`Γ\ℋ^{n+1}` has finite volume" are stated on `O_Q(ℝ)°/K`
  and as finiteness of the pushforward of `μ` to the double quotient `φ(Γ)\O_Q(ℝ)°/K`, as in
  `FromBlackBoxes`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 81) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.Final

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders CliffAuto.Arithmeticity
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.Arithmeticity.ConstructPsi
open CliffAuto.Arithmeticity.MobiusSigma CliffAuto.Arithmeticity.PsiConnected
open CliffAuto.Arithmeticity.SL2Semisimple CliffAuto.Arithmeticity.SOSemisimple
open CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox MeasureTheory
open scoped Matrix

variable {m : ℕ} (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)

include hd in
/-- `q = d_1x_1² + ⋯ + d_mx_m²` with all `d_j > 0` is positive definite over `ℝ`. -/
theorem posDef_diagonal : (qR (Matrix.diagonal d) ℝ).PosDef := by
  intro w hw
  rw [qR_diagonal]
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; exact hw (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
  have hle : ∀ j ∈ Finset.univ, 0 ≤ (d j : ℝ) * (w j * w j) := fun j _ =>
    mul_nonneg (by exact_mod_cast (hd j).le) (mul_self_nonneg _)
  have hlt : 0 < (d i : ℝ) * (w i * w i) :=
    mul_pos (by exact_mod_cast hd i) (mul_self_pos.2 hi)
  exact lt_of_lt_of_le hlt (Finset.single_le_sum hle (Finset.mem_univ i))

/-- `hconn` for diagonal positive `q`. -/
theorem hconn_diagonal : ∀ g, (Psi (Matrix.diagonal d) (det_diagonal_ne d hd)).map ℝ
    (iota (Matrix.diagonal d) g) ∈ OQc (bigU (Matrix.diagonal d)) :=
  hconn_Psi _ (posDef_diagonal d hd) (det_diagonal_ne d hd)

/-- **`thm:arithmeticity`** (auto tex line 4322), final form.

> Let `φ : PSL_2(ℂ_n) → O_{1,n+1}(ℝ)°` be the isomorphism of groups given first by acting via
> Möbius transformations on `ℋ^{n+1}` and then by identifying orientation-preserving isometries
> of `ℋ^{n+1}` with `O_{1,n+1}(ℝ)°`. Let `q = d_1x_1² + ⋯ + d_{n-1}x_{n-1}²` be a positive
> definite quadratic form over `ℤ`, let `𝒪` be an order in `(-d_1,…,-d_{n-1} / ℚ)` which is
> closed under `*` […], and let `Γ = PSL_2(𝒪)` be the image of `SL_2(𝒪)` in `PSL_2(ℂ_n)`.
> The group `φ(Γ)` is an arithmetic subgroup of `O_Q(ℝ)°` where `Q = x² - yz + q`.

Here `q = diag d` with all `d_j > 0`, `O` an order closed under `*` (`IsStarStable`),
`Γ = SL_2(O)` (`hΓ`), and `φ` any homomorphism with `IsMobiusRep d hd φ`.
**Only remaining hypothesis:** the black box `MorrisCommensurableImage`
(listed in `lean-auto/BLACKBOX-INVENTORY.md`). -/
theorem thm_arithmeticity_final (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ) :
    IsSSArithmetic (OQc (bigU (Matrix.diagonal d))) (Γ.map φ) :=
  thm_arithmeticity_Psi _ (det_diagonal_ne d hd) hMorrisBB O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C _ (det_diagonal_ne d hd)) (hconn_diagonal d hd) φ
    (hσ_mobius d hd (hconn_diagonal d hd) φ hφ)

/-- **`thm:arithmeticity-main`, discreteness** (auto tex line 795): "the group
`Γ = PSL_2(𝒪) ⊂ PSL_2(ℂ_n)` with its subspace topology is discrete", for the Möbius
representation `φ`, `q = diag d`, `d_j > 0`, `O` closed under `*`, `Γ = SL_2(O)`.
**Remaining hypotheses:** the black boxes `MorrisCommensurableImage` and `BorelHarishChandra`
(both listed in `lean-auto/BLACKBOX-INVENTORY.md`). -/
theorem arithmeticity_main_discrete_final (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU (Matrix.diagonal d)))) :
      Set (OQc (bigU (Matrix.diagonal d)))) :=
  arithmeticity_main_discrete_Psi _ (det_diagonal_ne d hd) hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C _ (det_diagonal_ne d hd)) (hconn_diagonal d hd) φ
    (hσ_mobius d hd (hconn_diagonal d hd) φ hφ)

set_option synthInstance.maxHeartbeats 200000 in
/-- **`thm:arithmeticity-main`, proper discontinuity** (auto tex line 795, the action of `Γ` on
`ℋ^{n+1}`), on `O_Q(ℝ)°` and on `O_Q(ℝ)°/K` for a compact subgroup `K` (standing for
`ℋ^{n+1}`). **Remaining hypotheses:** the black boxes `MorrisCommensurableImage` and
`BorelHarishChandra` (both listed in `lean-auto/BLACKBOX-INVENTORY.md`), and the compact `K`. -/
theorem arithmeticity_main_properlyDiscontinuous_final (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ)
    (K : Subgroup (OQc (bigU (Matrix.diagonal d))))
    (hK : IsCompact (K : Set (OQc (bigU (Matrix.diagonal d))))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU (Matrix.diagonal d))) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU (Matrix.diagonal d)) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous_Psi _ (det_diagonal_ne d hd) hMorrisBB hBHC O hO hOs
    Γ hΓ (isSemisimpleScheme_SL2C _ (det_diagonal_ne d hd)) (hconn_diagonal d hd) φ
    (hσ_mobius d hd (hconn_diagonal d hd) φ hφ) K hK

set_option synthInstance.maxHeartbeats 200000 in
/-- **`thm:arithmeticity-main`, discrete orbits** (auto tex line 795): "its orbits on
`ℋ^{n+1}` are discrete in the subspace topology", on `O_Q(ℝ)°/K` (standing for `ℋ^{n+1}`).
**Remaining hypotheses:** the black boxes `MorrisCommensurableImage` and `BorelHarishChandra`
(both listed in `lean-auto/BLACKBOX-INVENTORY.md`), the compact `K`, and the `T2Space` /
`LocallyCompactSpace` instances on `O_Q(ℝ)°/K`. -/
theorem arithmeticity_main_orbit_isDiscrete_final (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ)
    (K : Subgroup (OQc (bigU (Matrix.diagonal d))))
    [T2Space (OQc (bigU (Matrix.diagonal d)) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU (Matrix.diagonal d)) ⧸ K)]
    (hK : IsCompact (K : Set (OQc (bigU (Matrix.diagonal d)))))
    (x : OQc (bigU (Matrix.diagonal d)) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  arithmeticity_main_orbit_isDiscrete_Psi _ (det_diagonal_ne d hd) hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C _ (det_diagonal_ne d hd)) (hconn_diagonal d hd) φ
    (hσ_mobius d hd (hconn_diagonal d hd) φ hφ) K hK x

/-- **`thm:arithmeticity-main`, finite volume** (auto tex line 795): "`Γ\ℋ^{n+1}` has finite
volume", as finiteness of the pushforward of `μ` to `φ(Γ)\O_Q(ℝ)°/K`.
**Remaining hypotheses:** the black boxes `MorrisCommensurableImage` and `BorelHarishChandra`
(both listed in `lean-auto/BLACKBOX-INVENTORY.md`), the subgroup `K`, and the measure-theoretic
data (`MeasurableSpace`, `BorelSpace`, Haar `ν`, `Countable`, invariance and measurability
instances, `μ` with `QuotientMeasureEqMeasurePreimage ν μ`, `HasFundamentalDomain`). -/
theorem arithmeticity_main_finiteVolume_final (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))) (hφ : IsMobiusRep d hd φ)
    (K : Subgroup (OQc (bigU (Matrix.diagonal d))))
    [MeasurableSpace (OQc (bigU (Matrix.diagonal d)))] [BorelSpace (OQc (bigU (Matrix.diagonal d)))]
    (ν : Measure (OQc (bigU (Matrix.diagonal d)))) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (OQc (bigU (Matrix.diagonal d))) ν]
    [MeasurableConstSMul (Γ.map φ) (OQc (bigU (Matrix.diagonal d)))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (OQc (bigU (Matrix.diagonal d))))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (OQc (bigU (Matrix.diagonal d))) ν] :
    IsFiniteMeasure (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) K)) :=
  arithmeticity_main_finiteVolume_Psi _ (det_diagonal_ne d hd) hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C _ (det_diagonal_ne d hd)) (hconn_diagonal d hd) φ
    (hσ_mobius d hd (hconn_diagonal d hd) φ hφ) K ν μ

/-! ### The same statements for *the* Möbius representation -/

/-- **The Möbius representation** `φ : SL_2(Clf_q(ℚ)) → O_Q(ℝ)°` for `q = diag d`, `d_j > 0`: the
unique homomorphism with `IsMobiusRep d hd` (`MobiusSigma.existsUnique_isMobiusRep`). -/
noncomputable def mobiusRep : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d)) :=
  (existsUnique_isMobiusRep d hd (hconn_diagonal d hd)).exists.choose

theorem mobiusRep_isMobiusRep : IsMobiusRep d hd (mobiusRep d hd) :=
  (existsUnique_isMobiusRep d hd (hconn_diagonal d hd)).exists.choose_spec

/-- Any `φ` with `IsMobiusRep` equals `mobiusRep`. -/
theorem eq_mobiusRep {φ : SL2Q (Matrix.diagonal d) →* OQc (bigU (Matrix.diagonal d))}
    (hφ : IsMobiusRep d hd φ) : φ = mobiusRep d hd :=
  isMobiusRep_unique d hd hφ (mobiusRep_isMobiusRep d hd)

/-- **`thm:arithmeticity`** (auto tex line 4322) for `φ = mobiusRep d hd`, the Möbius
representation; no `φ` is quantified. **Only remaining hypothesis:** the black box
`MorrisCommensurableImage` (listed in `lean-auto/BLACKBOX-INVENTORY.md`). -/
theorem thm_arithmeticity_mobiusRep (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O) :
    IsSSArithmetic (OQc (bigU (Matrix.diagonal d))) (Γ.map (mobiusRep d hd)) :=
  thm_arithmeticity_final d hd hMorrisBB O hO hOs Γ hΓ _ (mobiusRep_isMobiusRep d hd)

/-- `thm:arithmeticity-main`, discreteness, for `φ = mobiusRep d hd`. Remaining hypotheses:
`MorrisCommensurableImage`, `BorelHarishChandra` (in `lean-auto/BLACKBOX-INVENTORY.md`). -/
theorem arithmeticity_main_discrete_mobiusRep (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O) :
    IsDiscrete ((Γ.map (mobiusRep d hd) : Subgroup (OQc (bigU (Matrix.diagonal d)))) :
      Set (OQc (bigU (Matrix.diagonal d)))) :=
  arithmeticity_main_discrete_final d hd hMorrisBB hBHC O hO hOs Γ hΓ _
    (mobiusRep_isMobiusRep d hd)

set_option synthInstance.maxHeartbeats 200000 in
/-- `thm:arithmeticity-main`, proper discontinuity, for `φ = mobiusRep d hd`. Remaining
hypotheses: `MorrisCommensurableImage`, `BorelHarishChandra` (in
`lean-auto/BLACKBOX-INVENTORY.md`), the compact `K`. -/
theorem arithmeticity_main_properlyDiscontinuous_mobiusRep (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (K : Subgroup (OQc (bigU (Matrix.diagonal d))))
    (hK : IsCompact (K : Set (OQc (bigU (Matrix.diagonal d))))) :
    ProperlyDiscontinuousSMul (Γ.map (mobiusRep d hd)) (OQc (bigU (Matrix.diagonal d))) ∧
      ProperlyDiscontinuousSMul (Γ.map (mobiusRep d hd)) (OQc (bigU (Matrix.diagonal d)) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous_final d hd hMorrisBB hBHC O hO hOs Γ hΓ _
    (mobiusRep_isMobiusRep d hd) K hK

set_option synthInstance.maxHeartbeats 200000 in
/-- `thm:arithmeticity-main`, discrete orbits, for `φ = mobiusRep d hd`. Remaining hypotheses:
`MorrisCommensurableImage`, `BorelHarishChandra` (in `lean-auto/BLACKBOX-INVENTORY.md`), the
compact `K`, and the `T2Space` / `LocallyCompactSpace` instances on `O_Q(ℝ)°/K`. -/
theorem arithmeticity_main_orbit_isDiscrete_mobiusRep (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (K : Subgroup (OQc (bigU (Matrix.diagonal d))))
    [T2Space (OQc (bigU (Matrix.diagonal d)) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU (Matrix.diagonal d)) ⧸ K)]
    (hK : IsCompact (K : Set (OQc (bigU (Matrix.diagonal d)))))
    (x : OQc (bigU (Matrix.diagonal d)) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map (mobiusRep d hd)) x) :=
  arithmeticity_main_orbit_isDiscrete_final d hd hMorrisBB hBHC O hO hOs Γ hΓ _
    (mobiusRep_isMobiusRep d hd) K hK x

/-- `thm:arithmeticity-main`, finite volume, for `φ = mobiusRep d hd`. Remaining hypotheses:
`MorrisCommensurableImage`, `BorelHarishChandra` (in `lean-auto/BLACKBOX-INVENTORY.md`), `K`, and
the measure-theoretic data. -/
theorem arithmeticity_main_finiteVolume_mobiusRep (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR (Matrix.diagonal d) ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR (Matrix.diagonal d) ℚ) O) (Γ : Subgroup (SL2Q (Matrix.diagonal d)))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ (Matrix.diagonal d) g i j ∈ O)
    (K : Subgroup (OQc (bigU (Matrix.diagonal d))))
    [MeasurableSpace (OQc (bigU (Matrix.diagonal d)))] [BorelSpace (OQc (bigU (Matrix.diagonal d)))]
    (ν : Measure (OQc (bigU (Matrix.diagonal d)))) [ν.IsHaarMeasure]
    [Countable (Γ.map (mobiusRep d hd))]
    [SMulInvariantMeasure (Γ.map (mobiusRep d hd)) (OQc (bigU (Matrix.diagonal d))) ν]
    [MeasurableConstSMul (Γ.map (mobiusRep d hd)) (OQc (bigU (Matrix.diagonal d)))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map (mobiusRep d hd))
      (OQc (bigU (Matrix.diagonal d))))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map (mobiusRep d hd)) (OQc (bigU (Matrix.diagonal d))) ν] :
    IsFiniteMeasure
      (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map (mobiusRep d hd)) K)) :=
  arithmeticity_main_finiteVolume_final d hd hMorrisBB hBHC O hO hOs Γ hΓ _
    (mobiusRep_isMobiusRep d hd) K ν μ

end CliffAuto.Arithmeticity.Final

