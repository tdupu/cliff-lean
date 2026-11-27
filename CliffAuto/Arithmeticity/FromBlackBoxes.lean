import CliffAuto.BlackBox.Morris
import CliffAuto.BlackBox.BorelHarishChandra
import CliffAuto.Arithmeticity.Arithmeticity
import CliffAuto.Arithmeticity.ProperDiscontinuityQuotient
import CliffAuto.Arithmeticity.DiscreteOrbits
import CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient

/-!
# `thm:arithmeticity` and `thm:arithmeticity-main` from the two black boxes

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Theorem
`thm:arithmeticity` (in `sec:arithmetic-groups`) and Theorem `thm:arithmeticity-main`
(line 795), second paragraph:

  "As a consequence the group `Γ = PSL_2(𝒪) ⊂ PSL_2(ℂ_n)` with its subspace topology is
  discrete, its orbits on `ℋ^{n+1}` are discrete in the subspace topology, and `Γ\ℋ^{n+1}` has
  finite volume."

The existing theorems take hypotheses specialised to the very `Γ` in question:
`thm_arithmeticity` takes `hMorris` (the commensurability of `ψ(SL_2(Λ))` with `SO_Q(ℤ)`), and
the corollaries in `ProperDiscontinuity*`, `DiscreteOrbits`, `FiniteVolumeDoubleQuotient` take
`hBHC_discrete` / `hBHC_covolume` for the given `Γ`. Here these instance hypotheses are derived
from the general black boxes `CliffAuto.BlackBox.MorrisCommensurableImage` and
`CliffAuto.BlackBox.BorelHarishChandra`, and the existing theorems are then applied.

## Hypotheses that remain (all explicit arguments)

* Structure of `ψ` (replacing `hMorris`): a closed `ℤ`-subgroup scheme `G ⊂ SL_N` (standing for
  `SL_2(Clf_q)` embedded by left multiplication on `M_2(Λ)`), semisimple (`hG`); a surjective
  `ℚ`-homomorphism `Ψ : G_ℚ → SO_{Q,ℚ}` (`hΨ`); a homomorphism `ι : SL_2(Clf_q(ℚ)) → G(ℝ)` with
  `ι(SL_2(Λ)) = G(ℤ)` (`hι`, the manuscript's `SL_2(Λ) = SL_2(Clf_q)(ℤ)`), and `ψ = Ψ_ℝ ∘ ι`
  (`hψ`). This is exactly what the proof says it uses of `ψ` ("Of `ψ` we only use that it is a
  homomorphism of `ℚ`-groups `SL_2(Clf_q)_ℚ → SO_{Q,ℚ}` …"). None of it is constructed in the
  workspace: `thm:mcinroy` (`SL_2(Clf_q) → Spin_Q → O_Q`) is not available as a polynomial map
  of matrix group schemes.
* `hss`: `SO_Q` is semisimple (`Q = x² - yz + q` nondegenerate of rank `n + 2 ≥ 3`, so
  `Lie(SO_Q(ℝ)) ≅ 𝔰𝔬(1, n+1)`). Needed because Borel–Harish-Chandra is only true for semisimple
  groups; not proved here.
* `hσ` (unchanged from `thm_arithmeticity`): a continuous automorphism `σ` of `O_Q(ℝ)°` with
  `σ ∘ ψ = φ`. It is NOT discharged by `CliffAuto/Mobius/IsometriesItem5.lean`
  (`psl2EquivSO`) or `IsometriesRiemannian.lean`, because: (1) `φ`, `ψ` here are maps out of
  `SL_2(Clf_q(ℚ))` into `OQc (bigU M) ⊂ SO_Q(ℝ) ⊂ GL_{n+2}(ℝ)`, while `psl2EquivSO` is a group
  isomorphism `PSL_2(C_n) ≃* SO(Q')°` for the real Clifford algebra `C_n`, with Tau Ceti's
  `specialOrthogonalGroup` of the different form `Q' = -|w|² + yz - x²` on
  `(ℝ^p × (ℝ × ℝ)) × ℝ`; no isomorphism `SO(Q')° ≃ OQc (bigU M)`, and no inclusion
  `SL_2(Clf_q(ℚ)) → SL_2(C_n)`, is formalized; (2) `psl2EquivSO` is a `MulEquiv`, with no
  continuity statement in either direction, whereas `σ` must be a `ContinuousMulEquiv`;
  (3) the Möbius map `φ` would be `psl2Hom : PSL_2(C_n) →* Isom(ℋ^{n+1})`, whose surjectivity
  onto `Isom(ℋ^{n+1})°` and identification with `O_{1,n+1}(ℝ)°` are explicitly not formalized
  (`IsometriesRiemannian`, "Not formalized"). So `σ = φψ⁻¹` cannot be built.
* For the corollaries: `K ⊂ O_Q(ℝ)°` compact (`hK`, the maximal compact; `H/K` stands for
  `ℋ^{n+1}`, an identification not formalized), the instance arguments `T2Space (H ⧸ K)`,
  `LocallyCompactSpace (H ⧸ K)`, and the measure-theoretic instance arguments of
  `arithmetic_doubleQuotient_isFiniteMeasure` (Borel structure, a Haar measure `ν`, a quotient
  measure `μ` on `Γ\H`).

## Main declarations

* `hMorris_of_blackBox`: `hMorris` from `MorrisCommensurableImage`.
* `thm_arithmeticity_of_blackBox`: `thm:arithmeticity`, via `thm_arithmeticity`.
* `thm_arithmeticity_ss`: the same with `IsSSArithmetic` (needed to feed Borel–Harish-Chandra).
* `arithmeticity_main_discrete`, `arithmeticity_main_properlyDiscontinuous`,
  `arithmeticity_main_orbit_isDiscrete`, `arithmeticity_main_finiteVolume`: the consequences in
  `thm:arithmeticity-main`, with `H = O_Q(ℝ)°` in place of `PSL_2(ℂ_n)` (via the isomorphism
  `φ`) and `H/K` in place of `ℋ^{n+1}`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 68) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.FromBlackBoxes

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox
open MeasureTheory

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- `hMorris` of `thm_arithmeticity`, derived from the general black box
`MorrisCommensurableImage`, given that `ψ` factors as `Ψ_ℝ ∘ ι` for a surjective
`ℚ`-homomorphism `Ψ : G_ℚ → SO_{Q,ℚ}` from a semisimple `G` with `ι(SL_2(Λ)) = G(ℤ)`. -/
theorem hMorris_of_blackBox (hMorrisBB : MorrisCommensurableImage)
    (ψ : SL2Q M →* OQc (bigU M)) {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g)) :
    ((sl2Of M (Lam M)).map ((OQc (bigU M)).subtype.comp ψ)).Commensurable
      (SOQ (bigU M)).intPoints := by
  have e : (OQc (bigU M)).subtype.comp ψ = (Ψ.map ℝ).comp ι := MonoidHom.ext hψ
  rw [e, ← Subgroup.map_map, hι]
  exact hMorrisBB G (SOQ (bigU M)) Ψ hG hΨ

/-- **`thm:arithmeticity`** from the Morris black box: `φ(Γ)` is an arithmetic subgroup of
`O_Q(ℝ)°`. Same statement and conventions as `CliffAuto.Arithmeticity.thm_arithmeticity`
(see its docstring for the quote and divergences), with `hMorris` replaced by the general
black box and the structure of `ψ` (see the module docstring); `hσ` remains. -/
theorem thm_arithmeticity_of_blackBox (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g)) :
    IsArithmetic (OQc (bigU M)) (Γ.map φ) :=
  thm_arithmeticity M O hO hOs Γ hΓ φ ψ hσ
    (hMorris_of_blackBox M hMorrisBB ψ G hG Ψ hΨ ι hι hψ)

/-- `thm:arithmeticity` with the conclusion `IsSSArithmetic` (semisimple arithmetic pair), under
the extra hypothesis `hss` that `SO_Q` is semisimple. Same proof as `thm_arithmeticity`. -/
theorem thm_arithmeticity_ss (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hss : IsSemisimpleScheme (SOQ (bigU M))) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map φ) := by
  have hMorris := hMorris_of_blackBox M hMorrisBB ψ G hG Ψ hΨ ι hι hψ
  have hΓO : Γ = sl2Of M O := by
    ext g; rw [hΓ, mem_sl2Of_iff M hOs]
  obtain ⟨σ, hσ⟩ := hσ
  have h1 : ((sl2Of M (Lam M)).map ψ).Commensurable
      ((SOQ (bigU M)).intPoints.comap (OQc (bigU M)).subtype) := by
    have := hMorris.comap (OQc (bigU M)).subtype
    rwa [← Subgroup.map_map, Subgroup.comap_map_eq_self_of_injective
      (Subgroup.subtype_injective _)] at this
  have h2 : IsSSArithmetic _ ((sl2Of M (Lam M)).map ψ) :=
    .comm _ _ (soQ_int_ssArithmetic _ hss) h1
  have h3 : IsSSArithmetic _ ((sl2Of M O).map ψ) :=
    .comm _ _ h2 ((sl2_commensurable M hO).map ψ)
  have h4 := h3.map_equiv σ
  have e : cmap σ ((sl2Of M O).map ψ) = (sl2Of M O).map φ := by
    rw [cmap, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext hσ
  rwa [e, ← hΓO] at h4

/-- `thm:arithmeticity-main`, discreteness: `φ(PSL_2(𝒪))` is discrete in `O_Q(ℝ)°`
(equivalently, `PSL_2(𝒪)` is discrete in `PSL_2(ℂ_n)`, `φ` being a homeomorphism — not
formalized). From the two black boxes. -/
theorem arithmeticity_main_discrete (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hss : IsSemisimpleScheme (SOQ (bigU M))) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU M))) : Set (OQc (bigU M))) :=
  (hBHC _ _ (thm_arithmeticity_ss M hMorrisBB O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ hss)).1

set_option synthInstance.maxHeartbeats 200000 in
/-- Proper discontinuity (the corollary after `thm:borel-harish-chandra`) for `φ(PSL_2(𝒪))`,
on `O_Q(ℝ)°` and on `O_Q(ℝ)°/K` for compact `K`: `hBHC_discrete` of
`ProperDiscontinuityQuotient.arithmetic_properlyDiscontinuous` derived from the black boxes. -/
theorem arithmeticity_main_properlyDiscontinuous (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hss : IsSemisimpleScheme (SOQ (bigU M)))
    (K : Subgroup (OQc (bigU M))) (hK : IsCompact (K : Set (OQc (bigU M)))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M)) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M) ⧸ K) :=
  ProperDiscontinuityQuotient.arithmetic_properlyDiscontinuous (Γ.map φ) K
    (fun _ => arithmeticity_main_discrete M hMorrisBB hBHC O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι
      hψ hss)
    (thm_arithmeticity_of_blackBox M hMorrisBB O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ) hK

set_option synthInstance.maxHeartbeats 200000 in
/-- `thm:arithmeticity-main`, discrete orbits: the orbits of `φ(PSL_2(𝒪))` on `O_Q(ℝ)°/K`
(standing for `ℋ^{n+1}`) are discrete. `hBHC_discrete` of
`DiscreteOrbits.arithmetic_quotient_orbit_isDiscrete` derived from the black boxes. (The instance `SMul (Γ.map φ) (O_Q(ℝ)° ⧸ K)` needs more than the default
synthesis budget, hence the `set_option`.) -/
theorem arithmeticity_main_orbit_isDiscrete (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hss : IsSemisimpleScheme (SOQ (bigU M)))
    (K : Subgroup (OQc (bigU M))) [T2Space (OQc (bigU M) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU M) ⧸ K)] (hK : IsCompact (K : Set (OQc (bigU M))))
    (x : OQc (bigU M) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  DiscreteOrbits.arithmetic_quotient_orbit_isDiscrete (Γ.map φ) K
    (fun _ => arithmeticity_main_discrete M hMorrisBB hBHC O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι
      hψ hss)
    (thm_arithmeticity_of_blackBox M hMorrisBB O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ) hK x

/-- `thm:arithmeticity-main`, finite volume: for a Haar measure `ν` on `O_Q(ℝ)°` and the
quotient measure `μ` on `Γ\O_Q(ℝ)°`, the push-forward of `μ` to `Γ\(O_Q(ℝ)°/K)` (standing for
`Γ\ℋ^{n+1}` with its hyperbolic volume, an identification not formalized) is finite, for
`Γ = φ(PSL_2(𝒪))`. `hBHC_covolume` of
`FiniteVolumeDoubleQuotient.arithmetic_doubleQuotient_isFiniteMeasure` derived from the black
boxes. -/
theorem arithmeticity_main_finiteVolume (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    {N : ℕ} (G : CliffAuto.Arithmeticity.ClosedSubgroupScheme N)
    (hG : IsSemisimpleScheme G) (Ψ : QHom G (SOQ (bigU M)))
    (hΨ : Ψ.IsSurjective) (ι : SL2Q M →* G.pts ℝ) (hι : (sl2Of M (Lam M)).map ι = G.intPoints)
    (hψ : ∀ g, ((ψ g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (ι g))
    (hss : IsSemisimpleScheme (SOQ (bigU M)))
    (K : Subgroup (OQc (bigU M)))
    [MeasurableSpace (OQc (bigU M))] [BorelSpace (OQc (bigU M))]
    (ν : Measure (OQc (bigU M))) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (OQc (bigU M)) ν]
    [MeasurableConstSMul (Γ.map φ) (OQc (bigU M))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (OQc (bigU M)))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (OQc (bigU M)) ν] :
    IsFiniteMeasure (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) K)) := by
  have hss' := thm_arithmeticity_ss M hMorrisBB O hO hOs Γ hΓ φ ψ hσ G hG Ψ hΨ ι hι hψ hss
  refine FiniteVolumeDoubleQuotient.arithmetic_doubleQuotient_isFiniteMeasure (Γ.map φ) K ν μ
    (fun _ => ?_) hss'.toIsArithmetic
  obtain ⟨F, hF, hFfin⟩ := (hBHC _ _ hss').2 ν
  rw [hF.covolume_eq_volume ν]
  exact hFfin.ne

end CliffAuto.Arithmeticity.FromBlackBoxes
