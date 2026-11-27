import CliffAuto.Arithmeticity.DiscreteOrbits
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Finite covolume on a homogeneous-space quotient

The finite-volume consequence of `thm:arithmeticity-main` (auto-tex L795–799)
uses Borel–Harish-Chandra (`thm:borel-harish-chandra`, L4382–4388) as an
external input. A finite measure on the left-orbit quotient `Γ\H` pushes
forward to a finite measure on `Γ\(H/K)`. The map is induced by `H → H/K`.

This is a measure-transfer step. Identifying the resulting measure with
hyperbolic volume and identifying `H/K` with hyperbolic space remain open.
-/

namespace CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient

open MeasureTheory

variable {H : Type} [Group H] (Γ K : Subgroup H)

/-- The map `Γ\H → Γ\(H/K)` induced by the right-coset projection. -/
def doubleQuotientMap :
    Quotient (MulAction.orbitRel Γ H) →
      Quotient (MulAction.orbitRel Γ (H ⧸ K)) :=
  Quotient.lift
    (fun h : H => Quotient.mk _ (QuotientGroup.mk h : H ⧸ K))
    (by
      intro a b hab
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp hab)
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      apply MulAction.mem_orbit_iff.mpr
      refine ⟨g, ?_⟩
      rw [← hg]
      rfl)

@[simp]
theorem doubleQuotientMap_mk (h : H) :
    doubleQuotientMap Γ K (Quotient.mk _ h) =
      Quotient.mk _ (QuotientGroup.mk h : H ⧸ K) := rfl

/-- Every double coset has a representative in `H`, so the induced map is onto. -/
theorem doubleQuotientMap_surjective : Function.Surjective (doubleQuotientMap Γ K) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro q
  refine Quotient.inductionOn q ?_
  intro h
  exact ⟨Quotient.mk _ h, rfl⟩

/-- The induced map of orbit quotients is continuous. -/
theorem doubleQuotientMap_continuous
    [TopologicalSpace H] [IsTopologicalGroup H] :
    Continuous (doubleQuotientMap Γ K) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_quotient_mk'.comp QuotientGroup.continuous_mk

/-- Finite covolume of the left action gives a finite quotient measure on
`Γ\(H/K)`, with the latter defined by pushforward. The finite-covolume
conclusion is supplied as an explicit Borel–Harish-Chandra input. -/
theorem arithmetic_doubleQuotient_isFiniteMeasure
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    (ν : Measure H)
    [Countable Γ] [SMulInvariantMeasure Γ H ν]
    [MeasurableConstSMul Γ H]
    (μ : Measure (Quotient (MulAction.orbitRel Γ H)))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain Γ H ν]
    (hBHC_covolume : IsArithmetic H Γ → covolume Γ H ν ≠ ⊤)
    (hArithmetic : IsArithmetic H Γ) :
    IsFiniteMeasure (μ.map (doubleQuotientMap Γ K)) := by
  obtain ⟨F, hF⟩ :=
    (inferInstance : HasFundamentalDomain Γ H ν).ExistsIsFundamentalDomain
  have hFfinite : ν F < ⊤ := by
    rw [← hF.covolume_eq_volume ν]
    exact (hBHC_covolume hArithmetic).lt_top
  letI : Fact (ν F < ⊤) := ⟨hFfinite⟩
  have hμ : IsFiniteMeasure μ := by
    rw [hF.projection_respects_measure (μ := μ)]
    infer_instance
  letI := hμ
  exact μ.isFiniteMeasure_map (doubleQuotientMap Γ K)

#print axioms CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient.doubleQuotientMap_mk
#print axioms CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient.doubleQuotientMap_surjective
#print axioms CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient.doubleQuotientMap_continuous
#print axioms CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient.arithmetic_doubleQuotient_isFiniteMeasure

end CliffAuto.Arithmeticity.FiniteVolumeDoubleQuotient
