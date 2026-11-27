import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi
import CliffAuto.Representability.SpinMuTwoGeneralCanonicalPullback
import Mathlib.CategoryTheory.Sites.PreservesLimits

/-!
# The scalar action coequalizer on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), we work in
the universe-lifted type-valued sheaf category where Mathlib's
regular-epi theorem applies. The scalar action is the kernel pair of
the candidate projection, and the candidate is its coequalizer as a
big-fppf sheaf of types. The group-object and finite-free comparisons
remain separate.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedCoequalizer

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

private noncomputable abbrev projectionQ :
    Spec (CommRingCat.of (SpinCoordQ M)) ⟶
      Spec (CommRingCat.of (CoinvariantsQ M)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))

private noncomputable abbrev actionSourceSheaf :=
  (Scheme.fppfTopology).uliftYoneda.{1}.map
    (Spec.map (CommRingCat.ofHom (actionSourceQ M)))

private noncomputable abbrev actionTargetSheaf :=
  (Scheme.fppfTopology).uliftYoneda.{1}.map
    (Spec.map (CommRingCat.ofHom (actionTargetQ M)))

private noncomputable abbrev projectionSheaf :=
  (Scheme.fppfTopology).uliftYoneda.{1}.map (projectionQ M)

/-- The scalar action is the kernel pair of the lifted represented
candidate projection. -/
theorem scalarAction_bigFppf_isPullback :
    IsPullback (actionSourceSheaf M) (actionTargetSheaf M)
      (projectionSheaf M) (projectionSheaf M) := by
  exact (SpinMuTwoGeneralCanonicalPullback.scalarAction_isPullback M).map
    (Scheme.fppfTopology).uliftYoneda.{1}

/-- The lifted represented candidate is the coequalizer of its
scalar action relation in big-fppf sheaves of types. -/
noncomputable def projection_bigFppf_isCoequalizer :
    IsColimit (Cofork.ofπ (projectionSheaf M)
      (scalarAction_bigFppf_isPullback M).w) := by
  letI : EffectiveEpi (projectionSheaf M) :=
    SpinMuTwoGeneralCandidateBigFppfLiftedEpi.projection_effectiveEpi M
  exact isColimitCoforkOfEffectiveEpi (projectionSheaf M)
    (PullbackCone.mk (actionSourceSheaf M) (actionTargetSheaf M)
      (scalarAction_bigFppf_isPullback M).w)
    (scalarAction_bigFppf_isPullback M).isLimit

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedCoequalizer.scalarAction_bigFppf_isPullback
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedCoequalizer.projection_bigFppf_isCoequalizer

end CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedCoequalizer
