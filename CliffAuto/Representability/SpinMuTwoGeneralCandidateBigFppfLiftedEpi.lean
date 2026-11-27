import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfCover
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.RegularEpi

/-!
# The scalar candidate projection after lifting the sheaf universe

For `thm:short-exact-sequence` (auto-tex L3594–L3614), Mathlib's
large type-valued sheaf category carries regular epimorphisms. We
show directly that the represented scalar candidate projection is
locally surjective there, so it is an effective epimorphism.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateBigFppfCover

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

private noncomputable abbrev projectionQ :
    Spec (CommRingCat.of (SpinCoordQ M)) ⟶
      Spec (CommRingCat.of (CoinvariantsQ M)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))

private noncomputable abbrev projectionSheaf :=
  (Scheme.fppfTopology).uliftYoneda.{1}.map (projectionQ M)

/-- The lifted represented projection is locally surjective on the
big fppf site. -/
theorem projection_locallySurjective :
    Sheaf.IsLocallySurjective (projectionSheaf M) := by
  let π := projectionQ M
  have hcover : Sieve.generate (Presieve.singleton π) ∈
      Scheme.fppfTopology (Spec (CommRingCat.of (CoinvariantsQ M))) :=
    Precoverage.generate_mem_toGrothendieck (projectionQ_bigFppfCover M)
  constructor
  intro U s
  rcases s with ⟨s⟩
  change (Presheaf.imageSieve
    ((Scheme.fppfTopology).uliftYoneda.{1}.map π).hom (ULift.up s)) ∈
      Scheme.fppfTopology U
  refine Scheme.fppfTopology.superset_covering ?_
    (Scheme.fppfTopology.pullback_stable (s : U ⟶ _) hcover)
  intro V g hg
  change (Sieve.generate (Presieve.singleton π)).arrows (g ≫ s) at hg
  obtain ⟨Z, h, k, hk, heq⟩ := hg
  cases hk
  refine ⟨ULift.up h, ?_⟩
  change ULift.up (h ≫ π) = ULift.up (g ≫ s)
  exact congrArg ULift.up heq

/-- The lifted represented projection is epi in big-fppf sheaves. -/
theorem projection_epi : Epi (projectionSheaf M) := by
  letI : Sheaf.IsLocallySurjective (projectionSheaf M) :=
    projection_locallySurjective M
  infer_instance

/-- The lifted represented projection is an effective epi in the
large type-valued big-fppf sheaf category. -/
theorem projection_effectiveEpi : EffectiveEpi (projectionSheaf M) := by
  letI : Epi (projectionSheaf M) := projection_epi M
  letI : IsRegularEpi (projectionSheaf M) :=
    IsRegularEpiCategory.regularEpiOfEpi (projectionSheaf M)
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi.projection_locallySurjective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi.projection_epi
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi.projection_effectiveEpi

end CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfLiftedEpi
