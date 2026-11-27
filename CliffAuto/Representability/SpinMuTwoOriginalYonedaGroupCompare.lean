import CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafCompare
import CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection

/-!
# Comparing original and transported Spin affine-fppf group laws

For the chosen matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare the sheafified original
Hopf group-point isomorphism with the previously transported
Spin affine Yoneda group structure. This is the remaining
group-law bridge before certifying the Hopf coordinate map.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoOriginalYonedaGroupCompare

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoOriginalYonedaPoints
open SpinMuTwoOriginalYonedaGroup
open SpinMuTwoOriginalYonedaSheafGroup
open SpinMuTwoOriginalYonedaSheafCompare
open SpinMuTwoCandidateYonedaSheaf
open SpinMuTwoCandidateProjectionPoints
open SpinMuTwoCandidateYonedaPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev P (M : Matrix (Fin m) (Fin m) ℤ) :=
  TauCeti.CommHopfAlgCat.groupFunctorGrp
    (yonedaGrpObj (CommHopfAlgCat.grpObj (spinHopfObj M).unop) ⋙
      GrpCat.uliftFunctor.{1, 0})

/-- Before sheafification, the original Hopf group point map
followed by the chosen Spin Yoneda map is the identity on
the underlying represented presheaf. -/
theorem originalSpinPresheaf_comp_yoneda :
    (TauCeti.CommHopfAlgCat.groupFunctorGrpIso
      (originalSpinLiftedGroupPresheafIso M)).hom.hom.hom ≫
      eqToHom (pointsPresheafGrp_X_eq_pointsPresheaf M) ≫
        (spinPointsYonedaIso M).hom =
      eqToHom (originalSpinPresheafCarrier_eq M) := by
  ext A x
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoOriginalYonedaGroupCompare.originalSpinPresheaf_comp_yoneda

end CliffAuto.Representability.SpinMuTwoOriginalYonedaGroupCompare
