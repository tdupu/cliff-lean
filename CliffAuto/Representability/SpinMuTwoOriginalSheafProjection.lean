import CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafLaw
import CliffAuto.Representability.SpinMuTwoCandidateYonedaProjection

/-!
# The scalar quotient projection from the original Spin Hopf group sheaf

For the chosen matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), compose the original Spin Hopf group's
affine-fppf Yoneda comparison with the represented scalar quotient
projection. Its underlying sheaf map is induced by the classified
coinvariant coordinate inclusion.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoOriginalSheafProjection

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoOriginalYonedaSheafGroup SpinMuTwoOriginalYonedaSheafCompare
open SpinMuTwoOriginalYonedaSheafLaw SpinMuTwoCandidateYonedaGroup
open SpinMuTwoCandidateYonedaProjection SpinMuTwoCandidateSheaf
open SpinMuTwoCandidateGroupProjection SpinMuTwoCandidateYonedaSheaf

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- The original chosen Spin Hopf group sheaf maps as a group to
the represented scalar quotient group sheaf. -/
noncomputable def originalGroupProjection :
    S.mapGrp.obj
        (TauCeti.CommHopfAlgCat.groupFunctorGrp
          (yonedaGrpObj (CommHopfAlgCat.grpObj (H M)) ⋙
            GrpCat.uliftFunctor.{1, 0})) ⟶
      candidateGroupSheaf M :=
  (originalSpinFppfGroupIso M).hom ≫
    (spinYonedaGroupIso M).hom ≫ groupProjection M

set_option backward.isDefEq.respectTransparency false in
/-- The underlying original-Spin quotient map is the affine
Yoneda map of the scalar coinvariant coordinate inclusion. -/
theorem originalGroupProjection_eq_yoneda :
    (originalGroupProjection M).hom.hom =
      (originalSpinSheafCarrierIso M).hom ≫
        (J.uliftYoneda.{1}).map (affineProjection M) := by
  change (originalSpinFppfGroupIso M).hom.hom.hom ≫
      (spinFppfYonedaIso M).hom ≫ (groupProjection M).hom.hom =
    (originalSpinSheafCarrierIso M).hom ≫
      (J.uliftYoneda.{1}).map (affineProjection M)
  rw [← Category.assoc, originalSpinFppfGroupIso_comp_yoneda,
    groupProjection_eq_yoneda]

#print axioms CliffAuto.Representability.SpinMuTwoOriginalSheafProjection.originalGroupProjection
#print axioms CliffAuto.Representability.SpinMuTwoOriginalSheafProjection.originalGroupProjection_eq_yoneda

end CliffAuto.Representability.SpinMuTwoOriginalSheafProjection
