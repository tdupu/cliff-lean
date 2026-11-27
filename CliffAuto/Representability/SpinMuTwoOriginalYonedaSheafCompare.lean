import CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafGroup
import CliffAuto.Representability.SpinMuTwoCandidateYonedaGroup

/-!
# Carrier comparison for the original Spin Hopf sheaf group

For the chosen matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), identify the underlying affine
Yoneda presheaf and sheaf of the sheafified original Hopf
group object. The group-law comparison is a separate step.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafCompare

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoOriginalYonedaSheafGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)
private noncomputable abbrev G := CommHopfAlgCat.grpObj (H M)
private noncomputable abbrev P :=
  TauCeti.CommHopfAlgCat.groupFunctorGrp
    (yonedaGrpObj (G M) ⋙ GrpCat.uliftFunctor.{1, 0})

/-- The original Hopf group object's universe-lifted Yoneda
presheaf has the same carrier as the affine Yoneda sheaf. -/
theorem originalSpinPresheafCarrier_eq :
    (P M).X = ((J.uliftYoneda.{1}).obj (G M)).obj := by
  rfl

/-- Sheafifying the original Hopf group's affine Yoneda
presheaf gives the same underlying affine Yoneda sheaf. -/
noncomputable def originalSpinSheafCarrierIso :
    (S.mapGrp.obj (P M)).X ≅ (J.uliftYoneda.{1}).obj (G M) :=
  eqToIso (congrArg S.obj (originalSpinPresheafCarrier_eq M)) ≪≫
    (sheafificationIso ((J.uliftYoneda.{1}).obj (G M))).symm

#print axioms CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafCompare.originalSpinPresheafCarrier_eq
#print axioms CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafCompare.originalSpinSheafCarrierIso

end CliffAuto.Representability.SpinMuTwoOriginalYonedaSheafCompare
