import CliffAuto.Representability.SpinMuTwoGeneralCandidateCosetIso
import CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient

/-!
# Comparing normal and homogeneous scalar quotient presheaves

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this identifies
the underlying type presheaf of the normal quotient group with the
homogeneous scalar-coset presheaf for every integral matrix form `CFq M`.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralNormalCoset

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealCentralPoints
open SpinMuTwoGeneralFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev I := scalarIdealQ M

theorem pointwiseQuotientUnderlying_eq_cosets :
    TauCeti.CommHopfAlgCat.pointwiseQuotientPresheaf (H M) (I M)
        (scalarIdealQ_isNormal M) ⋙ GrpCat.uliftFunctor.{1, 0} ⋙
        forget GrpCat.{1} =
      CommHopfAlgCat.homogeneousQuotientPresheaf (H M) (I M) := by
  rfl

/-- For the normal scalar ideal, the underlying sheaf of the fppf group
quotient is the homogeneous quotient sheaf of scalar cosets. -/
theorem fppfQuotientUnderlying_eq_cosets :
    (scalarFppfQuotientQ M).X =
      CommHopfAlgCat.fppfHomogeneousQuotient (H M) (I M) := by
  rw [TauCeti.CommHopfAlgCat.fppfQuotientSheaf_X_eq,
    TauCeti.CommHopfAlgCat.pointwiseQuotientPresheafGrp_X_eq,
    pointwiseQuotientUnderlying_eq_cosets]
  rfl

/-- The abstract fppf group quotient has the affine coinvariant
candidate as its underlying represented sheaf. -/
noncomputable def groupQuotientCandidateIso :
    (scalarFppfQuotientQ M).X ≅ SpinMuTwoGeneralCandidateSheaf.candidateSheaf M :=
  eqToIso (fppfQuotientUnderlying_eq_cosets M) ≪≫
    SpinMuTwoGeneralCandidateCosetIso.quotientCandidateIso M

/-- Transport the normal scalar quotient's group law to the affine
coinvariant candidate as a group object in affine fppf sheaves. -/
noncomputable def candidateSheafGrpObj :
    GrpObj (SpinMuTwoGeneralCandidateSheaf.candidateSheaf M) := by
  letI : GrpObj (scalarFppfQuotientQ M).X := (scalarFppfQuotientQ M).grp
  exact GrpObj.ofIso (groupQuotientCandidateIso M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralNormalCoset.pointwiseQuotientUnderlying_eq_cosets
#print axioms CliffAuto.Representability.SpinMuTwoGeneralNormalCoset.fppfQuotientUnderlying_eq_cosets
#print axioms CliffAuto.Representability.SpinMuTwoGeneralNormalCoset.groupQuotientCandidateIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralNormalCoset.candidateSheafGrpObj

end CliffAuto.Representability.SpinMuTwoGeneralNormalCoset
