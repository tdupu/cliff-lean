import CliffAuto.Representability.SpinMuTwoCandidateCosetIso
import CliffAuto.Representability.SpinMuTwoFppfQuotient

/-!
# Comparing normal and homogeneous scalar quotient presheaves

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this identifies
the underlying type presheaf of the normal quotient group with the
homogeneous scalar-coset presheaf for the chosen matrix-form `Q`.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoNormalCoset

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints
open SpinMuTwoFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev I := scalarIdeal M

theorem pointwiseQuotientUnderlying_eq_cosets :
    TauCeti.CommHopfAlgCat.pointwiseQuotientPresheaf (H M) (I M)
        (scalarIdeal_isNormal M) ⋙ GrpCat.uliftFunctor.{1, 0} ⋙
        forget GrpCat.{1} =
      CommHopfAlgCat.homogeneousQuotientPresheaf (H M) (I M) := by
  rfl

/-- For the normal scalar ideal, the underlying sheaf of the fppf group
quotient is the homogeneous quotient sheaf of scalar cosets. -/
theorem fppfQuotientUnderlying_eq_cosets :
    (scalarFppfQuotient M).X =
      CommHopfAlgCat.fppfHomogeneousQuotient (H M) (I M) := by
  rw [TauCeti.CommHopfAlgCat.fppfQuotientSheaf_X_eq,
    TauCeti.CommHopfAlgCat.pointwiseQuotientPresheafGrp_X_eq,
    pointwiseQuotientUnderlying_eq_cosets]
  rfl

/-- The abstract fppf group quotient has the affine coinvariant
candidate as its underlying represented sheaf. -/
noncomputable def groupQuotientCandidateIso :
    (scalarFppfQuotient M).X ≅ SpinMuTwoCandidateSheaf.candidateSheaf M :=
  eqToIso (fppfQuotientUnderlying_eq_cosets M) ≪≫
    SpinMuTwoCandidateCosetIso.quotientCandidateIso M

/-- Transport the normal scalar quotient's group law to the affine
coinvariant candidate as a group object in affine fppf sheaves. -/
noncomputable def candidateSheafGrpObj :
    GrpObj (SpinMuTwoCandidateSheaf.candidateSheaf M) := by
  letI : GrpObj (scalarFppfQuotient M).X := (scalarFppfQuotient M).grp
  exact GrpObj.ofIso (groupQuotientCandidateIso M)

#print axioms CliffAuto.Representability.SpinMuTwoNormalCoset.pointwiseQuotientUnderlying_eq_cosets
#print axioms CliffAuto.Representability.SpinMuTwoNormalCoset.fppfQuotientUnderlying_eq_cosets
#print axioms CliffAuto.Representability.SpinMuTwoNormalCoset.groupQuotientCandidateIso
#print axioms CliffAuto.Representability.SpinMuTwoNormalCoset.candidateSheafGrpObj

end CliffAuto.Representability.SpinMuTwoNormalCoset
