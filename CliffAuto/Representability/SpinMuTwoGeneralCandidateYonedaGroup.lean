import CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaSheaf
import CliffAuto.Representability.SpinMuTwoGeneralCandidateGroupProjection

/-!
# Group structure on the affine Yoneda model of generic Spin

For every integral matrix form in `thm:short-exact-sequence`
(auto-tex L3594–L3614), transport the generic Spin fppf-point
group law across the checked affine Yoneda carrier comparison.
The identification of this transported group law with the
original Spin Hopf group law is a separate obligation.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaGroup

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralCandidateYonedaSheaf

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ

/-- The affine Yoneda sheaf of generic Spin coordinates, with its
group law transported from the checked fppf-point group object. -/
noncomputable def spinYonedaGroupSheaf :
    Grp (Sheaf J (Type 1)) := by
  let e := spinFppfYonedaIso M
  letI : GrpObj (CommHopfAlgCat.pointsFppfGroupObject (H M)).X :=
    (CommHopfAlgCat.pointsFppfGroupObject (H M)).grp
  letI : GrpObj ((J.uliftYoneda.{1}).obj (op (CommAlgCat.of ℤ (H M)))) :=
    GrpObj.ofIso e
  exact Grp.mk ((J.uliftYoneda.{1}).obj (op (CommAlgCat.of ℤ (H M))))

/-- The affine Yoneda group sheaf and the generic Spin fppf-point
group object are isomorphic by the explicit carrier comparison. -/
noncomputable def spinYonedaGroupIso :
    CommHopfAlgCat.pointsFppfGroupObject (H M) ≅
      spinYonedaGroupSheaf M := by
  let e := spinFppfYonedaIso M
  letI : GrpObj (CommHopfAlgCat.pointsFppfGroupObject (H M)).X :=
    (CommHopfAlgCat.pointsFppfGroupObject (H M)).grp
  letI : MonObj (CommHopfAlgCat.pointsFppfGroupObject (H M)).X :=
    (CommHopfAlgCat.pointsFppfGroupObject (H M)).grp.toMonObj
  letI : GrpObj ((J.uliftYoneda.{1}).obj (op (CommAlgCat.of ℤ (H M)))) :=
    GrpObj.ofIso e
  letI : MonObj ((J.uliftYoneda.{1}).obj (op (CommAlgCat.of ℤ (H M)))) :=
    MonObj.ofIso e
  letI : IsMonHom e.hom := isMonHom_ofIso e
  change Grp.mk (CommHopfAlgCat.pointsFppfGroupObject (H M)).X ≅
    Grp.mk ((J.uliftYoneda.{1}).obj (op (CommAlgCat.of ℤ (H M))))
  exact Grp.mkIso' e

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaGroup.spinYonedaGroupSheaf
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaGroup.spinYonedaGroupIso

end CliffAuto.Representability.SpinMuTwoGeneralCandidateYonedaGroup
