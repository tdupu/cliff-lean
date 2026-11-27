import CliffAuto.Representability.ExNormOneYoneda
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Rational norm-one group schemes

For `L8290-example` (auto tex lines 7991–7996), the rational coordinate
algebra represents a group-valued functor. This file equips its opposite
algebra object with the induced group-object structure, preparatory to
lifting rational rescaling to an isomorphism of group schemes.
-/

namespace CliffAuto.Representability.ExNormOneQGroup

open CategoryTheory Opposite AlgebraicGeometry
open CliffAuto.Representability.ExNormOneQCoord
open CliffAuto.Representability.ExNormOneRationalFunctor

/-- The rational point functor, viewed on the double-opposite category. -/
noncomputable def rationalPointFunctor (n : ℚ) :
    (CommAlgCat ℚ)ᵒᵖᵒᵖ ⥤ GrpCat :=
  unopUnop (CommAlgCat ℚ) ⋙ pointFunctor.{0} n

/-- The rational coordinate ring represents that functor after passing to
the double-opposite category. -/
noncomputable def rationalYonedaIso (n : ℚ) :
    yoneda.obj (op (coordObj n)) ≅
      unopUnop (CommAlgCat ℚ) ⋙ coyoneda.obj (op (coordObj n)) :=
  NatIso.ofComponents
    (fun X => (opEquiv (unop X) (op (coordObj n))).toIso)
    (by intro X Y f; rfl)

/-- The rational coordinate ring represents that functor after passing to
the double-opposite category. -/
noncomputable def rationalPointIso (n : ℚ) :
    yoneda.obj (op (coordObj n)) ≅
      rationalPointFunctor n ⋙ forget GrpCat :=
  rationalYonedaIso n ≪≫
    Functor.isoWhiskerLeft (unopUnop (CommAlgCat ℚ)) (ExNormOneQCoord.pointIso n)

/-- The rational coordinate algebra represents the underlying point functor. -/
noncomputable def rationalRepresentableBy (n : ℚ) :
    (rationalPointFunctor n ⋙ forget GrpCat).RepresentableBy (op (coordObj n)) :=
  Functor.representableByEquiv.symm (rationalPointIso n)

/-- The group object on the opposite rational coordinate algebra induced by
its group-valued point functor. -/
@[instance_reducible]
noncomputable def rationalCoordGrpObj (n : ℚ) : GrpObj (op (coordObj n)) :=
  GrpObj.ofRepresentableBy (op (coordObj n))
    (rationalPointFunctor n) (rationalRepresentableBy n)

/-- The opposite coordinate algebra as a group object. -/
noncomputable def rationalCoordGrp (n : ℚ) : Grp ((CommAlgCat ℚ)ᵒᵖ) :=
  letI := rationalCoordGrpObj n
  Grp.mk (op (coordObj n))

/-- Rational rescaling is an isomorphism of the group objects represented
by the rational coordinate algebras. -/
noncomputable def rationalCoordGrpIso (n a : ℚ) (ha : a ≠ 0) :
    rationalCoordGrp (n * a ^ 2) ≅ rationalCoordGrp n := by
  letI := rationalCoordGrpObj (n * a ^ 2)
  letI := rationalCoordGrpObj n
  exact (yonedaGrpFullyFaithful (C := (CommAlgCat ℚ)ᵒᵖ)).preimageIso
    ((yonedaGrpObjIsoOfRepresentableBy (op (coordObj (n * a ^ 2)))
        (rationalPointFunctor (n * a ^ 2)) (rationalRepresentableBy (n * a ^ 2))) ≪≫
      Functor.isoWhiskerLeft (unopUnop (CommAlgCat ℚ)) (rescaleNatIso n a ha) ≪≫
      (yonedaGrpObjIsoOfRepresentableBy (op (coordObj n))
        (rationalPointFunctor n) (rationalRepresentableBy n)).symm)

noncomputable local instance : (algSpec (CommRingCat.of ℚ)).Monoidal :=
  braidedAlgSpec.toMonoidal

/-- The induced isomorphism of group schemes over `Spec ℚ`. -/
noncomputable def rationalGroupSchemeIso (n a : ℚ) (ha : a ≠ 0) :
    ((algSpec (CommRingCat.of ℚ)).mapGrp).obj (rationalCoordGrp (n * a ^ 2)) ≅
      ((algSpec (CommRingCat.of ℚ)).mapGrp).obj (rationalCoordGrp n) :=
  ((algSpec (CommRingCat.of ℚ)).mapGrp).mapIso (rationalCoordGrpIso n a ha)

#print axioms rationalPointFunctor
#print axioms rationalYonedaIso
#print axioms rationalPointIso
#print axioms rationalRepresentableBy
#print axioms rationalCoordGrpObj
#print axioms rationalCoordGrp
#print axioms rationalCoordGrpIso
#print axioms rationalGroupSchemeIso

end CliffAuto.Representability.ExNormOneQGroup
