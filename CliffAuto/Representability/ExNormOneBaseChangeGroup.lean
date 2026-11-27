import CliffAuto.Representability.ExNormOneBaseChangeGroupFunctor

/-!
# Group structure on rational scalar extension of the integral coordinates

For `L8290-example` (auto tex lines 7991–7996), the tensor-product
coordinate ring represents the integral norm-one group functor restricted
to `ℚ`-algebras. This equips its opposite algebra with the induced group
object structure.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeGroup

open CategoryTheory Opposite
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeGroupFunctor

noncomputable def basePointIso (n : ℤ) :
    coyoneda.obj (op (baseObj n)) ≅
      integralRestrictedFunctor n ⋙ forget GrpCat :=
  baseRationalPointIso n ≪≫ ExNormOneQCoord.pointIso (n : ℚ) ≪≫
    (Functor.isoWhiskerRight (integralRestrictedNatIso n) (forget GrpCat)).symm

noncomputable def baseDoubleFunctor (n : ℤ) :
    (CommAlgCat ℚ)ᵒᵖᵒᵖ ⥤ GrpCat :=
  unopUnop (CommAlgCat ℚ) ⋙ integralRestrictedFunctor n

noncomputable def baseYonedaIso (n : ℤ) :
    yoneda.obj (op (baseObj n)) ≅
      unopUnop (CommAlgCat ℚ) ⋙ coyoneda.obj (op (baseObj n)) :=
  NatIso.ofComponents
    (fun X => (opEquiv (unop X) (op (baseObj n))).toIso)
    (by intro X Y f; rfl)

noncomputable def baseDoublePointIso (n : ℤ) :
    yoneda.obj (op (baseObj n)) ≅
      baseDoubleFunctor n ⋙ forget GrpCat :=
  baseYonedaIso n ≪≫
    Functor.isoWhiskerLeft (unopUnop (CommAlgCat ℚ)) (basePointIso n)

noncomputable def baseRepresentableBy (n : ℤ) :
    (baseDoubleFunctor n ⋙ forget GrpCat).RepresentableBy (op (baseObj n)) :=
  Functor.representableByEquiv.symm (baseDoublePointIso n)

@[instance_reducible]
noncomputable def baseCoordGrpObj (n : ℤ) : GrpObj (op (baseObj n)) :=
  GrpObj.ofRepresentableBy (op (baseObj n))
    (baseDoubleFunctor n) (baseRepresentableBy n)

noncomputable def baseCoordGrp (n : ℤ) : Grp ((CommAlgCat ℚ)ᵒᵖ) :=
  letI := baseCoordGrpObj n
  Grp.mk (op (baseObj n))

/-- The tensor-product coordinate group object is isomorphic to the
rational coordinate group object. -/
noncomputable def baseRationalGrpIso (n : ℤ) :
    baseCoordGrp n ≅ ExNormOneQGroup.rationalCoordGrp (n : ℚ) := by
  letI := baseCoordGrpObj n
  letI := ExNormOneQGroup.rationalCoordGrpObj (n : ℚ)
  exact (yonedaGrpFullyFaithful (C := (CommAlgCat ℚ)ᵒᵖ)).preimageIso
    ((yonedaGrpObjIsoOfRepresentableBy (op (baseObj n))
        (baseDoubleFunctor n) (baseRepresentableBy n)) ≪≫
      Functor.isoWhiskerLeft (unopUnop (CommAlgCat ℚ))
        (integralRestrictedNatIso n) ≪≫
      (yonedaGrpObjIsoOfRepresentableBy
        (op (ExNormOneQCoord.coordObj (n : ℚ)))
        (ExNormOneQGroup.rationalPointFunctor (n : ℚ))
        (ExNormOneQGroup.rationalRepresentableBy (n : ℚ))).symm)

noncomputable local instance :
    (AlgebraicGeometry.algSpec (CommRingCat.of ℚ)).Monoidal :=
  AlgebraicGeometry.braidedAlgSpec.toMonoidal

/-- The group scheme represented by the tensor-product coordinate algebra
is isomorphic over `Spec ℚ` to the rational norm-one coordinate group scheme. -/
noncomputable def baseRationalGroupSchemeIso (n : ℤ) :
    ((AlgebraicGeometry.algSpec (CommRingCat.of ℚ)).mapGrp).obj (baseCoordGrp n) ≅
      ((AlgebraicGeometry.algSpec (CommRingCat.of ℚ)).mapGrp).obj
        (ExNormOneQGroup.rationalCoordGrp (n : ℚ)) :=
  ((AlgebraicGeometry.algSpec (CommRingCat.of ℚ)).mapGrp).mapIso
    (baseRationalGrpIso n)

#print axioms basePointIso
#print axioms baseDoubleFunctor
#print axioms baseYonedaIso
#print axioms baseDoublePointIso
#print axioms baseRepresentableBy
#print axioms baseCoordGrpObj
#print axioms baseCoordGrp
#print axioms baseRationalGrpIso
#print axioms baseRationalGroupSchemeIso

end CliffAuto.Representability.ExNormOneBaseChangeGroup
