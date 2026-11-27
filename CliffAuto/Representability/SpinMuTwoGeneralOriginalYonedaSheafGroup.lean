import CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaGroup
import TauCeti.Algebra.AlgebraicGroup.Fppf.GroupObject

/-!
# Sheafifying the original Spin Hopf group-valued Yoneda model

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), carry the checked group-valued
presheaf comparison through universe lift and affine-fppf
sheafification. The resulting group-object isomorphism is
the input for comparing the original and reflected affine
group laws.
-/

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGroup

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralOriginalYonedaGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- Lift the group-valued original-Spin Yoneda comparison to
the universe used by affine-fppf sheafification. -/
noncomputable def originalSpinLiftedGroupPresheafIso :
    (yonedaGrpObj (CommHopfAlgCat.grpObj (H M)) ⋙
        GrpCat.uliftFunctor.{1, 0}) ≅
      (HopfAlgebra.pointsGroupPresheaf (H M) ⋙
        GrpCat.uliftFunctor.{1, 0}) :=
  Functor.isoWhiskerRight (originalSpinGroupPresheafIso M)
    GrpCat.uliftFunctor.{1, 0}

/-- The original categorical group object and convolution-point
group object remain naturally isomorphic after sheafification. -/
noncomputable def originalSpinFppfGroupIso :
    S.mapGrp.obj
        (TauCeti.CommHopfAlgCat.groupFunctorGrp
          (yonedaGrpObj (CommHopfAlgCat.grpObj (H M)) ⋙
            GrpCat.uliftFunctor.{1, 0})) ≅
      CommHopfAlgCat.pointsFppfGroupObject (H M) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.mapIso
    (TauCeti.CommHopfAlgCat.groupFunctorGrpIso
      (originalSpinLiftedGroupPresheafIso M))

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGroup.originalSpinLiftedGroupPresheafIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGroup.originalSpinFppfGroupIso

end CliffAuto.Representability.SpinMuTwoGeneralOriginalYonedaSheafGroup
