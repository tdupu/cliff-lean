import CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixAffineGroup
import CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda

/-!
# Chosen Hopf and matrix Spin groups on the affine fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the natural
group comparison on affine algebra points is sheafified to identify
the chosen Hopf-point group sheaf with the matrix-form Spin group sheaf.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixFppfGroup

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralChosenMatrixAffineGroup
open SpinMuTwoGeneralFunctor SpinMuTwoFiniteFreeFppfGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- Sheafification identifies the chosen Hopf Spin group with the
matrix-form Spin group on the affine fppf site. -/
noncomputable def chosenHopfMatrixFppfGroupIso :
    CommHopfAlgCat.pointsFppfGroupObject (spinHopfObjQ M).unop ≅
      S.mapGrp.obj
        (CommHopfAlgCat.groupFunctorGrp
          ((ringOfAffineSite ⋙ (CFq M).spinFunctor) ⋙
            GrpCat.uliftFunctor.{1, 0})) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.mapIso
    (CommHopfAlgCat.groupFunctorGrpIso
      (Functor.isoWhiskerRight (chosenHopfMatrixAffineGroupIso M)
        GrpCat.uliftFunctor.{1, 0}))

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixFppfGroup.chosenHopfMatrixFppfGroupIso

end CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixFppfGroup
