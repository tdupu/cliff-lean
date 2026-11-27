import CliffAuto.Representability.SpinMuTwoChosenScalarAffineGroupSquare
import CliffAuto.Representability.SpinMuTwoChosenRootFppfGroup
import CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixFppfGroup
import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap

/-!
# The scalar square in affine fppf group sheaves

For `thm:short-exact-sequence` (auto-tex L3594–L3614), sheafify
the checked chosen Hopf scalar square. The coordinate Hopf map's
fppf point morphism agrees with the matrix-form scalar subgroup map
under the checked group-sheaf isomorphisms.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoChosenScalarFppfGroupSquare

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoChosenRootFppfGroup
open SpinMuTwoGeneralChosenMatrixFppfGroup
open SpinMuTwoFiniteFreeFppfScalarMap
open SpinMuTwoChosenScalarAffineGroupSquare
open SpinMuTwoChosenRootAffineGroup
open SpinMuTwoGeneralChosenMatrixAffineGroup
open SpinMuTwoFiniteFreeFppfScalarSquare
open SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoGeneralFunctor SpinMuTwoFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- The chosen Hopf-coordinate scalar map and the original matrix-form
scalar map agree after affine-fppf sheafification. -/
theorem chosenHopfScalarFppfGroupSquare :
    CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) ≫
        (chosenHopfMatrixFppfGroupIso M).hom =
      chosenHopfRootFppfGroupIso.hom ≫ matrixScalarFppfGroupMap M := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  change S.mapGrp.map
      (CommHopfAlgCat.groupFunctorGrpMap
        (Functor.whiskerRight
          (Functor.whiskerLeft (unopUnop (CommAlgCat ℤ))
            (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)))
          GrpCat.uliftFunctor.{1, 0})) ≫
      S.mapGrp.map (CommHopfAlgCat.groupFunctorGrpMap
        (Functor.isoWhiskerRight (chosenHopfMatrixAffineGroupIso M)
          GrpCat.uliftFunctor.{1, 0}).hom) =
    S.mapGrp.map (CommHopfAlgCat.groupFunctorGrpMap
      (Functor.isoWhiskerRight chosenHopfRootAffineGroupIso
        GrpCat.uliftFunctor.{1, 0}).hom) ≫
      S.mapGrp.map (CommHopfAlgCat.groupFunctorGrpMap
        (matrixScalarAffinePresheafMap M))
  rw [← S.mapGrp.map_comp, ← S.mapGrp.map_comp]
  congr 1
  ext X p
  change ULift.up _ = ULift.up _
  congr 1
  exact congrArg (fun z => (z.app X).hom p.down)
    (chosenHopfScalarAffineGroupSquare M)

#print axioms CliffAuto.Representability.SpinMuTwoChosenScalarFppfGroupSquare.chosenHopfScalarFppfGroupSquare

end CliffAuto.Representability.SpinMuTwoChosenScalarFppfGroupSquare
