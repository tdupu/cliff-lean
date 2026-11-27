import CliffAuto.Representability.SpinMuTwoHopfGroupPresheafMap
import CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup
import CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixAffineGroup
import CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaMap
import CliffAuto.Representability.SpinMuTwoScalarAffineGroupSquare
import CliffAuto.Representability.SpinMuTwoChosenScalarGroupPresheafSquare

/-!
# The chosen Hopf scalar map on affine Spin points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), compare the
chosen Hopf-coordinate scalar subgroup map with the original
roots-of-unity inclusion into matrix-form Spin points on the affine
fppf site. This is the remaining square needed to transfer the checked
Hopf-coordinate kernel theorem to finite-free forms.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoChosenScalarAffineGroupSquare

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoChosenRootAffineGroup
open SpinMuTwoGeneralChosenMatrixAffineGroup
open SpinMuTwoGeneralFunctor SpinMuTwoFunctor
open SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoGeneralChosenMatrixGroupPresheaf
open SpinMuTwoChosenScalarGroupPresheafSquare
open SpinMuTwoRootGroupYoneda SpinMuTwoGeneralMatrixGroupYoneda
open SpinMuTwoScalarAffineGroupSquare

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- On affine algebra points, the chosen Hopf scalar map becomes the
matrix-form scalar roots-of-unity inclusion under the checked natural
group comparisons. -/
theorem chosenHopfScalarAffineGroupSquare :
    Functor.whiskerLeft (unopUnop (CommAlgCat ℤ))
        (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)) ≫
        (chosenHopfMatrixAffineGroupIso M).hom =
      chosenHopfRootAffineGroupIso.hom ≫
        Functor.whiskerLeft ringOfAffineSite (scalarNatCF (CFq M)) := by
  let pmap := Functor.whiskerLeft (unopUnop (CommAlgCat ℤ))
    (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M))
  let smap := Functor.whiskerLeft affineTestScheme
    ((yonedaGrp (C := Scheme)).map (scalarGrpHomQ M))
  let aS := (chosenHopfMatrixGroupPresheafIso M).hom
  let aR := chosenHopfRootGroupPresheafIso.hom
  let bS := (matrixSpinAffineGroupPresheafIso M).hom
  let bR := rootAffineGroupPresheafIso.hom
  let c := Functor.whiskerLeft ringOfAffineSite (scalarNatCF (CFq M))
  have h1 : pmap ≫ aS = aR ≫ smap :=
    chosenHopfScalarGroupPresheafSquare M
  have h2 : smap ≫ bS = bR ≫ c := scalarAffineGroupSquare M
  change pmap ≫ aS ≫ bS = aR ≫ bR ≫ c
  calc
    pmap ≫ aS ≫ bS = (pmap ≫ aS) ≫ bS := (Category.assoc _ _ _).symm
    _ = (aR ≫ smap) ≫ bS := congrArg (fun z => z ≫ bS) h1
    _ = aR ≫ smap ≫ bS := Category.assoc _ _ _
    _ = aR ≫ bR ≫ c := congrArg (fun z => aR ≫ z) h2

#print axioms CliffAuto.Representability.SpinMuTwoChosenScalarAffineGroupSquare.chosenHopfScalarAffineGroupSquare

end CliffAuto.Representability.SpinMuTwoChosenScalarAffineGroupSquare
