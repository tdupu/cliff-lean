import CliffAuto.Representability.SpinMuTwoHopfGroupPresheafMap
import CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup
import CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixGroupPresheaf
import CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaMap
import CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare

/-!
# The chosen scalar Hopf map under group-valued Yoneda

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this
identifies the chosen Hopf-coordinate scalar point map with the
original matrix-form scalar group-scheme map after forgetting the
terminal base.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoChosenScalarGroupPresheafSquare

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoHopfGroupPresheafMap SpinMuTwoTerminalBaseYonedaMap
open SpinMuTwoChosenRootAffineGroup
open SpinMuTwoGeneralChosenMatrixGroupPresheaf
open SpinMuTwoGeneralChosenScalarSquare SpinMuTwoGeneralFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal
private noncomputable abbrev B :=
  (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op

/-- Under the natural Hopf-to-scheme comparisons, the chosen Hopf
scalar map is the matrix-form scalar group-scheme map. -/
theorem chosenHopfScalarGroupPresheafSquare :
    Functor.whiskerLeft (unopUnop (CommAlgCat ℤ))
        (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)) ≫
        (chosenHopfMatrixGroupPresheafIso M).hom =
      chosenHopfRootGroupPresheafIso.hom ≫
        Functor.whiskerLeft B
          (Functor.whiskerLeft E.functor.op
            ((yonedaGrp (C := Scheme)).map (scalarGrpHomQ M))) := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  let F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
  let f := F.map (scalarHopfQ M).op
  let pmap := Functor.whiskerLeft (unopUnop (CommAlgCat ℤ))
    (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M))
  let aS := (SpinMuTwoGeneralHopfGroupPresheaf.hopfGroupPointsPresheafIso
    (spinHopfObjQ M).unop).hom
  let aR := (SpinMuTwoGeneralHopfGroupPresheaf.hopfGroupPointsPresheafIso
    muTwoHopfObj.unop).hom
  let bS := Functor.whiskerLeft B
    (SpinMuTwoTerminalBaseYonedaGroup.terminalBaseYonedaGroupIso
      (F.obj (spinHopfObjQ M))).hom
  let bR := Functor.whiskerLeft B
    (SpinMuTwoTerminalBaseYonedaGroup.terminalBaseYonedaGroupIso
      (F.obj muTwoHopfObj)).hom
  let cS := Functor.whiskerLeft B
    (Functor.whiskerLeft E.functor.op
      ((yonedaGrp (C := Scheme)).map
        (SpinMuTwoGeneralChosenGroupIso.chosenHopfToSpinGrpQIso M).hom))
  let cR := Functor.whiskerLeft B
    (Functor.whiskerLeft E.functor.op
      ((yonedaGrp (C := Scheme)).map chosenHopfMuTwoToMuTwoGrpIso.hom))
  let fmap := Functor.whiskerLeft B
    ((yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).map f)
  let emap := Functor.whiskerLeft B
    (Functor.whiskerLeft E.functor.op
      ((yonedaGrp (C := Scheme)).map (E.functor.mapGrp.map f)))
  let smap := Functor.whiskerLeft B
    (Functor.whiskerLeft E.functor.op
      ((yonedaGrp (C := Scheme)).map (scalarGrpHomQ M)))
  have h1 : pmap ≫ aS = aR ≫ fmap :=
    hopfGroupPointsPresheafMap_square (scalarHopfQ M)
  have h2 : fmap ≫ bS = bR ≫ emap := by
    simpa only [Functor.whiskerLeft_comp] using
      congrArg (Functor.whiskerLeft B)
        (terminalBaseYonedaGroupIso_natural f)
  have hs := congrArg (fun g => (yonedaGrp (C := Scheme)).map g)
    (chosenScalarSquare M)
  have h3 : emap ≫ cS = cR ≫ smap := by
    simpa only [Functor.map_comp, Functor.whiskerLeft_comp] using
      congrArg (Functor.whiskerLeft B)
        (congrArg (Functor.whiskerLeft E.functor.op) hs)
  change pmap ≫ aS ≫ bS ≫ cS = aR ≫ bR ≫ cR ≫ smap
  calc
    pmap ≫ aS ≫ bS ≫ cS = aR ≫ fmap ≫ bS ≫ cS := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ bS ≫ cS) h1
    _ = aR ≫ bR ≫ emap ≫ cS := by
      simpa only [Category.assoc] using congrArg (fun z => aR ≫ z ≫ cS) h2
    _ = aR ≫ bR ≫ cR ≫ smap := by
      simpa only [Category.assoc] using congrArg (fun z => aR ≫ bR ≫ z) h3

#print axioms CliffAuto.Representability.SpinMuTwoChosenScalarGroupPresheafSquare.chosenHopfScalarGroupPresheafSquare

end CliffAuto.Representability.SpinMuTwoChosenScalarGroupPresheafSquare
