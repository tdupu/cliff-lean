import CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaGroup
import CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf
import CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso

/-!
# Chosen Hopf points as matrix-form Spin group-scheme points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this combines
the group-valued Hopf-spectrum point comparison, the terminal-base
equivalence, and the chosen Hopf-to-matrix group-scheme isomorphism.
The result is a natural comparison on all affine `ℤ`-algebra tests.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixGroupPresheaf

open TauCeti SpinMuTwoGeneralHopfPresentation
open SpinMuTwoGeneralHopfGroupPresheaf
open SpinMuTwoGeneralChosenGroupIso SpinMuTwoGeneralFunctor
open SpinMuTwoTerminalBaseYonedaGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- Chosen Hopf convolution points naturally agree as groups with the
matrix-form Spin group's points on the underlying affine schemes. -/
noncomputable def chosenHopfMatrixGroupPresheafIso :
    HopfAlgebra.pointsGroupPresheaf (spinHopfObjQ M).unop ≅
      (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op ⋙
        (E.functor.op ⋙
          (yonedaGrp (C := Scheme)).obj (spinGrpQ M)) := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  exact (hopfGroupPointsPresheafIso (spinHopfObjQ M).unop) ≪≫
    (Functor.isoWhiskerLeft (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op
      (terminalBaseYonedaGroupIso (F.obj (spinHopfObjQ M)))) ≪≫
    (Functor.isoWhiskerLeft (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op
      (Functor.isoWhiskerLeft E.functor.op
        ((yonedaGrp (C := Scheme)).mapIso (chosenHopfToSpinGrpQIso M))))

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixGroupPresheaf.chosenHopfMatrixGroupPresheafIso

end CliffAuto.Representability.SpinMuTwoGeneralChosenMatrixGroupPresheaf
