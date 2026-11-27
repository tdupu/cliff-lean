import CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare
import CliffAuto.Representability.SpinMuTwoRootGroupYoneda
import CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaGroup
import CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf

/-!
# Chosen Hopf `μ₂` points and roots of unity

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
Hopf-coordinate scalar `μ₂` point group is identified naturally with
the original roots-of-unity group on affine test schemes.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoGeneralHopfGroupPresheaf
open SpinMuTwoTerminalBaseYonedaGroup
open SpinMuTwoGeneralChosenScalarSquare
open SpinMuTwoRootGroupYoneda
open SpinMuTwoGeneralMatrixGroupYoneda SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoFunctor SpinMuTwoGroupMap

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- Chosen Hopf `μ₂` points agree with the Yoneda group points of the
original scalar group scheme on the underlying affine schemes. -/
noncomputable def chosenHopfRootGroupPresheafIso :
    HopfAlgebra.pointsGroupPresheaf muTwoHopfObj.unop ≅
      (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op ⋙
        (E.functor.op ⋙
          (yonedaGrp (C := Scheme)).obj muTwoGrp) := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  exact (hopfGroupPointsPresheafIso muTwoHopfObj.unop) ≪≫
    (Functor.isoWhiskerLeft (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op
      (terminalBaseYonedaGroupIso (F.obj muTwoHopfObj))) ≪≫
    (Functor.isoWhiskerLeft (AlgebraicGeometry.algSpec (CommRingCat.of ℤ)).op
      (Functor.isoWhiskerLeft E.functor.op
        ((yonedaGrp (C := Scheme)).mapIso chosenHopfMuTwoToMuTwoGrpIso)))

/-- Chosen Hopf `μ₂` points agree naturally as groups with roots of
unity on every affine `ℤ`-algebra test. -/
noncomputable def chosenHopfRootAffineGroupIso :
    HopfAlgebra.pointsGroupPresheaf muTwoHopfObj.unop ≅
      ringOfAffineSite ⋙ rootsFunctor :=
  chosenHopfRootGroupPresheafIso ≪≫ rootAffineGroupPresheafIso

#print axioms CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup.chosenHopfRootGroupPresheafIso
#print axioms CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup.chosenHopfRootAffineGroupIso

end CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup
