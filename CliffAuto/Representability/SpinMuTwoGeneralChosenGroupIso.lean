import CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation

/-!
# Chosen Hopf Spin group as the original matrix-form group scheme

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
Hopf-coordinate Spin group scheme over `Spec ℤ` is compared with the
original matrix-form Spin group scheme after forgetting the terminal
base. The comparison retains the group law, so it can be used to
transport group-valued affine-fppf points.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralRelative
open SpinMuTwoGeneralFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- The chosen Hopf Spin group, viewed as an absolute group scheme,
is isomorphic to the original matrix-form Spin group scheme. -/
noncomputable def chosenHopfToSpinGrpQIso :
    E.functor.mapGrp.obj (F.obj (spinHopfObjQ M)) ≅ spinGrpQ M := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  exact (E.functor.mapGrp).mapIso (spinHopfIsoQ M) ≪≫
    (E.mapGrp).counitIso.app (spinGrpQ M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso.chosenHopfToSpinGrpQIso

end CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso
