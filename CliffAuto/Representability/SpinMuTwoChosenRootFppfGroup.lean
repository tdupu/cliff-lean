import CliffAuto.Representability.SpinMuTwoChosenRootAffineGroup
import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap

/-!
# Chosen Hopf `μ₂` and the scalar group on the affine fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), sheafify
the natural chosen-Hopf/roots-of-unity group comparison. This gives
the scalar group sheaf identification required by the kernel transfer.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoChosenRootFppfGroup

open TauCeti SpinMuTwoHopfPresentation
open SpinMuTwoChosenRootAffineGroup
open SpinMuTwoFiniteFreeFppfScalarMap
open SpinMuTwoFiniteFreeFppfGroup SpinMuTwoFunctor

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- The chosen Hopf `μ₂` point group sheaf is the scalar
roots-of-unity group sheaf on the affine fppf site. -/
noncomputable def chosenHopfRootFppfGroupIso :
    CommHopfAlgCat.pointsFppfGroupObject muTwoHopfObj.unop ≅
      scalarFppfGroup := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.mapIso
    (CommHopfAlgCat.groupFunctorGrpIso
      (Functor.isoWhiskerRight chosenHopfRootAffineGroupIso
        GrpCat.uliftFunctor.{1, 0}))

#print axioms CliffAuto.Representability.SpinMuTwoChosenRootFppfGroup.chosenHopfRootFppfGroupIso

end CliffAuto.Representability.SpinMuTwoChosenRootFppfGroup
