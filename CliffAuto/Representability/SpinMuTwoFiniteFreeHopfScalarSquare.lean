import CliffAuto.Representability.SpinMuTwoChosenScalarFppfGroupSquare
import CliffAuto.Representability.SpinMuTwoFiniteFreeCandidateGroupProjection
import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarMap

/-!
# The finite-free scalar subgroup under chosen Hopf coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
original finite-free scalar `μ₂` inclusion becomes the chosen Hopf
coordinate scalar map after the checked affine-fppf group-sheaf
isomorphisms.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeHopfScalarSquare

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoGeneralHopfPresentation
open SpinMuTwoChosenRootFppfGroup
open SpinMuTwoGeneralChosenMatrixFppfGroup
open SpinMuTwoChosenScalarFppfGroupSquare
open SpinMuTwoFiniteFreeCandidateGroupProjection
open SpinMuTwoFiniteFreeFppfScalarMap
open SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoFiniteFreeFamily

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The original scalar group sheaf mapped to chosen Hopf Spin points
through the chosen Hopf `μ₂` group sheaf. -/
noncomputable def hopfScalarFromRoot
    (M : Matrix (Fin m) (Fin m) ℤ) :
    scalarFppfGroup ⟶
      CommHopfAlgCat.pointsFppfGroupObject (spinHopfObjQ M).unop :=
  chosenHopfRootFppfGroupIso.inv ≫
    CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M)

/-- The finite-free scalar subgroup square commutes with the
chosen-Hopf Spin group comparison on affine fppf group sheaves. -/
theorem finiteFreeHopfScalarSquare
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeScalarFppfGroupMap b q M hM ≫
        (finiteFreeSpinChosenHopfFppfIso b q M hM).hom =
      hopfScalarFromRoot M := by
  let eS := chosenHopfMatrixFppfGroupIso M
  let eR := chosenHopfRootFppfGroupIso
  have hs := chosenHopfScalarFppfGroupSquare M
  change CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M) ≫ eS.hom =
    eR.hom ≫ matrixScalarFppfGroupMap M at hs
  have hs' := congrArg (fun f => f ≫ eS.inv) hs
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hs'
  have hs'' := congrArg (fun f => eR.inv ≫ f) hs'
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hs''
  change finiteFreeScalarFppfGroupMap b q M hM ≫
      (finiteFreeSpinFppfGroupIso b q M hM).hom ≫ eS.inv =
    eR.inv ≫ CommHopfAlgCat.pointsFppfGroupObjectMap (scalarHopfQ M)
  rw [← Category.assoc, finiteFreeScalarFppfGroupMap_comp]
  exact hs''.symm

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeHopfScalarSquare.hopfScalarFromRoot
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeHopfScalarSquare.finiteFreeHopfScalarSquare

end CliffAuto.Representability.SpinMuTwoFiniteFreeHopfScalarSquare
