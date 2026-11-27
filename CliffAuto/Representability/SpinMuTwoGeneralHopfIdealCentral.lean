import CliffAuto.Representability.SpinMuTwoGeneralRelativeCentral
import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central

/-!
# Hopf-spectrum scalar map for arbitrary integral matrix forms

The chosen scalar Hopf-coordinate map is compared to the checked
relative scalar inclusion on all affine test schemes.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentral

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealPoints SpinMuTwoGeneralRelative
open SpinMuTwoGeneralRelativeCentral SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The spectrum of the scalar Hopf-coordinate map is the transported
relative scalar inclusion. -/
theorem scalarHopfQ_hopfSpec_map :
    F.map (scalarHopfQ M).op =
      muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv := by
  exact (AlgebraicGeometry.hopfSpec.fullyFaithful
    (R := CommRingCat.of ℤ)).map_preimage _

/-- On each affine test scheme the scalar Hopf point map is
postcomposition with its relative Hopf spectrum. -/
theorem scalarHopfQ_point_map (A : CommAlgCat ℤ)
    (ζ : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A) :
    AlgebraicGeometry.Spec.mapMulEquiv
        (((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)).app A) ζ) =
      AlgebraicGeometry.Spec.mapMulEquiv ζ ≫
        (F.map (scalarHopfQ M).op).hom.hom := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  exact TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain A (scalarHopfQ M).hom ζ

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentral.scalarHopfQ_hopfSpec_map
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentral.scalarHopfQ_point_map

end CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentral
