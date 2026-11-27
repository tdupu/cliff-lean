import CliffAuto.Representability.SpinMuTwoRelativeCentral
import CliffAuto.Representability.SpinMuTwoHopfIdealPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central

/-!
# Centrality of the scalar μ₂ Hopf ideal

For `thm:short-exact-sequence` (auto-tex L3594–L3614), compare the
surjective scalar Hopf map with the checked central inclusion on relative
scheme points. The ambient Hopf coordinates are chosen abstractly and the
form is the manuscript's matrix-form `Q` special case.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoHopfIdealCentral

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealPoints SpinMuTwoRelative SpinMuTwoRelativeCentral

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The spectrum of the scalar Hopf-coordinate map is exactly the
transported relative scalar inclusion. -/
theorem scalarHopf_hopfSpec_map :
    F.map (scalarHopf M).op =
      muTwoHopfIso.hom ≫ scalarRelative M ≫ (spinHopfIso M).inv := by
  exact (AlgebraicGeometry.hopfSpec.fullyFaithful
    (R := CommRingCat.of ℤ)).map_preimage _

/-- On affine test schemes, the point map of `scalarHopf` is the
postcomposition with its relative Hopf spectrum. -/
theorem scalarHopf_point_map (A : CommAlgCat ℤ)
    (ζ : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A) :
    AlgebraicGeometry.Spec.mapMulEquiv
        (((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopf M)).app A) ζ) =
      AlgebraicGeometry.Spec.mapMulEquiv ζ ≫
        (F.map (scalarHopf M).op).hom.hom := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  exact TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain A (scalarHopf M).hom ζ

#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealCentral.scalarHopf_hopfSpec_map
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealCentral.scalarHopf_point_map

end CliffAuto.Representability.SpinMuTwoHopfIdealCentral
