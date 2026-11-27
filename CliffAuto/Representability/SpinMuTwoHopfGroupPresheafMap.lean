import CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf

/-!
# Naturality of the Hopf group-point comparison in coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
group-valued comparison between Hopf convolution points and relative
Hopf-spectrum points must respect morphisms of coordinate Hopf algebras.
This is needed to compare the scalar `μ₂` inclusion on the affine site.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoHopfGroupPresheafMap

open TauCeti SpinMuTwoGeneralHopfGroupPresheaf

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev A := AlgebraicGeometry.algSpec (CommRingCat.of ℤ)

/-- The group-valued Hopf-point comparison commutes with every
coordinate Hopf morphism, contravariantly in its coordinate algebra. -/
theorem hopfGroupPointsPresheafMap_square
    {H K : _root_.CommHopfAlgCat ℤ} (f : H ⟶ K) :
    Functor.whiskerLeft (unopUnop (CommAlgCat ℤ))
        (_root_.CommHopfAlgCat.Hom.mapPointsFunctor f) ≫
        (hopfGroupPointsPresheafIso H).hom =
      (hopfGroupPointsPresheafIso K).hom ≫
        Functor.whiskerLeft A.op
          ((yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).map
            (F.map f.op)) := by
  ext X p
  exact TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain X.unop.unop f.hom p

#print axioms CliffAuto.Representability.SpinMuTwoHopfGroupPresheafMap.hopfGroupPointsPresheafMap_square

end CliffAuto.Representability.SpinMuTwoHopfGroupPresheafMap
