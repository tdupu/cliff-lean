import CliffAuto.Representability.ExNormOneIntegralRescale

/-!
# The integral norm-one group-object rescaling map

For `L8290-example` (auto-tex lines 7994–7998), the natural integral
rescaling map on norm-one points induces a morphism of the represented
integral coordinate group objects. It need not be an isomorphism over `ℤ`.
-/

namespace CliffAuto.Representability.ExNormOneIntegralGroupMap

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneIntegralRescale

/-- Integral rescaling as a morphism of the represented coordinate group
objects, obtained by fully faithful Yoneda from the natural group map. -/
noncomputable def integralCoordGrpHom (n a : ℤ) :
    integralCoordGrp (n * a ^ 2) ⟶ integralCoordGrp n := by
  letI := integralCoordGrpObj (n * a ^ 2)
  letI := integralCoordGrpObj n
  exact (yonedaGrpFullyFaithful (C := (CommAlgCat ℤ)ᵒᵖ)).preimage
    ((yonedaGrpObjIsoOfRepresentableBy
        (op (integralCoordObj (n * a ^ 2)))
        (integralDoubleFunctor (n * a ^ 2))
        (integralRepresentableBy (n * a ^ 2))).hom ≫
      Functor.whiskerLeft (unopUnop (CommAlgCat ℤ)) (rescaleNatTrans n a) ≫
      (yonedaGrpObjIsoOfRepresentableBy
        (op (integralCoordObj n))
        (integralDoubleFunctor n)
        (integralRepresentableBy n)).inv)

noncomputable local instance : (algSpec (CommRingCat.of ℤ)).Monoidal :=
  braidedAlgSpec.toMonoidal

/-- The corresponding morphism of integral affine group schemes. -/
noncomputable def integralGroupSchemeHom (n a : ℤ) :
    integralGroupScheme (n * a ^ 2) ⟶ integralGroupScheme n :=
  ((algSpec (CommRingCat.of ℤ)).mapGrp).map (integralCoordGrpHom n a)

/-- Pulling the integral group-scheme morphism back to `Spec ℚ` gives
a morphism of the actual categorical base changes. -/
noncomputable def baseChangeGrpHom (n a : ℤ) :
    integralGroupSchemeBaseChange (n * a ^ 2) ⟶
      integralGroupSchemeBaseChange n :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))).mapGrp).map
    (integralGroupSchemeHom n a)

#print axioms integralCoordGrpHom
#print axioms integralGroupSchemeHom
#print axioms baseChangeGrpHom

end CliffAuto.Representability.ExNormOneIntegralGroupMap
