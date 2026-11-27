import CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda
import CliffAuto.Representability.SpinMuTwoGroupScheme

/-!
# The scalar `μ₂` group scheme's affine Yoneda points

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the original
scalar `μ₂` group scheme has the roots-of-unity group functor on all
test schemes. Restricting to the affine fppf test category uses
`Γ(Spec A) ≅ A`.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoRootGroupYoneda

open SpinMuTwoGroupMap SpinMuTwoGroupScheme SpinMuTwoFunctor
open SpinMuTwoGeneralMatrixGroupYoneda SpinMuTwoFiniteFreeFppfGroup

/-- The group-valued Yoneda functor of the scalar group scheme is the
roots-of-unity group functor on every scheme. -/
noncomputable def rootGroupYonedaIso :
    (yonedaGrp (C := Scheme)).obj muTwoGrp ≅
      Scheme.Γ ⋙ rootsFunctor := by
  letI := muTwoGroupScheme
  exact yonedaGrpObjIsoOfRepresentableBy
    (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
    (Scheme.Γ ⋙ rootsFunctor)
    (specRepresentableBy _ _ rootPointIso)

/-- The scalar group's affine Yoneda presheaf is the affine-site
roots-of-unity group presheaf. -/
noncomputable def rootAffineGroupPresheafIso :
    affineTestScheme ⋙ (yonedaGrp (C := Scheme)).obj muTwoGrp ≅
      ringOfAffineSite ⋙ rootsFunctor := by
  let e₁ := Functor.isoWhiskerLeft affineTestScheme rootGroupYonedaIso
  let e₂ := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft ringOfAffineSite Scheme.SpecΓIdentity)
    rootsFunctor
  exact e₁ ≪≫ e₂

#print axioms CliffAuto.Representability.SpinMuTwoRootGroupYoneda.rootGroupYonedaIso
#print axioms CliffAuto.Representability.SpinMuTwoRootGroupYoneda.rootAffineGroupPresheafIso

end CliffAuto.Representability.SpinMuTwoRootGroupYoneda
