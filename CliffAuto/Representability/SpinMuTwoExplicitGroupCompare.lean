import CliffAuto.Representability.SpinMuTwoExplicitPoints
import CliffAuto.Representability.SpinMuTwoGroupMap

/-!
# Comparing the two represented μ₂ group structures

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the manuscript's
scalar group object was built from the roots-of-unity functor. The displayed
group algebra also has a natural convolution-point functor. Their checked
natural isomorphism gives an isomorphism between the group objects built
from these two presentations on the same spectrum. Identifying the latter
with Mathlib's standard Hopf-spectrum group object is a further step.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoExplicitGroupCompare

open SpinMuTwoRoot SpinMuTwoFunctor SpinMuTwoGroupScheme
open SpinMuTwoExplicitPoints SpinMuTwoGroupMap

/-- The displayed Hopf point functor represents a group structure on
the spectrum of its coordinate algebra. -/
noncomputable def explicitPointIso :
    coyoneda.obj (op (CommRingCat.of MuTwoCoord)) ≅
      explicitPointsFunctor ⋙ forget GrpCat := by
  letI : IsIso rootsToExplicitPoints := rootsToExplicitPoints_isIso
  exact rootPointIso ≪≫
    Functor.isoWhiskerRight (asIso rootsToExplicitPoints) (forget GrpCat)

@[instance_reducible]
noncomputable def explicitGroupScheme : GrpObj (Spec (CommRingCat.of MuTwoCoord)) :=
  specGrpObj _ _ explicitPointIso

/-- The group object arising from the explicit convolution points. -/
noncomputable def explicitGrp : Grp Scheme :=
  letI := explicitGroupScheme
  Grp.mk (Spec (CommRingCat.of MuTwoCoord))

/-- The manuscript's root-of-unity group object and the one built from
explicit convolution points are isomorphic as group schemes. -/
noncomputable def rootExplicitGrpIso : muTwoGrp ≅ explicitGrp := by
  letI : IsIso rootsToExplicitPoints := rootsToExplicitPoints_isIso
  letI := muTwoGroupScheme
  letI := explicitGroupScheme
  exact (yonedaGrpFullyFaithful (C := Scheme)).preimageIso
    ((yonedaGrpObjIsoOfRepresentableBy
        (Spec (CommRingCat.of MuTwoCoord))
        (Scheme.Γ ⋙ rootsFunctor)
        (specRepresentableBy _ _ rootPointIso)) ≪≫
      Functor.isoWhiskerLeft Scheme.Γ (asIso rootsToExplicitPoints) ≪≫
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (CommRingCat.of MuTwoCoord))
        (Scheme.Γ ⋙ explicitPointsFunctor)
        (specRepresentableBy _ _ explicitPointIso)).symm)

#print axioms CliffAuto.Representability.SpinMuTwoExplicitGroupCompare.explicitPointIso
#print axioms CliffAuto.Representability.SpinMuTwoExplicitGroupCompare.explicitGroupScheme
#print axioms CliffAuto.Representability.SpinMuTwoExplicitGroupCompare.explicitGrp
#print axioms CliffAuto.Representability.SpinMuTwoExplicitGroupCompare.rootExplicitGrpIso

end CliffAuto.Representability.SpinMuTwoExplicitGroupCompare
