import CliffAuto.Representability.ExNormOneHopfBaseChange

/-!
# Comparing the point-functor and Hopf models

For `L8290-example` (auto tex lines 7991–7996), the Hopf structure
recovered from the integral point-functor group object should recover
that group object on the opposite coordinate algebra.
-/

namespace CliffAuto.Representability.ExNormOneHopfComparison

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneIntegralCoordGroup
open CliffAuto.Representability.ExNormOneHopfBaseChange
open CliffAuto.Representability.ExNormOneBaseChangeTensor

@[instance_reducible]
noncomputable def integralHopfCoordGrpObj (n : ℤ) :
    GrpObj (op (integralCoordObj n)) := by
  letI := integralHopf n
  infer_instance

theorem integralGrpObj_eq_hopf (n : ℤ) :
    integralCoordGrpObj n = integralHopfCoordGrpObj n := by
  rfl

noncomputable local instance : (algSpec (CommRingCat.of ℤ)).Monoidal :=
  braidedAlgSpec.toMonoidal

/-- The integral group scheme is definitionally the one obtained from
its recovered Hopf algebra. -/
theorem integralGroupScheme_eq_hopf (n : ℤ) :
    integralGroupScheme n =
      (letI := integralHopf n
       ((algSpec (CommRingCat.of ℤ)).mapGrp).obj
         (Grp.mk (op (integralCoordObj n)))) := by
  rfl

#print axioms integralHopfCoordGrpObj
#print axioms integralGrpObj_eq_hopf
#print axioms integralGroupScheme_eq_hopf

end CliffAuto.Representability.ExNormOneHopfComparison
