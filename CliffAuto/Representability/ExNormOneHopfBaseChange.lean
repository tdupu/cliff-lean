import CliffAuto.Representability.ExNormOneIntegralCoordGroup
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Hopf-algebra route to norm-one base change

For `L8290-example` (auto tex lines 7991–7996), the integral group
object yields a Hopf structure on its coordinate algebra. Mathlib's
tensor-product construction extends that structure to `ℚ`.
-/

namespace CliffAuto.Representability.ExNormOneHopfBaseChange

open CategoryTheory Opposite AlgebraicGeometry MonObj
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneIntegralCoordGroup

/-- The Hopf structure induced by the integral norm-one group object. -/
@[instance_reducible]
noncomputable def integralBialgebra (n : ℤ) : Bialgebra ℤ (IntegralCoord n) := by
  letI : GrpObj (op (integralCoordObj n)) := integralCoordGrpObj n
  exact Bialgebra.ofAlgHom μ[op (integralCoordObj n)].unop.hom
    η[op (integralCoordObj n)].unop.hom
    congr(($((MonObj.mul_assoc_flip (op (integralCoordObj n))).symm)).unop.hom)
    congr(($(MonObj.one_mul (op (integralCoordObj n)))).unop.hom)
    congr(($(MonObj.mul_one (op (integralCoordObj n)))).unop.hom)

/-- The Hopf structure induced by the integral norm-one group object. -/
@[instance_reducible]
noncomputable def integralHopf (n : ℤ) : HopfAlgebra ℤ (IntegralCoord n) := by
  letI : GrpObj (op (integralCoordObj n)) := integralCoordGrpObj n
  letI : Bialgebra ℤ (IntegralCoord n) := integralBialgebra n
  exact HopfAlgebra.ofAlgHom ι[op (integralCoordObj n)].unop.hom
    congr($(GrpObj.left_inv (X := op (integralCoordObj n))).unop.hom)
    congr($(GrpObj.right_inv (X := op (integralCoordObj n))).unop.hom)

/-- Scalar extension of the integral Hopf algebra to rational coefficients. -/
@[instance_reducible]
noncomputable def baseHopf (n : ℤ) : HopfAlgebra ℚ (BaseCoord n) := by
  letI := integralHopf n
  infer_instance

@[instance_reducible]
noncomputable def baseHopfGrpObj (n : ℤ) : GrpObj (op (baseObj n)) := by
  letI := baseHopf n
  infer_instance

noncomputable def baseHopfCoordGrp (n : ℤ) : Grp ((CommAlgCat ℚ)ᵒᵖ) :=
  letI := baseHopfGrpObj n
  Grp.mk (op (baseObj n))

noncomputable local instance : (algSpec (CommRingCat.of ℚ)).Monoidal :=
  braidedAlgSpec.toMonoidal

noncomputable def baseHopfGroupScheme (n : ℤ) :
    Grp (Over (Spec (CommRingCat.of ℚ))) :=
  ((algSpec (CommRingCat.of ℚ)).mapGrp).obj (baseHopfCoordGrp n)

#print axioms integralBialgebra
#print axioms integralHopf
#print axioms baseHopf
#print axioms baseHopfGrpObj
#print axioms baseHopfCoordGrp
#print axioms baseHopfGroupScheme

end CliffAuto.Representability.ExNormOneHopfBaseChange
