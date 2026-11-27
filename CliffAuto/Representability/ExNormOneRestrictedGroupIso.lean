import CliffAuto.Representability.ExNormOneRestrictedRescaleIso
import CliffAuto.Representability.ExNormOneBaseChangeGroup

/-!
# Rational rescaling of the tensor-product norm-one group object

For `L8290-example` (auto-tex lines 7994–7998), once the original
integral point map is known to be a natural equivalence on all
`ℚ`-algebras, represented group-valued Yoneda produces an isomorphism
between the group objects on the scalar-extended coordinate rings.
The comparison with the *categorical pullback* group objects remains
a separate obligation.
-/

namespace CliffAuto.Representability.ExNormOneRestrictedGroupIso

open CategoryTheory Opposite
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeGroup
open CliffAuto.Representability.ExNormOneRestrictedRescaleIso

/-- The rational scalar extensions of the integral group-valued point
functors are represented by isomorphic coordinate group objects.

For `L8290-example` (auto tex lines 7994–7998). Divergence: the manuscript
assumes `a > 1`; this statement uses the weaker hypothesis `a ≠ 0`. -/
noncomputable def restrictedBaseCoordGrpIso (n a : ℤ) (ha : a ≠ 0) :
    baseCoordGrp (n * a ^ 2) ≅ baseCoordGrp n := by
  letI := baseCoordGrpObj (n * a ^ 2)
  letI := baseCoordGrpObj n
  exact (yonedaGrpFullyFaithful (C := (CommAlgCat ℚ)ᵒᵖ)).preimageIso
    ((yonedaGrpObjIsoOfRepresentableBy (op (baseObj (n * a ^ 2)))
        (baseDoubleFunctor (n * a ^ 2)) (baseRepresentableBy (n * a ^ 2))) ≪≫
      Functor.isoWhiskerLeft (unopUnop (CommAlgCat ℚ))
        (restrictedRescaleNatIso n a ha) ≪≫
      (yonedaGrpObjIsoOfRepresentableBy (op (baseObj n))
        (baseDoubleFunctor n) (baseRepresentableBy n)).symm)

#print axioms restrictedBaseCoordGrpIso

end CliffAuto.Representability.ExNormOneRestrictedGroupIso
