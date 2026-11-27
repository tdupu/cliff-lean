import CliffAuto.Representability.ExNormOneBaseHomCoords
import CliffAuto.Representability.ExNormOneRestrictedRescaleIso

/-!
# Candidate inverse to integral rescaling after scalar extension

For `L8290-example` (auto tex lines 7994–7998), the rational-algebra
inverse point map `(x,y) ↦ (x/a,y)` determines a homomorphism of the
tensor-product coordinate algebras in the opposite direction. The
two-sided inverse equations remain to be checked.
-/

namespace CliffAuto.Representability.ExNormOneBaseRescaleInverse

open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneCoord
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneRestrictedRescaleIso
open CliffAuto.Representability.ExNormOneBaseHomCoords
open CliffAuto.Representability.ExNormOneScalarRescale
open CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates

noncomputable def baseUniversalPoint (n : ℤ) :
    Point (BaseCoord n) (n : BaseCoord n) :=
  coordinateHomEquiv n (BaseCoord n)
    (baseHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n)))

theorem baseUniversalPoint_x (n : ℤ) :
    (baseUniversalPoint n).x = baseX n := by
  change (baseHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n)))
    (integralX n) = baseX n
  rw [baseHomEquiv_x]
  rfl

theorem baseUniversalPoint_y (n : ℤ) :
    (baseUniversalPoint n).y = baseY n := by
  change (baseHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n)))
    (integralY n) = baseY n
  rw [baseHomEquiv_y]
  rfl

noncomputable def baseInversePoint (n a : ℤ) (ha : a ≠ 0) :
    Point (BaseCoord n) ((n * a ^ 2 : ℤ) : BaseCoord n) :=
  (restrictedRescaleEquiv n a ha (baseObj n)).symm (baseUniversalPoint n)

theorem baseInversePoint_x (n a : ℤ) (ha : a ≠ 0) :
    (a : BaseCoord n) * (baseInversePoint n a ha).x = baseX n := by
  have h := congrArg Point.x
    ((restrictedRescaleEquiv n a ha (baseObj n)).apply_symm_apply
      (baseUniversalPoint n))
  change (a : BaseCoord n) * (baseInversePoint n a ha).x =
    (baseUniversalPoint n).x at h
  simpa only [baseUniversalPoint_x] using h

theorem baseInversePoint_y (n a : ℤ) (ha : a ≠ 0) :
    (baseInversePoint n a ha).y = baseY n := by
  have h := congrArg Point.y
    ((restrictedRescaleEquiv n a ha (baseObj n)).apply_symm_apply
      (baseUniversalPoint n))
  change (baseInversePoint n a ha).y = (baseUniversalPoint n).y at h
  simpa only [baseUniversalPoint_y] using h

noncomputable def baseRescaleInv (n a : ℤ) (ha : a ≠ 0) :
    BaseCoord (n * a ^ 2) →ₐ[ℚ] BaseCoord n :=
  (baseHomEquiv (n * a ^ 2) (baseObj n)).symm
    ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).symm
      (baseInversePoint n a ha))

#print axioms baseUniversalPoint
#print axioms baseUniversalPoint_x
#print axioms baseUniversalPoint_y
#print axioms baseInversePoint
#print axioms baseInversePoint_x
#print axioms baseInversePoint_y
#print axioms baseRescaleInv

end CliffAuto.Representability.ExNormOneBaseRescaleInverse
