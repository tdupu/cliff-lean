import CliffAuto.Representability.ExNormOneBaseRescaleInverse

/-!
# Coordinates of the scalar-extended inverse

For `L8290-example` (auto tex lines 7994–7998), these equations identify
the candidate inverse algebra map on the two universal coordinates. The
two-sided inverse equations and categorical pullback comparison are separate.
-/

namespace CliffAuto.Representability.ExNormOneBaseRescaleInverseEquations

open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneCoord
open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneBaseHomCoords
open CliffAuto.Representability.ExNormOneBaseRescaleInverse
open CliffAuto.Representability.ExNormOneScalarRescale
open CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates

theorem baseRescaleInv_x (n a : ℤ) (ha : a ≠ 0) :
    baseRescaleInv n a ha (baseX (n * a ^ 2)) =
      (baseInversePoint n a ha).x := by
  have h := congrArg Point.x
    ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).right_inv
      (baseInversePoint n a ha))
  change ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).symm
    (baseInversePoint n a ha)) (integralX (n * a ^ 2)) =
      (baseInversePoint n a ha).x at h
  calc
    baseRescaleInv n a ha (baseX (n * a ^ 2)) =
        (baseHomEquiv (n * a ^ 2) (baseObj n) (baseRescaleInv n a ha))
          (integralX (n * a ^ 2)) :=
      (baseHomEquiv_x (n * a ^ 2) (baseObj n) (baseRescaleInv n a ha)).symm
    _ = ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).symm
          (baseInversePoint n a ha)) (integralX (n * a ^ 2)) := by
      simp only [baseRescaleInv, Equiv.apply_symm_apply]
    _ = (baseInversePoint n a ha).x := h

theorem baseRescaleInv_y (n a : ℤ) (ha : a ≠ 0) :
    baseRescaleInv n a ha (baseY (n * a ^ 2)) =
      (baseInversePoint n a ha).y := by
  have h := congrArg Point.y
    ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).right_inv
      (baseInversePoint n a ha))
  change ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).symm
    (baseInversePoint n a ha)) (integralY (n * a ^ 2)) =
      (baseInversePoint n a ha).y at h
  calc
    baseRescaleInv n a ha (baseY (n * a ^ 2)) =
        (baseHomEquiv (n * a ^ 2) (baseObj n) (baseRescaleInv n a ha))
          (integralY (n * a ^ 2)) :=
      (baseHomEquiv_y (n * a ^ 2) (baseObj n) (baseRescaleInv n a ha)).symm
    _ = ((coordinateHomEquiv (n * a ^ 2) (BaseCoord n)).symm
          (baseInversePoint n a ha)) (integralY (n * a ^ 2)) := by
      simp only [baseRescaleInv, Equiv.apply_symm_apply]
    _ = (baseInversePoint n a ha).y := h

#print axioms baseRescaleInv_x
#print axioms baseRescaleInv_y

end CliffAuto.Representability.ExNormOneBaseRescaleInverseEquations
