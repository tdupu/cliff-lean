import CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying

/-!
# Coordinates of the integral group-scheme rescaling map

For `L8290-example` (auto-tex lines 7994–7998), the integral
group-scheme morphism sends the coordinate `x` to `a*x` and fixes `y`.
These formulas are also the input for the rational scalar-extension
comparison.
-/

namespace CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates

open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneIntegralGroupMapUnderlying
open CliffAuto.Representability.ExNormOneBaseChangeNatural

/-- The integral quotient-ring coordinate named `x`. -/
noncomputable def integralX (n : ℤ) : IntegralCoord n :=
  ULift.up (Ideal.Quotient.mk _ (MvPolynomial.X 0))

/-- The integral quotient-ring coordinate named `y`. -/
noncomputable def integralY (n : ℤ) : IntegralCoord n :=
  ULift.up (Ideal.Quotient.mk _ (MvPolynomial.X 1))

theorem universalPoint_x (n : ℤ) :
    (universalPoint n).x = integralX n := by
  rfl

theorem universalPoint_y (n : ℤ) :
    (universalPoint n).y = integralY n := by
  rfl

/-- The coordinate ring map of the integral group morphism rescales `x`. -/
theorem integralRescaleRingHom_x (n a : ℤ) :
    integralRescaleRingHom n a (integralX n) =
      (a : IntegralCoord (n * a ^ 2)) * integralX (n * a ^ 2) := by
  let p := (ExNormOneIntegralRescale.rescaleHom n a
    (ExNormOneIntegralCoordGroup.integralCoordObj (n * a ^ 2)))
    (universalPoint (n * a ^ 2))
  have h := congrArg Point.x
    ((ExNormOneCoord.coordinateHomEquiv n (IntegralCoord (n * a ^ 2))).right_inv p)
  change (integralRescaleRingHom n a) (integralX n) = p.x at h
  simpa [p, ExNormOneIntegralRescale.rescaleHom,
    universalPoint_x] using h

/-- The coordinate ring map of the integral group morphism fixes `y`. -/
theorem integralRescaleRingHom_y (n a : ℤ) :
    integralRescaleRingHom n a (integralY n) = integralY (n * a ^ 2) := by
  let p := (ExNormOneIntegralRescale.rescaleHom n a
    (ExNormOneIntegralCoordGroup.integralCoordObj (n * a ^ 2)))
    (universalPoint (n * a ^ 2))
  have h := congrArg Point.y
    ((ExNormOneCoord.coordinateHomEquiv n (IntegralCoord (n * a ^ 2))).right_inv p)
  change (integralRescaleRingHom n a) (integralY n) = p.y at h
  simpa [p, ExNormOneIntegralRescale.rescaleHom,
    universalPoint_y] using h

#print axioms integralX
#print axioms integralY
#print axioms universalPoint_x
#print axioms universalPoint_y
#print axioms integralRescaleRingHom_x
#print axioms integralRescaleRingHom_y

end CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates
