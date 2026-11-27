import CliffAuto.Representability.ExNormOneCoord
import CliffAuto.Representability.ExNormOneQCoord

/-!
# Comparing integral and rational coordinate points

For `L8290-example` (auto tex lines 7991–7996), a map from the integral
coordinate ring `ℤ[x,y]/(y²-nx²-1)` into a `ℚ`-algebra is equivalent to a
`ℚ`-algebra map from `ℚ[x,y]/(y²-nx²-1)`. This is the pointwise universal
property of base change; the corresponding isomorphism of scheme pullbacks
is a separate obligation.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangePoints

open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneCoord
open CliffAuto.Representability.ExNormOneQCoord

/-- The integral and rational coefficient `n` agree in every `ℚ`-algebra. -/
theorem intCast_eq_ratAlgebraMap (n : ℤ) (R : CommAlgCat ℚ) :
    (n : R) = algebraMap ℚ R (n : ℚ) := by
  simp

/-- The universal property of scalar extension at the level of maps into
an arbitrary commutative `ℚ`-algebra. -/
noncomputable def coordinateHomEquiv (n : ℤ) (R : CommAlgCat ℚ) :
    (ULift.{0} (MvPolynomial (Fin 2) ℤ ⧸
        zeroIdeal (fun _ : Unit => ExNormOneCoord.relation.{0} n)) →+* R) ≃
      (Coord (n : ℚ) →ₐ[ℚ] R) :=
  (ExNormOneCoord.coordinateHomEquiv n R).trans
    ((Equiv.cast (congrArg (Point R) (intCast_eq_ratAlgebraMap n R))).trans
      (ExNormOneQCoord.coordinateHomEquiv (n : ℚ) R).symm)

#print axioms intCast_eq_ratAlgebraMap
#print axioms coordinateHomEquiv

end CliffAuto.Representability.ExNormOneBaseChangePoints
