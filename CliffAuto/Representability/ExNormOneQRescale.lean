import CliffAuto.Representability.ExNormOneYoneda

/-!
# The rational coordinate map for norm-one rescaling

For `L8290-example` (auto tex lines 7991–7996), the displayed map of
coordinate rings sends `x` to `a*x` and `y` to `y`. This file constructs
that map from the universal norm-one point and proves those two formulas.
It also identifies the map with `rationalCoordAlgEquiv` when `a ≠ 0`.
-/

namespace CliffAuto.Representability.ExNormOneQRescale

open CategoryTheory
open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneQCoord
open CliffAuto.Representability.ExNormOneRationalFunctor

/-- The universal norm-one point in the rational coordinate algebra. -/
noncomputable def universalPoint (n : ℚ) :
    Point (Coord n) (algebraMap ℚ (Coord n) n) :=
  homPoint n (coordObj n) (AlgHom.id ℚ (Coord n))

/-- The map of rational coordinate algebras induced by `(x,y) ↦ (ax,y)`.
It exists for every `a`, while invertibility requires `a ≠ 0`. -/
noncomputable def rescaleAlgHom (n a : ℚ) :
    Coord n →ₐ[ℚ] Coord (n * a ^ 2) :=
  pointHom n (coordObj (n * a ^ 2))
    ((rescaleHom n a (coordObj (n * a ^ 2))) (universalPoint (n * a ^ 2)))

/-- The rational coordinate map sends `x` to `a*x`. -/
theorem rescaleAlgHom_x (n a : ℚ) :
    rescaleAlgHom n a (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 0)) =
      algebraMap ℚ (Coord (n * a ^ 2)) a *
        Ideal.Quotient.mk (relationIdeal (n * a ^ 2)) (MvPolynomial.X 0) := by
  let p := (rescaleHom n a (coordObj (n * a ^ 2))) (universalPoint (n * a ^ 2))
  have h := congrArg Point.x ((coordinateHomEquiv n (coordObj (n * a ^ 2))).right_inv p)
  change (pointHom n (coordObj (n * a ^ 2)) p)
    (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 0)) = p.x at h
  simpa [rescaleAlgHom, p, universalPoint, homPoint, rescaleHom] using h

/-- The rational coordinate map fixes `y`. -/
theorem rescaleAlgHom_y (n a : ℚ) :
    rescaleAlgHom n a (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 1)) =
      Ideal.Quotient.mk (relationIdeal (n * a ^ 2)) (MvPolynomial.X 1) := by
  let p := (rescaleHom n a (coordObj (n * a ^ 2))) (universalPoint (n * a ^ 2))
  have h := congrArg Point.y ((coordinateHomEquiv n (coordObj (n * a ^ 2))).right_inv p)
  change (pointHom n (coordObj (n * a ^ 2)) p)
    (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 1)) = p.y at h
  simpa [rescaleAlgHom, p, universalPoint, homPoint, rescaleHom] using h

/-- The displayed coordinate map is the map extracted by co-Yoneda from the
rational point-functor isomorphism. -/
theorem rescaleAlgHom_eq_rationalCoordAlgEquiv (n a : ℚ) (ha : a ≠ 0) :
    rescaleAlgHom n a =
      (ExNormOneYoneda.rationalCoordAlgEquiv n a ha).toAlgHom := by
  rfl

#print axioms rescaleAlgHom
#print axioms rescaleAlgHom_x
#print axioms rescaleAlgHom_y
#print axioms rescaleAlgHom_eq_rationalCoordAlgEquiv

end CliffAuto.Representability.ExNormOneQRescale
