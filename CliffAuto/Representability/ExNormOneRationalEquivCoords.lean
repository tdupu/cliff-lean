import CliffAuto.Representability.ExNormOneQRescale

/-!
# Rational rescaling equivalence on generators

For `L8290-example` (auto-tex lines 7994–7998), these formulas
spell out the already checked rational algebra equivalence on the
displayed quotient-ring coordinates.
-/

namespace CliffAuto.Representability.ExNormOneRationalEquivCoords

open CliffAuto.Representability.ExNormOneQCoord

theorem rationalCoordAlgEquiv_x (n a : ℚ) (ha : a ≠ 0) :
    ExNormOneYoneda.rationalCoordAlgEquiv n a ha
      (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 0)) =
        algebraMap ℚ (Coord (n * a ^ 2)) a *
          Ideal.Quotient.mk (relationIdeal (n * a ^ 2)) (MvPolynomial.X 0) := by
  change ExNormOneQRescale.rescaleAlgHom n a
    (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 0)) = _
  exact ExNormOneQRescale.rescaleAlgHom_x n a

theorem rationalCoordAlgEquiv_y (n a : ℚ) (ha : a ≠ 0) :
    ExNormOneYoneda.rationalCoordAlgEquiv n a ha
      (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 1)) =
          Ideal.Quotient.mk (relationIdeal (n * a ^ 2)) (MvPolynomial.X 1) := by
  change ExNormOneQRescale.rescaleAlgHom n a
    (Ideal.Quotient.mk (relationIdeal n) (MvPolynomial.X 1)) = _
  exact ExNormOneQRescale.rescaleAlgHom_y n a

#print axioms rationalCoordAlgEquiv_x
#print axioms rationalCoordAlgEquiv_y

end CliffAuto.Representability.ExNormOneRationalEquivCoords
