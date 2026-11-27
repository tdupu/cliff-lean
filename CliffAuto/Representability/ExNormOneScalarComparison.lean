import CliffAuto.Representability.ExNormOneScalarRescale
import CliffAuto.Representability.ExNormOneQRescale

/-!
# Comparing scalar-extended and rational norm-one coordinates

For `L8290-example` (auto-tex lines 7994–7998), these lemmas
identify the two coordinate generators under the base-change
algebra isomorphism.
-/

namespace CliffAuto.Representability.ExNormOneScalarComparison

open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneScalarRescale
open CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates
open CliffAuto.Representability.ExNormOneScheme

private theorem castPoint_x {R : Type} [CommRing R] {c d : R}
    (h : c = d) (p : Point R c) :
    (cast (congrArg (Point R) h) p).x = p.x := by
  cases h
  rfl

private theorem castPoint_y {R : Type} [CommRing R] {c d : R}
    (h : c = d) (p : Point R c) :
    (cast (congrArg (Point R) h) p).y = p.y := by
  cases h
  rfl

/-- The rational Hom equivalence evaluates its `x` coordinate through
the original integral ring map. -/
theorem coordinateHomEquiv_x (n : ℤ) (R : CommAlgCat ℚ)
    (φ : IntegralCoord n →+* R) :
    (ExNormOneBaseChangePoints.coordinateHomEquiv n R φ)
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 0)) =
        φ (integralX n) := by
  let p : Point R (algebraMap ℚ R (n : ℚ)) :=
    cast (congrArg (Point R) (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R))
      ((ExNormOneCoord.coordinateHomEquiv n R) φ)
  have h := congrArg Point.x
    ((ExNormOneQCoord.coordinateHomEquiv (n : ℚ) R).right_inv p)
  change (ExNormOneBaseChangePoints.coordinateHomEquiv n R φ)
    (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 0)) =
      p.x at h
  simpa [p, castPoint_x, ExNormOneCoord.coordinateHomEquiv,
    ExNormOneCoord.pointEquiv, integralX,
    CliffAuto.Representability.homEquiv] using h

/-- The rational Hom equivalence evaluates its `y` coordinate through
the original integral ring map. -/
theorem coordinateHomEquiv_y (n : ℤ) (R : CommAlgCat ℚ)
    (φ : IntegralCoord n →+* R) :
    (ExNormOneBaseChangePoints.coordinateHomEquiv n R φ)
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 1)) =
        φ (integralY n) := by
  let p : Point R (algebraMap ℚ R (n : ℚ)) :=
    cast (congrArg (Point R) (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R))
      ((ExNormOneCoord.coordinateHomEquiv n R) φ)
  have h := congrArg Point.y
    ((ExNormOneQCoord.coordinateHomEquiv (n : ℚ) R).right_inv p)
  change (ExNormOneBaseChangePoints.coordinateHomEquiv n R φ)
    (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 1)) =
      p.y at h
  simpa [p, castPoint_y, ExNormOneCoord.coordinateHomEquiv,
    ExNormOneCoord.pointEquiv, integralY,
    CliffAuto.Representability.homEquiv] using h

/-- The inverse base-change map is the rational point obtained from
the identity map of the scalar-extended integral coordinate ring. -/
theorem baseRationalAlgEquiv_symm_eq (n : ℤ) :
    (baseRationalAlgEquiv n).symm.toAlgHom =
      rationalHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n)) := by
  rfl

/-- The tensor-product universal property sends the identity to
the canonical inclusion of the integral coordinate ring. -/
theorem baseHomEquiv_id (n : ℤ) :
    baseHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n)) =
      (Algebra.TensorProduct.includeRight :
        IntegralCoord n →ₐ[ℤ] BaseCoord n).toRingHom := by
  rfl

/-- The inverse base-change comparison sends rational `x` to base `x`. -/
theorem baseRationalAlgEquiv_symm_x (n : ℤ) :
    (baseRationalAlgEquiv n).symm
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 0)) =
        baseX n := by
  change (baseRationalAlgEquiv n).symm.toAlgHom
    (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 0)) = _
  rw [baseRationalAlgEquiv_symm_eq]
  change (ExNormOneBaseChangePoints.coordinateHomEquiv n (baseObj n)
    (baseHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n))))
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 0)) = _
  rw [baseHomEquiv_id, coordinateHomEquiv_x]
  rfl

/-- The inverse base-change comparison sends rational `y` to base `y`. -/
theorem baseRationalAlgEquiv_symm_y (n : ℤ) :
    (baseRationalAlgEquiv n).symm
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 1)) =
        baseY n := by
  change (baseRationalAlgEquiv n).symm.toAlgHom
    (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 1)) = _
  rw [baseRationalAlgEquiv_symm_eq]
  change (ExNormOneBaseChangePoints.coordinateHomEquiv n (baseObj n)
    (baseHomEquiv n (baseObj n) (AlgHom.id ℚ (BaseCoord n))))
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 1)) = _
  rw [baseHomEquiv_id, coordinateHomEquiv_y]
  rfl

/-- The base-change algebra isomorphism sends base `x` to rational `x`. -/
theorem baseRationalAlgEquiv_x (n : ℤ) :
    baseRationalAlgEquiv n (baseX n) =
      Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 0) := by
  rw [← baseRationalAlgEquiv_symm_x]
  exact (baseRationalAlgEquiv n).apply_symm_apply _

/-- The base-change algebra isomorphism sends base `y` to rational `y`. -/
theorem baseRationalAlgEquiv_y (n : ℤ) :
    baseRationalAlgEquiv n (baseY n) =
      Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal (n : ℚ)) (MvPolynomial.X 1) := by
  rw [← baseRationalAlgEquiv_symm_y]
  exact (baseRationalAlgEquiv n).apply_symm_apply _

/-- In rational coordinates, the scalar-extended integral map sends
the source `x` to `a*x`. -/
theorem scalarRescale_rational_x (n a : ℤ) :
    baseRationalAlgEquiv (n * a ^ 2)
      (baseRescaleAlgHom n a (baseX n)) =
      (a : ExNormOneQCoord.Coord ((n * a ^ 2 : ℤ) : ℚ)) *
        Ideal.Quotient.mk
          (ExNormOneQCoord.relationIdeal ((n * a ^ 2 : ℤ) : ℚ))
          (MvPolynomial.X 0) := by
  rw [baseRescaleAlgHom_x, map_mul, baseRationalAlgEquiv_x]
  have hc : (baseRationalAlgEquiv (n * a ^ 2))
      (a : BaseCoord (n * a ^ 2)) =
        (a : ExNormOneQCoord.Coord ((n * a ^ 2 : ℤ) : ℚ)) := by
    exact map_intCast (baseRationalAlgEquiv (n * a ^ 2)).toRingEquiv.toRingHom a
  rw [hc]

/-- In rational coordinates, the scalar-extended integral map fixes
the source `y`. -/
theorem scalarRescale_rational_y (n a : ℤ) :
    baseRationalAlgEquiv (n * a ^ 2)
      (baseRescaleAlgHom n a (baseY n)) =
        Ideal.Quotient.mk
          (ExNormOneQCoord.relationIdeal ((n * a ^ 2 : ℤ) : ℚ))
          (MvPolynomial.X 1) := by
  rw [baseRescaleAlgHom_y, baseRationalAlgEquiv_y]

#print axioms baseRationalAlgEquiv_symm_eq
#print axioms baseHomEquiv_id
#print axioms coordinateHomEquiv_x
#print axioms coordinateHomEquiv_y
#print axioms baseRationalAlgEquiv_symm_x
#print axioms baseRationalAlgEquiv_symm_y
#print axioms baseRationalAlgEquiv_x
#print axioms baseRationalAlgEquiv_y
#print axioms scalarRescale_rational_x
#print axioms scalarRescale_rational_y

end CliffAuto.Representability.ExNormOneScalarComparison
