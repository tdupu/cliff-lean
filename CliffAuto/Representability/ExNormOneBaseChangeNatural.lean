import CliffAuto.Representability.ExNormOneBaseChangePoints

/-!
# Naturality of the norm-one scalar-extension comparison

For `L8290-example` (auto tex lines 7991–7996), the pointwise comparison
between maps from the integral and rational coordinate rings should commute
with maps of commutative `ℚ`-algebras.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeNatural

open CategoryTheory
open CliffAuto.Representability
open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneBaseChangePoints

abbrev IntegralCoord (n : ℤ) :=
  ULift.{0} (MvPolynomial (Fin 2) ℤ ⧸
    zeroIdeal (fun _ : Unit => ExNormOneCoord.relation.{0} n))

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

private theorem pointHom_x (n : ℚ) (R : CommAlgCat ℚ)
    (p : Point R (algebraMap ℚ R n)) :
    ExNormOneQCoord.pointHom n R p
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal n) (MvPolynomial.X 0)) = p.x := by
  have h := congrArg Point.x ((ExNormOneQCoord.coordinateHomEquiv n R).right_inv p)
  exact h

private theorem pointHom_y (n : ℚ) (R : CommAlgCat ℚ)
    (p : Point R (algebraMap ℚ R n)) :
    ExNormOneQCoord.pointHom n R p
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal n) (MvPolynomial.X 1)) = p.y := by
  have h := congrArg Point.y ((ExNormOneQCoord.coordinateHomEquiv n R).right_inv p)
  exact h

/-- Scalar extension on coordinate maps is natural in the target `ℚ`-algebra. -/
theorem coordinateHomEquiv_natural (n : ℤ) {R S : CommAlgCat ℚ}
    (f : R ⟶ S) (φ : IntegralCoord n →+* R) :
    ExNormOneBaseChangePoints.coordinateHomEquiv n S (f.hom.toRingHom.comp φ) =
      f.hom.comp (ExNormOneBaseChangePoints.coordinateHomEquiv n R φ) := by
  apply (ExNormOneQCoord.coordinateHomEquiv (n : ℚ) S).injective
  apply Point.ext
  · simp [ExNormOneBaseChangePoints.coordinateHomEquiv,
      ExNormOneCoord.coordinateHomEquiv, ExNormOneQCoord.coordinateHomEquiv,
      ExNormOneCoord.pointEquiv, CliffAuto.Representability.homEquiv,
      castPoint_x, pointHom_x, ExNormOneQCoord.homPoint]
  · simp [ExNormOneBaseChangePoints.coordinateHomEquiv,
      ExNormOneCoord.coordinateHomEquiv, ExNormOneQCoord.coordinateHomEquiv,
      ExNormOneCoord.pointEquiv, CliffAuto.Representability.homEquiv,
      castPoint_y, pointHom_y, ExNormOneQCoord.homPoint]

#print axioms coordinateHomEquiv_natural

end CliffAuto.Representability.ExNormOneBaseChangeNatural
