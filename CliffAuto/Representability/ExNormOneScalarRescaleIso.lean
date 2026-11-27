import CliffAuto.Representability.ExNormOneScalarComparison
import CliffAuto.Representability.ExNormOneRationalEquivCoords

/-!
# Rational rescaling with integral parameters

For `L8290-example` (auto-tex lines 7994–7998), the rational
coordinate equivalence is restated with the target coefficient
written as the cast of the integral product `n*a²`. This makes its
target match the categorical scalar extension of the integral model.
-/

namespace CliffAuto.Representability.ExNormOneScalarRescaleIso

open CliffAuto.Representability.ExNormOneQCoord
open CliffAuto.Representability.ExNormOneBaseChangeTensor

/-- Transporting the target parameter of an algebra equivalence
transports each output element in the corresponding coordinate ring. -/
private theorem cast_algEquiv_apply {n m m' : ℚ} (h : m = m')
    (e : Coord n ≃ₐ[ℚ] Coord m) (z : Coord n) :
    (cast (congrArg (fun t : ℚ => Coord n ≃ₐ[ℚ] Coord t) h) e) z =
      cast (congrArg Coord h) (e z) := by
  cases h
  rfl

private theorem cast_coord_x {m m' : ℚ} (h : m = m') :
    cast (congrArg Coord h)
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal m) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal m') (MvPolynomial.X 0) := by
  cases h
  rfl

private theorem cast_coord_y {m m' : ℚ} (h : m = m') :
    cast (congrArg Coord h)
      (Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal m) (MvPolynomial.X 1)) =
        Ideal.Quotient.mk (ExNormOneQCoord.relationIdeal m') (MvPolynomial.X 1) := by
  cases h
  rfl

private theorem cast_coord_intCast {m m' : ℚ} (h : m = m') (a : ℤ) :
    cast (congrArg Coord h) (a : Coord m) = (a : Coord m') := by
  cases h
  rfl

private theorem cast_coord_ratCast {m m' : ℚ} (h : m = m') (a : ℚ) :
    cast (congrArg Coord h) (algebraMap ℚ (Coord m) a) =
      algebraMap ℚ (Coord m') a := by
  cases h
  rfl

private theorem cast_coord_mul {m m' : ℚ} (h : m = m')
    (x y : Coord m) :
    cast (congrArg Coord h) (x * y) =
      cast (congrArg Coord h) x * cast (congrArg Coord h) y := by
  cases h
  rfl

/-- Rational rescaling, with the target parameter expressed as
the cast of the integral product. -/
noncomputable def rationalCoordAlgEquivInt (n a : ℤ) (ha : a ≠ 0) :
    Coord (n : ℚ) ≃ₐ[ℚ] Coord ((n * a ^ 2 : ℤ) : ℚ) := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have h : (n : ℚ) * (a : ℚ) ^ 2 = ((n * a ^ 2 : ℤ) : ℚ) := by
    push_cast
    rfl
  exact cast (congrArg (fun t : ℚ => Coord (n : ℚ) ≃ₐ[ℚ] Coord t) h)
    (ExNormOneYoneda.rationalCoordAlgEquiv (n : ℚ) (a : ℚ) haQ)

/-- A rational algebra equivalence between the scalar-extended integral
coordinate algebras, obtained by conjugating rational rescaling. -/
noncomputable def baseRescaleAlgEquiv (n a : ℤ) (ha : a ≠ 0) :
    BaseCoord n ≃ₐ[ℚ] BaseCoord (n * a ^ 2) :=
  ((baseRationalAlgEquiv n).trans (rationalCoordAlgEquivInt n a ha)).trans
    (baseRationalAlgEquiv (n * a ^ 2)).symm

#print axioms rationalCoordAlgEquivInt
#print axioms baseRescaleAlgEquiv
#print axioms cast_algEquiv_apply
#print axioms cast_coord_x
#print axioms cast_coord_y
#print axioms cast_coord_intCast
#print axioms cast_coord_mul

end CliffAuto.Representability.ExNormOneScalarRescaleIso
