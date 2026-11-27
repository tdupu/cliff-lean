import CliffAuto.Representability.ExNormOneGroup

/-!
# Norm-one points as units in a quadratic algebra

For `L8290-example` (auto tex lines 7991–7993), Mathlib's
`QuadraticAlgebra R n 0` is the coordinate model of `R[t]/(t²-n)`:
an element with coordinates `(y,x)` denotes `y+xt`. Its unitary subgroup is
exactly the multiplicative group of elements with quadratic norm one.
-/

namespace CliffAuto.Representability.ExNormOneUnits

open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneGroup

/-- A norm-one point gives a unitary element `y+xt` of the quadratic algebra. -/
def toUnitary {R : Type*} [CommRing R] (n : R) (p : Point R n) :
    unitary (QuadraticAlgebra R n 0) :=
  ⟨⟨p.y, p.x⟩, QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp (by
    change p.y * p.y + 0 * p.y * p.x - n * p.x * p.x = 1
    calc
      p.y * p.y + 0 * p.y * p.x - n * p.x * p.x =
          p.y ^ 2 - n * p.x ^ 2 := by ring
      _ = 1 := p.norm_eq)⟩

/-- The coordinates of a unitary quadratic-algebra element give a norm-one point. -/
def fromUnitary {R : Type*} [CommRing R] (n : R)
    (z : unitary (QuadraticAlgebra R n 0)) : Point R n :=
  ⟨z.1.im, z.1.re, by
    have h := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.2
    change z.1.re * z.1.re + 0 * z.1.re * z.1.im - n * z.1.im * z.1.im = 1 at h
    calc
      z.1.re ^ 2 - n * z.1.im ^ 2 =
          z.1.re * z.1.re + 0 * z.1.re * z.1.im - n * z.1.im * z.1.im := by ring
      _ = 1 := h⟩

/-- `Sₙ(R)` is the group of norm-one elements of `R[t]/(t²-n)`, in the
quadratic-algebra coordinate model. -/
def pointUnitaryEquiv {R : Type*} [CommRing R] (n : R) :
    Point R n ≃* unitary (QuadraticAlgebra R n 0) where
  toFun := toUnitary n
  invFun := fromUnitary n
  left_inv p := by
    apply Point.ext <;> rfl
  right_inv z := by
    apply Subtype.ext
    apply QuadraticAlgebra.ext <;> rfl
  map_mul' p q := by
    apply Subtype.ext
    apply QuadraticAlgebra.ext
    · change (p * q).y = p.y * q.y + n * p.x * q.x
      rfl
    · change (p * q).x = p.y * q.x + p.x * q.y + 0 * p.x * q.x
      change p.y * q.x + p.x * q.y = p.y * q.x + p.x * q.y + 0 * p.x * q.x
      ring

#print axioms pointUnitaryEquiv

end CliffAuto.Representability.ExNormOneUnits
