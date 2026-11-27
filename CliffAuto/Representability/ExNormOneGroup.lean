import CliffAuto.Representability.ExNormOneScheme

/-!
# Multiplicative group law on the norm-one model

For `L8290-example` (auto tex lines 7991–7993), the coordinates `(x,y)` represent
`y + xt` in `R[t]/(t²-n)`. Multiplication gives
`(x,y)(u,v) = (yu+xv, yv+nxu)`, and the inverse is `(-x,y)` because
`y² - nx² = 1`. This file supplies the group structure on the functor of
points. Identifying it with the units of the quadratic algebra and producing
the representing group object of schemes remain separate fidelity obligations.
-/

namespace CliffAuto.Representability.ExNormOneGroup

open CliffAuto.Representability.ExNormOneScheme

/-- The norm-one element `1`. -/
def pointOne {R : Type*} [CommRing R] (n : R) : Point R n :=
  ⟨0, 1, by simp⟩

/-- Multiplication of `y + xt` and `v + ut`, with `t² = n`. -/
def pointMul {R : Type*} [CommRing R] (n : R) (p q : Point R n) : Point R n :=
  ⟨p.y * q.x + p.x * q.y, p.y * q.y + n * p.x * q.x, by
    calc
      (p.y * q.y + n * p.x * q.x) ^ 2 -
          n * (p.y * q.x + p.x * q.y) ^ 2 =
          (p.y ^ 2 - n * p.x ^ 2) * (q.y ^ 2 - n * q.x ^ 2) := by ring
      _ = 1 := by rw [p.norm_eq, q.norm_eq]; ring⟩

/-- Conjugation gives the inverse on the norm-one locus. -/
def pointInv {R : Type*} [CommRing R] (n : R) (p : Point R n) : Point R n :=
  ⟨-p.x, p.y, by
    calc
      p.y ^ 2 - n * (-p.x) ^ 2 = p.y ^ 2 - n * p.x ^ 2 := by ring
      _ = 1 := p.norm_eq⟩

instance {R : Type*} [CommRing R] (n : R) : One (Point R n) := ⟨pointOne n⟩
instance {R : Type*} [CommRing R] (n : R) : Mul (Point R n) := ⟨pointMul n⟩
instance {R : Type*} [CommRing R] (n : R) : Inv (Point R n) := ⟨pointInv n⟩

/-- The norm-one points form a group for every commutative ring `R`. -/
instance pointGroup {R : Type*} [CommRing R] (n : R) : Group (Point R n) :=
  Group.ofLeftAxioms
    (by
      intro a b c
      apply Point.ext
      · change (pointMul n (pointMul n a b) c).x =
            (pointMul n a (pointMul n b c)).x
        dsimp [pointMul]
        ring
      · change (pointMul n (pointMul n a b) c).y =
            (pointMul n a (pointMul n b c)).y
        dsimp [pointMul]
        ring)
    (by
      intro a
      apply Point.ext
      · change (pointMul n (pointOne n) a).x = a.x
        dsimp [pointOne, pointMul]
        ring
      · change (pointMul n (pointOne n) a).y = a.y
        dsimp [pointOne, pointMul]
        ring)
    (by
      intro a
      apply Point.ext
      · change a.y * a.x + (-a.x) * a.y = 0
        ring
      · change a.y * a.y + n * (-a.x) * a.x = 1
        calc
          a.y * a.y + n * (-a.x) * a.x = a.y ^ 2 - n * a.x ^ 2 := by ring
          _ = 1 := a.norm_eq)

end CliffAuto.Representability.ExNormOneGroup
