import CliffAuto.Representability.ExNormOneIntegralCoordGroup

/-!
# Integral rescaling as a natural group map

For `L8290-example` (auto-tex lines 7991–8005), `(x,y) ↦ (ax,y)`
is a group homomorphism from the norm-one functor for `na²` to that
for `n` on all commutative `ℤ`-algebras. This file makes the map natural
before passing to represented group objects.
-/

namespace CliffAuto.Representability.ExNormOneIntegralRescale

open CategoryTheory
open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneIntegralCoordGroup

/-- Integral rescaling on norm-one points of a `ℤ`-algebra. -/
def rescaleHom (n a : ℤ) (R : CommAlgCat ℤ) :
    Point R ((n * a ^ 2 : ℤ) : R) →* Point R (n : R) where
  toFun p := ⟨(a : R) * p.x, p.y, by
    have hn : ((n * a ^ 2 : ℤ) : R) = (n : R) * (a : R) ^ 2 := by
      simp only [Int.cast_mul, Int.cast_pow]
    calc
      p.y ^ 2 - (n : R) * ((a : R) * p.x) ^ 2 =
          p.y ^ 2 - ((n : R) * (a : R) ^ 2) * p.x ^ 2 := by ring
      _ = p.y ^ 2 - ((n * a ^ 2 : ℤ) : R) * p.x ^ 2 :=
        congrArg (fun t : R => p.y ^ 2 - t * p.x ^ 2) hn.symm
      _ = 1 := p.norm_eq⟩
  map_one' := by
    apply Point.ext
    · change (a : R) * 0 = 0
      ring
    · rfl
  map_mul' p q := by
    apply Point.ext
    · change (a : R) * (p.y * q.x + p.x * q.y) =
        p.y * ((a : R) * q.x) + ((a : R) * p.x) * q.y
      ring
    · change p.y * q.y + ((n * a ^ 2 : ℤ) : R) * p.x * q.x =
        p.y * q.y + (n : R) * ((a : R) * p.x) * ((a : R) * q.x)
      simp only [Int.cast_mul, Int.cast_pow]
      ring

/-- Rescaling is natural as a transformation of integral group-valued
point functors; no inverse is asserted over `ℤ`. -/
def rescaleNatTrans (n a : ℤ) :
    integralPointFunctor (n * a ^ 2) ⟶ integralPointFunctor n where
  app R := GrpCat.ofHom (rescaleHom n a R)
  naturality R S f := by
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext
    · change (a : S) * f.hom p.x = f.hom ((a : R) * p.x)
      rw [map_mul, map_intCast]
    · rfl

#print axioms rescaleHom
#print axioms rescaleNatTrans

end CliffAuto.Representability.ExNormOneIntegralRescale
