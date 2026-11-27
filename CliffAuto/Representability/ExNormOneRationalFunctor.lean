import CliffAuto.Representability.ExNormOneFunctor

/-!
# Rational base-change point functors

For `L8290-example` (auto tex lines 7994–7996), the norm-one group functors
associated to `n` and `na²` on commutative `ℚ`-algebras are naturally
isomorphic for `a ≠ 0`. This is the functor-of-points form of the claimed
rational group-scheme isomorphism; a representing scheme isomorphism is a
separate obligation.
-/

namespace CliffAuto.Representability.ExNormOneRationalFunctor

open CategoryTheory
open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneGroup
open CliffAuto.Representability.ExNormOneFunctor

universe u

/-- Base change of norm-one points along a morphism of `ℚ`-algebras. -/
def mapPointHom (n : ℚ) {R S : CommAlgCat.{u} ℚ} (f : R ⟶ S) :
    Point R (algebraMap ℚ R n) →* Point S (algebraMap ℚ S n) where
  toFun p := ⟨f.hom p.x, f.hom p.y, by
    have h := congrArg f.hom p.norm_eq
    simpa only [map_sub, map_mul, map_pow, map_one, f.hom.commutes] using h⟩
  map_one' := by
    apply Point.ext
    · change f.hom (0 : R) = (0 : S)
      exact map_zero f.hom
    · change f.hom (1 : R) = (1 : S)
      exact map_one f.hom
  map_mul' p q := by
    apply Point.ext
    · change f.hom (p.y * q.x + p.x * q.y) =
        f.hom p.y * f.hom q.x + f.hom p.x * f.hom q.y
      simp
    · change f.hom (p.y * q.y + algebraMap ℚ R n * p.x * q.x) =
        f.hom p.y * f.hom q.y + algebraMap ℚ S n * f.hom p.x * f.hom q.x
      simp [f.hom.commutes]

/-- The norm-one group-valued functor on commutative `ℚ`-algebras. -/
def pointFunctor (n : ℚ) : CommAlgCat.{u} ℚ ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Point R (algebraMap ℚ R n))
  map f := GrpCat.ofHom (mapPointHom n f)
  map_id R := by
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext <;> rfl

/-- Rescaling by a rational parameter, as a group homomorphism. -/
def rescaleHom (n a : ℚ) (R : CommAlgCat.{u} ℚ) :
    Point R (algebraMap ℚ R (n * a ^ 2)) →* Point R (algebraMap ℚ R n) where
  toFun p := ⟨algebraMap ℚ R a * p.x, p.y, by
    have hn : algebraMap ℚ R (n * a ^ 2) =
        algebraMap ℚ R n * (algebraMap ℚ R a) ^ 2 := by simp
    calc
      p.y ^ 2 - algebraMap ℚ R n * (algebraMap ℚ R a * p.x) ^ 2 =
          p.y ^ 2 - (algebraMap ℚ R n * (algebraMap ℚ R a) ^ 2) * p.x ^ 2 := by ring
      _ = p.y ^ 2 - algebraMap ℚ R (n * a ^ 2) * p.x ^ 2 :=
        congrArg (fun t : R => p.y ^ 2 - t * p.x ^ 2) hn.symm
      _ = 1 := p.norm_eq⟩
  map_one' := by
    apply Point.ext
    · change algebraMap ℚ R a * (0 : R) = 0
      ring
    · rfl
  map_mul' p q := by
    apply Point.ext
    · change algebraMap ℚ R a * (p.y * q.x + p.x * q.y) =
        p.y * (algebraMap ℚ R a * q.x) +
          (algebraMap ℚ R a * p.x) * q.y
      ring
    · change p.y * q.y + algebraMap ℚ R (n * a ^ 2) * p.x * q.x =
        p.y * q.y + algebraMap ℚ R n *
          (algebraMap ℚ R a * p.x) * (algebraMap ℚ R a * q.x)
      simp only [map_mul, map_pow]
      ring

/-- Rescaling by `a ≠ 0` is an isomorphism on each `ℚ`-algebra. -/
noncomputable def rescaleEquiv (n a : ℚ) (ha : a ≠ 0) (R : CommAlgCat.{u} ℚ) :
    Point R (algebraMap ℚ R (n * a ^ 2)) ≃* Point R (algebraMap ℚ R n) := by
  have hu : IsUnit (algebraMap ℚ R a) :=
    (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ R)
  let v : Rˣ := hu.unit
  have hv : (v : R) = algebraMap ℚ R a := hu.unit_spec
  apply MulEquiv.ofBijective (rescaleHom n a R)
  constructor
  · intro p q h
    apply Point.ext
    · have hx := congrArg Point.x h
      change algebraMap ℚ R a * p.x = algebraMap ℚ R a * q.x at hx
      exact hu.mul_left_cancel hx
    · have hy := congrArg Point.y h
      change p.y = q.y at hy
      exact hy
  · intro p
    let b : R := (v⁻¹ : Rˣ)
    have hab : algebraMap ℚ R a * b = 1 := by rw [← hv]; simp [b]
    refine ⟨⟨b * p.x, p.y, ?_⟩, ?_⟩
    · have hn : algebraMap ℚ R (n * a ^ 2) =
          algebraMap ℚ R n * (algebraMap ℚ R a) ^ 2 := by simp
      rw [hn]
      calc
        p.y ^ 2 - (algebraMap ℚ R n * (algebraMap ℚ R a) ^ 2) * (b * p.x) ^ 2 =
            p.y ^ 2 - algebraMap ℚ R n * (algebraMap ℚ R a * b * p.x) ^ 2 := by ring
        _ = 1 := by rw [hab]; simpa using p.norm_eq
    · apply Point.ext
      · change algebraMap ℚ R a * (b * p.x) = p.x
        rw [← mul_assoc, hab, one_mul]
      · rfl

@[simp] theorem rescaleEquiv_x (n a : ℚ) (ha : a ≠ 0)
    (R : CommAlgCat.{u} ℚ) (p : Point R (algebraMap ℚ R (n * a ^ 2))) :
    ((rescaleEquiv n a ha R) p).x = algebraMap ℚ R a * p.x := by
  rfl

@[simp] theorem rescaleEquiv_y (n a : ℚ) (ha : a ≠ 0)
    (R : CommAlgCat.{u} ℚ) (p : Point R (algebraMap ℚ R (n * a ^ 2))) :
    ((rescaleEquiv n a ha R) p).y = p.y := by
  rfl

/-- The rational rescaling is natural in the `ℚ`-algebra. -/
noncomputable def rescaleNatIso (n a : ℚ) (ha : a ≠ 0) :
    pointFunctor.{u} (n * a ^ 2) ≅ pointFunctor.{u} n :=
  NatIso.ofComponents (fun R => (rescaleEquiv n a ha R).toGrpIso) (by
    intro R S f
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext
    · change ((rescaleEquiv n a ha S) ((mapPointHom (n * a ^ 2) f) p)).x =
        ((mapPointHom n f) ((rescaleEquiv n a ha R) p)).x
      simp only [rescaleEquiv_x]
      change (algebraMap ℚ S a) * f.hom p.x =
        f.hom ((algebraMap ℚ R a) * p.x)
      calc
        algebraMap ℚ S a * f.hom p.x =
            f.hom (algebraMap ℚ R a) * f.hom p.x := by rw [f.hom.commutes]
        _ = f.hom (algebraMap ℚ R a * p.x) := (map_mul f.hom _ _).symm
    · change ((rescaleEquiv n a ha S) ((mapPointHom (n * a ^ 2) f) p)).y =
        ((mapPointHom n f) ((rescaleEquiv n a ha R) p)).y
      simp only [rescaleEquiv_y]
      rfl)

#print axioms pointFunctor
#print axioms rescaleEquiv
#print axioms rescaleNatIso

end CliffAuto.Representability.ExNormOneRationalFunctor
