import CliffAuto.Representability.ExNormOneCoord
import CliffAuto.Representability.ExNormOneGroup

/-!
# The norm-one group scheme

The norm-one equation `y² - nx² = 1` defines a group-valued functor, naturally
represented by its displayed coordinate ring. The group object on its spectrum
is induced by the represented group functor.
-/

namespace CliffAuto.Representability.ExNormOneFunctor

open CategoryTheory Opposite AlgebraicGeometry
open CliffAuto.Representability
open CliffAuto.Representability.ExNormOneScheme
open CliffAuto.Representability.ExNormOneCoord
open CliffAuto.Representability.ExNormOneGroup

universe u

/-- Base change of a norm-one point along a ring homomorphism. -/
def mapPoint (n : ℤ) {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Point R (n : R)) : Point S (n : S) :=
  ⟨f p.x, f p.y, by
    have h := congrArg f p.norm_eq
    simpa only [map_sub, map_mul, map_pow, map_one, map_intCast] using h⟩

/-- Base change respects multiplication of norm-one elements. -/
def mapPointHom (n : ℤ) {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : Point R (n : R) →* Point S (n : S) where
  toFun := mapPoint n f
  map_one' := by
    apply Point.ext
    · change f (0 : R) = (0 : S)
      exact map_zero f
    · change f (1 : R) = (1 : S)
      exact map_one f
  map_mul' p q := by
    apply Point.ext
    · change f (p.y * q.x + p.x * q.y) =
        f p.y * f q.x + f p.x * f q.y
      simp
    · change f (p.y * q.y + (n : R) * p.x * q.x) =
        f p.y * f q.y + (n : S) * f p.x * f q.x
      simp

/-- The norm-one points form a functor from commutative rings to groups. -/
def pointFunctor (n : ℤ) : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Point R (n : R))
  map f := GrpCat.ofHom (mapPointHom n f.hom)
  map_id R := by
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    ext p : 1
    apply Point.ext <;> rfl

/-- Naturality of the coordinate description. -/
theorem pointEquiv_natural (n : ℤ) {R S : CommRingCat.{u}} (f : R ⟶ S)
    (p : Point R (n : R)) :
    ((pointEquiv n S) (mapPoint n f.hom p)).1 =
      f.hom ∘ ((pointEquiv n R) p).1 := by
  funext i
  fin_cases i <;> rfl

/-- The displayed quotient ring represents the norm-one point functor. -/
noncomputable def pointIso (n : ℤ) :
    coyoneda.obj (op (coordRing (fun _ : Unit => relation.{u} n))) ≅
      pointFunctor.{u} n ⋙ forget GrpCat :=
  coyonedaIso (fun _ : Unit => relation.{u} n) _
    (fun R => pointEquiv n R)
    (fun f p => pointEquiv_natural n f p)

/-- `Spec(ℤ[x,y]/(y²-nx²-1))` is a group object. -/
@[instance_reducible]
noncomputable def normOneGroupScheme (n : ℤ) :
    GrpObj (Spec (coordRing (fun _ : Unit => relation.{u} n))) :=
  specGrpObj (coordRing (fun _ : Unit => relation.{u} n))
    (pointFunctor n) (pointIso n)

/-- Rescaling preserves the group laws. -/
def rescaleGroupHom {R : Type*} [CommRing R] (n a : R) :
    Point R (n * a ^ 2) →* Point R n where
  toFun := rescale n a
  map_one' := by
    apply Point.ext
    · change a * (0 : R) = 0
      ring
    · rfl
  map_mul' p q := by
    apply Point.ext
    · change a * (p.y * q.x + p.x * q.y) =
        p.y * (a * q.x) + (a * p.x) * q.y
      ring
    · change p.y * q.y + (n * a ^ 2) * p.x * q.x =
        p.y * q.y + n * (a * p.x) * (a * q.x)
      ring

/-- Rescaling is a group isomorphism when the scale factor is a unit. -/
noncomputable def rescaleGroupEquiv {R : Type*} [CommRing R] (n : R) (u : Rˣ) :
    Point R (n * (u : R) ^ 2) ≃* Point R n :=
  MulEquiv.ofBijective (rescaleGroupHom n (u : R))
    (rescale_unit_bijective n u)

/-- Over every `ℚ`-algebra, rescaling by a nonzero rational number is a
group isomorphism on points. -/
noncomputable def rationalRescaleGroupEquiv {R : Type*} [CommRing R] [Algebra ℚ R]
    (n a : ℚ) (ha : a ≠ 0) :
    Point R ((algebraMap ℚ R n) * (algebraMap ℚ R a) ^ 2) ≃*
      Point R (algebraMap ℚ R n) := by
  let hu : IsUnit (algebraMap ℚ R a) :=
    (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ R)
  have he : (hu.unit : R) = algebraMap ℚ R a := hu.unit_spec
  rw [← he]
  exact rescaleGroupEquiv (algebraMap ℚ R n) hu.unit

#print axioms mapPointHom
#print axioms pointFunctor
#print axioms pointIso
#print axioms normOneGroupScheme
#print axioms rescaleGroupEquiv
#print axioms rationalRescaleGroupEquiv

end CliffAuto.Representability.ExNormOneFunctor
