import CliffAuto.Representability.ExNormOneBaseChangeTensor
import CliffAuto.Representability.ExNormOneQGroup

/-!
# Group-valued scalar extension of the integral norm-one functor

For `L8290-example` (auto tex lines 7991–7996), restricting the integral
norm-one group functor to `ℚ`-algebras should agree with the rational
norm-one group functor. The comparison below preserves multiplication.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeGroupFunctor

open CategoryTheory
open CliffAuto.Representability.ExNormOneScheme

/-- Restrict the integral group-valued point functor to `ℚ`-algebras. -/
def integralRestrictedFunctor (n : ℤ) : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  forget₂ (CommAlgCat.{0} ℚ) CommRingCat.{0} ⋙
    ExNormOneFunctor.pointFunctor.{0} n

private theorem castPoint_mul {R : Type*} [CommRing R] {c d : R}
    (h : c = d) (p q : Point R c) :
    cast (congrArg (Point R) h) (p * q) =
      cast (congrArg (Point R) h) p * cast (congrArg (Point R) h) q := by
  cases h
  rfl

private theorem castPoint_x {R : Type*} [CommRing R] {c d : R}
    (h : c = d) (p : Point R c) :
    (cast (congrArg (Point R) h) p).x = p.x := by
  cases h
  rfl

private theorem castPoint_y {R : Type*} [CommRing R] {c d : R}
    (h : c = d) (p : Point R c) :
    (cast (congrArg (Point R) h) p).y = p.y := by
  cases h
  rfl

/-- Changing the two equal coefficients of the norm-one equation induces
an isomorphism of its point groups. -/
noncomputable def castPointGrpIso (n : ℤ) (R : CommAlgCat ℚ) :
    (integralRestrictedFunctor n).obj R ≅
      (ExNormOneRationalFunctor.pointFunctor.{0} (n : ℚ)).obj R :=
  MulEquiv.toGrpIso
    { toEquiv := Equiv.cast (congrArg (Point R)
        (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R))
      map_mul' := by
        intro p q
        exact castPoint_mul (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R) p q }

private theorem castPoint_natural (n : ℤ) {R S : CommAlgCat ℚ}
    (f : R ⟶ S) (p : Point R (n : R)) :
    cast (congrArg (Point S)
        (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n S))
        (ExNormOneFunctor.mapPoint n f.hom.toRingHom p) =
      (ExNormOneRationalFunctor.mapPointHom (n : ℚ) f)
        (cast (congrArg (Point R)
          (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R)) p) := by
  apply Point.ext
  · change (cast (congrArg (Point S)
        (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n S))
          (ExNormOneFunctor.mapPoint n f.hom.toRingHom p)).x =
      f.hom ((cast (congrArg (Point R)
        (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R)) p).x)
    calc
      _ = (ExNormOneFunctor.mapPoint n f.hom.toRingHom p).x :=
        castPoint_x (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n S)
          (ExNormOneFunctor.mapPoint n f.hom.toRingHom p)
      _ = f.hom p.x := rfl
      _ = f.hom ((cast (congrArg (Point R)
          (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R)) p).x) :=
        congrArg f.hom
          (castPoint_x (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R) p).symm
  · change (cast (congrArg (Point S)
        (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n S))
          (ExNormOneFunctor.mapPoint n f.hom.toRingHom p)).y =
      f.hom ((cast (congrArg (Point R)
        (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R)) p).y)
    calc
      _ = (ExNormOneFunctor.mapPoint n f.hom.toRingHom p).y :=
        castPoint_y (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n S)
          (ExNormOneFunctor.mapPoint n f.hom.toRingHom p)
      _ = f.hom p.y := rfl
      _ = f.hom ((cast (congrArg (Point R)
          (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R)) p).y) :=
        congrArg f.hom
          (castPoint_y (ExNormOneBaseChangePoints.intCast_eq_ratAlgebraMap n R) p).symm

/-- Restriction of the integral group functor to `ℚ`-algebras is naturally
isomorphic, as a group-valued functor, to the rational norm-one functor. -/
noncomputable def integralRestrictedNatIso (n : ℤ) :
    integralRestrictedFunctor n ≅
      ExNormOneRationalFunctor.pointFunctor.{0} (n : ℚ) :=
  NatIso.ofComponents (fun R => castPointGrpIso n R) (by
    intro R S f
    apply GrpCat.hom_ext
    ext p : 1
    exact castPoint_natural n f p)

#print axioms integralRestrictedFunctor
#print axioms castPointGrpIso
#print axioms integralRestrictedNatIso

end CliffAuto.Representability.ExNormOneBaseChangeGroupFunctor
