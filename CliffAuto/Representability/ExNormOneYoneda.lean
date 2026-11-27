import CliffAuto.Representability.ExNormOneRationalFunctor
import CliffAuto.Representability.ExNormOneQCoord
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Yoneda bridge for the rational norm-one example

For `L8290-example` (auto tex lines 7991–7996), the rational norm-one
point functors are naturally isomorphic. If each functor is represented by a
specified `ℚ`-algebra, the co-Yoneda embedding turns that natural isomorphism
into an isomorphism of the coordinate algebras, and `algSpec` turns it into an
isomorphism of affine schemes over `Spec ℚ`.

The general Yoneda bridge has explicit representation hypotheses. Below it
is instantiated using `ExNormOneQCoord.pointIso`, producing an actual
isomorphism of the rational coordinate schemes. Compatibility with the
group-object structure and comparison with integral base change remain.
-/

namespace CliffAuto.Representability.ExNormOneYoneda

open CategoryTheory Opposite AlgebraicGeometry
open CliffAuto.Representability.ExNormOneRationalFunctor
open CliffAuto.Representability.ExNormOneQCoord

universe u

/-- Forgetting the group structure of the rational point-functor isomorphism. -/
noncomputable def rationalPointTypeIso (n a : ℚ) (ha : a ≠ 0) :
    pointFunctor.{u} (n * a ^ 2) ⋙ forget GrpCat.{u} ≅
      pointFunctor.{u} n ⋙ forget GrpCat.{u} :=
  Functor.isoWhiskerRight (rescaleNatIso n a ha) (forget GrpCat.{u})

/-- Co-Yoneda gives an isomorphism of any two algebras representing the
respective rational point functors. -/
noncomputable def representedOppIso (n a : ℚ) (ha : a ≠ 0)
    (A B : CommAlgCat.{u} ℚ)
    (eA : coyoneda.obj (op A) ≅ pointFunctor.{u} (n * a ^ 2) ⋙ forget GrpCat.{u})
    (eB : coyoneda.obj (op B) ≅ pointFunctor.{u} n ⋙ forget GrpCat.{u}) :
    op A ≅ op B :=
  Coyoneda.fullyFaithful.preimageIso (eA ≪≫ rationalPointTypeIso n a ha ≪≫ eB.symm)

/-- Under the same representation hypotheses, the affine schemes over `Spec ℚ`
are isomorphic. This is the underlying scheme map; the group compatibility
is not supplied by this declaration. -/
noncomputable def representedAffineSchemeIso (n a : ℚ) (ha : a ≠ 0)
    (A B : CommAlgCat ℚ)
    (eA : coyoneda.obj (op A) ≅ pointFunctor.{0} (n * a ^ 2) ⋙ forget GrpCat.{0})
    (eB : coyoneda.obj (op B) ≅ pointFunctor.{0} n ⋙ forget GrpCat.{0}) :
    (algSpec (CommRingCat.of ℚ)).obj (op A) ≅
      (algSpec (CommRingCat.of ℚ)).obj (op B) :=
  (algSpec (CommRingCat.of ℚ)).mapIso (representedOppIso n a ha A B eA eB)

/-- The rational coordinate schemes `Spec ℚ[x,y]/(y²-na²x²-1)` and
`Spec ℚ[x,y]/(y²-nx²-1)` are isomorphic over `Spec ℚ` for `a ≠ 0`.
This is the underlying affine-scheme isomorphism; the identification with the
base changes of the displayed integral models and group compatibility remain
separate obligations for `L8290-example`. -/
noncomputable def rationalCoordSchemeIso (n a : ℚ) (ha : a ≠ 0) :
    (algSpec (CommRingCat.of ℚ)).obj (op (coordObj (n * a ^ 2))) ≅
      (algSpec (CommRingCat.of ℚ)).obj (op (coordObj n)) :=
  representedAffineSchemeIso n a ha (coordObj (n * a ^ 2)) (coordObj n)
    (ExNormOneQCoord.pointIso (n * a ^ 2)) (ExNormOneQCoord.pointIso n)

/-- The contravariant coordinate-algebra isomorphism underlying rational
rescaling: from the `n` coordinate algebra to the `na²` coordinate algebra. -/
noncomputable def rationalCoordAlgEquiv (n a : ℚ) (ha : a ≠ 0) :
    Coord n ≃ₐ[ℚ] Coord (n * a ^ 2) :=
  CommAlgCat.algEquivOfIso
    (representedOppIso n a ha (coordObj (n * a ^ 2)) (coordObj n)
      (ExNormOneQCoord.pointIso (n * a ^ 2)) (ExNormOneQCoord.pointIso n)).unop

#print axioms rationalPointTypeIso
#print axioms representedOppIso
#print axioms representedAffineSchemeIso
#print axioms rationalCoordSchemeIso
#print axioms rationalCoordAlgEquiv

end CliffAuto.Representability.ExNormOneYoneda
