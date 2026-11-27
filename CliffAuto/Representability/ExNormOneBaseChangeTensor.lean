import CliffAuto.Representability.ExNormOneBaseChangeNatural
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Tensor-product coordinates for the norm-one base change

For `L8290-example` (auto tex lines 7991–7996), the tensor product
`ℚ ⊗[ℤ] ℤ[x,y]/(y²-nx²-1)` has the same maps into every `ℚ`-algebra as
the rational coordinate ring. This is the algebraic universal property
underlying the asserted base change of affine schemes.
-/

namespace CliffAuto.Representability.ExNormOneBaseChangeTensor

open CategoryTheory
open CategoryTheory.Limits
open Opposite AlgebraicGeometry
open scoped TensorProduct
open CliffAuto.Representability.ExNormOneBaseChangeNatural

abbrev BaseCoord (n : ℤ) := ℚ ⊗[ℤ] IntegralCoord n

/-- Maps out of the tensor-product algebra are precisely ring maps out of
the integral coordinate algebra. -/
noncomputable def baseHomEquiv (n : ℤ) (R : CommAlgCat ℚ) :
    (BaseCoord n →ₐ[ℚ] R) ≃ (IntegralCoord n →+* R) :=
  (Algebra.TensorProduct.liftEquivRight ℤ ℚ (IntegralCoord n) R).symm.trans
    (RingHom.equivIntAlgHom (IntegralCoord n) R).symm

/-- The tensor-product and rational coordinate rings have equivalent
hom sets into every `ℚ`-algebra. -/
noncomputable def rationalHomEquiv (n : ℤ) (R : CommAlgCat ℚ) :
    (BaseCoord n →ₐ[ℚ] R) ≃
      (ExNormOneQCoord.Coord (n : ℚ) →ₐ[ℚ] R) :=
  (baseHomEquiv n R).trans
    (ExNormOneBaseChangePoints.coordinateHomEquiv n R)

/-- The tensor-product universal property commutes with changing the
target `ℚ`-algebra. -/
theorem baseHomEquiv_natural (n : ℤ) {R S : CommAlgCat ℚ}
    (f : R ⟶ S) (φ : BaseCoord n →ₐ[ℚ] R) :
    baseHomEquiv n S (f.hom.comp φ) =
      f.hom.toRingHom.comp (baseHomEquiv n R φ) := by
  apply RingHom.ext
  intro x
  rfl

/-- The rational coordinate comparison is natural in the target algebra. -/
theorem rationalHomEquiv_natural (n : ℤ) {R S : CommAlgCat ℚ}
    (f : R ⟶ S) (φ : BaseCoord n →ₐ[ℚ] R) :
    rationalHomEquiv n S (f.hom.comp φ) =
      f.hom.comp (rationalHomEquiv n R φ) := by
  change ExNormOneBaseChangePoints.coordinateHomEquiv n S
      (baseHomEquiv n S (f.hom.comp φ)) =
    f.hom.comp (ExNormOneBaseChangePoints.coordinateHomEquiv n R (baseHomEquiv n R φ))
  rw [baseHomEquiv_natural]
  exact ExNormOneBaseChangeNatural.coordinateHomEquiv_natural n f _

noncomputable abbrev baseObj (n : ℤ) : CommAlgCat ℚ :=
  CommAlgCat.of ℚ (BaseCoord n)

/-- The tensor-product and rational coordinate algebras represent naturally
isomorphic functors of points. -/
noncomputable def baseRationalPointIso (n : ℤ) :
    coyoneda.obj (op (baseObj n)) ≅
      coyoneda.obj (op (ExNormOneQCoord.coordObj (n : ℚ))) :=
  NatIso.ofComponents
    (fun R => Equiv.toIso
      ((show (baseObj n ⟶ R) ≃ (BaseCoord n →ₐ[ℚ] R) from
        ⟨fun f => f.hom, (fun g : BaseCoord n →ₐ[ℚ] R => CommAlgCat.ofHom g),
          fun _ => rfl, fun _ => rfl⟩).trans
        ((rationalHomEquiv n R).trans
          (show (ExNormOneQCoord.Coord (n : ℚ) →ₐ[ℚ] R) ≃
              (ExNormOneQCoord.coordObj (n : ℚ) ⟶ R) from
            ⟨(fun g : ExNormOneQCoord.Coord (n : ℚ) →ₐ[ℚ] R => CommAlgCat.ofHom g),
              fun f => f.hom, fun _ => rfl, fun _ => rfl⟩))))
    (by
      intro R S f
      ext φ
      simpa using congrArg CommAlgCat.ofHom (rationalHomEquiv_natural n f φ.hom))

/-- Co-Yoneda upgrades the natural equivalence of point functors to an
isomorphism of the representing algebra objects. -/
noncomputable def baseRationalOppIso (n : ℤ) :
    op (baseObj n) ≅ op (ExNormOneQCoord.coordObj (n : ℚ)) :=
  Coyoneda.fullyFaithful.preimageIso (baseRationalPointIso n)

/-- Rational scalar extension of the displayed integral coordinate ring
is isomorphic to the displayed rational coordinate ring. -/
noncomputable def baseRationalAlgEquiv (n : ℤ) :
    BaseCoord n ≃ₐ[ℚ] ExNormOneQCoord.Coord (n : ℚ) :=
  CommAlgCat.algEquivOfIso (baseRationalOppIso n).symm.unop

/-- The actual pullback of the integral affine scheme along
`Spec ℚ ⟶ Spec ℤ` is isomorphic to the rational coordinate scheme. -/
noncomputable def baseChangeSchemeIso (n : ℤ) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (IntegralCoord n)))) ≅
      Spec (CommRingCat.of (ExNormOneQCoord.Coord (n : ℚ))) :=
  (pullbackSpecIso ℤ ℚ (IntegralCoord n)) ≪≫
    Scheme.Spec.mapIso
      (((forget₂ (CommAlgCat ℚ) CommRingCat).mapIso
        (CommAlgCat.isoMk (baseRationalAlgEquiv n))).symm.op)

#print axioms baseHomEquiv
#print axioms rationalHomEquiv
#print axioms baseHomEquiv_natural
#print axioms rationalHomEquiv_natural
#print axioms baseRationalPointIso
#print axioms baseRationalOppIso
#print axioms baseRationalAlgEquiv
#print axioms baseChangeSchemeIso

end CliffAuto.Representability.ExNormOneBaseChangeTensor
