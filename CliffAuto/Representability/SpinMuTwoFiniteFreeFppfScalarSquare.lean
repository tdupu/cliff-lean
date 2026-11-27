import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup
import CliffAuto.Representability.SpinMuTwoFiniteFreeScalarSquare

/-!
# Scalar subgroup square on the affine fppf presheaf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the original
finite-free scalar μ₂ inclusion commutes with the chosen-basis Spin group
comparison after restriction to affine test schemes and universe lift.
This is the group-valued presheaf square needed to transport the
matrix-form affine-fppf quotient sequence.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Module

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarSquare

open SpinMuTwoFunctor SpinMuTwoGeneralFunctor
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinFunctorIso
open SpinMuTwoFiniteFreeScalarSquare SpinMuTwoFiniteFreeFppfGroup

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- Scalar μ₂ inclusion for the original finite-free Spin point presheaf. -/
noncomputable def finiteFreeScalarAffinePresheafMap
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    ((ringOfAffineSite ⋙ rootsFunctor) ⋙ GrpCat.uliftFunctor.{1, 0}) ⟶
    ((ringOfAffineSite ⋙ (finiteFreeFamily b q M hM).spinFunctor) ⋙
      GrpCat.uliftFunctor.{1, 0}) :=
  Functor.whiskerRight
    (Functor.whiskerLeft ringOfAffineSite
      (scalarNatCF (finiteFreeFamily b q M hM)))
    GrpCat.uliftFunctor.{1, 0}

/-- Scalar μ₂ inclusion for the chosen matrix-model Spin point presheaf. -/
noncomputable def matrixScalarAffinePresheafMap
    (M : Matrix (Fin m) (Fin m) ℤ) :
    ((ringOfAffineSite ⋙ rootsFunctor) ⋙ GrpCat.uliftFunctor.{1, 0}) ⟶
    ((ringOfAffineSite ⋙ (CFq M).spinFunctor) ⋙
      GrpCat.uliftFunctor.{1, 0}) :=
  Functor.whiskerRight
    (Functor.whiskerLeft ringOfAffineSite (scalarNatCF (CFq M)))
    GrpCat.uliftFunctor.{1, 0}

/-- The scalar subgroup square commutes as a group-valued natural
transformation on the affine fppf site. -/
theorem finiteFreeScalarAffinePresheafMap_comp
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    finiteFreeScalarAffinePresheafMap b q M hM ≫
        (finiteFreeSpinAffineGroupPresheafIso b q M hM).hom =
      matrixScalarAffinePresheafMap M := by
  change
    Functor.whiskerRight
        (Functor.whiskerLeft ringOfAffineSite
          (scalarNatCF (finiteFreeFamily b q M hM)))
        GrpCat.uliftFunctor.{1, 0} ≫
      Functor.whiskerRight
        (Functor.whiskerLeft ringOfAffineSite
          (spinFunctorIso b q M hM).hom)
        GrpCat.uliftFunctor.{1, 0} =
      Functor.whiskerRight
        (Functor.whiskerLeft ringOfAffineSite (scalarNatCF (CFq M)))
        GrpCat.uliftFunctor.{1, 0}
  rw [← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp,
    scalarNatCF_comp_spinFunctorIso]

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarSquare.finiteFreeScalarAffinePresheafMap
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarSquare.matrixScalarAffinePresheafMap
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarSquare.finiteFreeScalarAffinePresheafMap_comp

end CliffAuto.Representability.SpinMuTwoFiniteFreeFppfScalarSquare
