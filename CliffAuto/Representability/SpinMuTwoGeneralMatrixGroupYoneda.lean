import CliffAuto.Representability.SpinMuTwoFiniteFreeFppfGroup

/-!
# Matrix-form Spin group points on the affine fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), restrict the
group-valued Yoneda representation of matrix-form Spin to affine
test schemes over `Spec ℤ`. The `Γ(Spec A) ≅ A` comparison identifies
it with the matrix-form Spin point presheaf used for finite-free forms.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda

open SpinMuTwoGeneralFunctor SpinMuTwoFiniteFreeFppfGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The represented matrix-form Spin group scheme has the original
group-valued Spin point functor on all test schemes. -/
noncomputable def matrixSpinGroupYonedaIso :
    (yonedaGrp (C := Scheme)).obj (spinGrpQ M) ≅
      Scheme.Γ ⋙ (CFq M).spinFunctor := by
  letI := spinGroupScheme M
  exact yonedaGrpObjIsoOfRepresentableBy
    (Spec (coordRing ((CFq M).spinPolys (CFq M).idElem)))
    (Scheme.Γ ⋙ (CFq M).spinFunctor)
    (specRepresentableBy _ _ (CFq M).spinIso)

noncomputable abbrev affineTestScheme :=
  ringOfAffineSite ⋙ Scheme.Spec.rightOp

/-- On affine fppf test schemes, the group-valued Yoneda points of
matrix-form Spin are the original matrix-form Spin point presheaf. -/
noncomputable def matrixSpinAffineGroupPresheafIso :
    affineTestScheme ⋙ (yonedaGrp (C := Scheme)).obj (spinGrpQ M) ≅
      ringOfAffineSite ⋙ (CFq M).spinFunctor := by
  let e₁ := Functor.isoWhiskerLeft affineTestScheme
    (matrixSpinGroupYonedaIso M)
  let e₂ := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft ringOfAffineSite Scheme.SpecΓIdentity)
    (CFq M).spinFunctor
  exact e₁ ≪≫ e₂

#print axioms CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda.matrixSpinGroupYonedaIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda.matrixSpinAffineGroupPresheafIso

end CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda
