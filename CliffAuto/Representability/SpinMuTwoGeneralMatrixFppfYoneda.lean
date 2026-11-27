import CliffAuto.Representability.SpinMuTwoGeneralMatrixGroupYoneda

/-!
# Matrix-form Spin affine-fppf Yoneda group

For `thm:short-exact-sequence` (auto-tex L3594–L3614), sheafify the
checked affine-site group-valued Yoneda comparison. This gives a
group-object isomorphism between the represented matrix-form Spin
presheaf and its original point-presheaf model on the affine fppf site.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda

open TauCeti SpinMuTwoGeneralFunctor SpinMuTwoFiniteFreeFppfGroup
open SpinMuTwoGeneralMatrixGroupYoneda

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev S := presheafToSheaf J (Type 1)

/-- Affine-fppf group sheaf of the restricted represented matrix Spin
group scheme's Yoneda presheaf. -/
noncomputable def matrixSpinFppfYonedaGroup : Grp (Sheaf J (Type 1)) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.obj
    (CommHopfAlgCat.groupFunctorGrp
      ((affineTestScheme ⋙ (yonedaGrp (C := Scheme)).obj (spinGrpQ M)) ⋙
        GrpCat.uliftFunctor.{1, 0}))

/-- The represented affine Spin group and its original matrix-form
point functor yield isomorphic affine-fppf group sheaves. -/
noncomputable def matrixSpinFppfYonedaIso :
    matrixSpinFppfYonedaGroup M ≅
      S.mapGrp.obj
        (CommHopfAlgCat.groupFunctorGrp
          ((ringOfAffineSite ⋙ (CFq M).spinFunctor) ⋙
            GrpCat.uliftFunctor.{1, 0})) := by
  letI : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S
  exact S.mapGrp.mapIso
    (CommHopfAlgCat.groupFunctorGrpIso
      (Functor.isoWhiskerRight (matrixSpinAffineGroupPresheafIso M)
        GrpCat.uliftFunctor.{1, 0}))

#print axioms CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda.matrixSpinFppfYonedaGroup
#print axioms CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda.matrixSpinFppfYonedaIso

end CliffAuto.Representability.SpinMuTwoGeneralMatrixFppfYoneda
