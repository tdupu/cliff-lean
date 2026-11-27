import CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso
import CliffAuto.Representability.SpinMuTwoHopfPresentation

/-!
# Scalar map square for chosen Hopf and matrix-form group schemes

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
Hopf-coordinate scalar μ₂ map is the original matrix-form scalar
group-scheme map after forgetting the terminal base `Spec ℤ`.
This identifies the subgroup map used by the affine-fppf quotient
construction with the represented scalar map.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralRelative
open SpinMuTwoGeneralChosenGroupIso SpinMuTwoGeneralFunctor
open SpinMuTwoHopfPresentation SpinMuTwoRelative SpinMuTwoGroupMap

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)
private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- Chosen Hopf μ₂ agrees as an absolute group scheme with the
original represented scalar group scheme. -/
noncomputable def chosenHopfMuTwoToMuTwoGrpIso :
    E.functor.mapGrp.obj (F.obj muTwoHopfObj) ≅ muTwoGrp := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  exact (E.functor.mapGrp).mapIso muTwoHopfIso ≪≫
    (E.mapGrp).counitIso.app muTwoGrp

set_option backward.isDefEq.respectTransparency false in
/-- The chosen Hopf-coordinate scalar map commutes with the original
matrix-form scalar group-scheme map under the checked comparisons. -/
theorem chosenScalarSquare :
    E.functor.mapGrp.map (F.map (scalarHopfQ M).op) ≫
        (chosenHopfToSpinGrpQIso M).hom =
      chosenHopfMuTwoToMuTwoGrpIso.hom ≫ scalarGrpHomQ M := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  have hmap : F.map (scalarHopfQ M).op =
      muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv := by
    exact (AlgebraicGeometry.hopfSpec.fullyFaithful
      (R := CommRingCat.of ℤ)).map_preimage _
  rw [hmap]
  change E.functor.mapGrp.map
      (muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv) ≫
        (E.functor.mapGrp.map (spinHopfIsoQ M).hom ≫
          (E.mapGrp).counitIso.hom.app (spinGrpQ M)) =
      (E.functor.mapGrp.map muTwoHopfIso.hom ≫
        (E.mapGrp).counitIso.hom.app muTwoGrp) ≫ scalarGrpHomQ M
  rw [← Category.assoc, ← Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Functor.map_comp, Category.assoc]
  have hnat := (E.mapGrp).counitIso.hom.naturality (scalarGrpHomQ M)
  change E.functor.mapGrp.map (scalarRelativeQ M) ≫
      (E.mapGrp).counitIso.hom.app (spinGrpQ M) =
        (E.mapGrp).counitIso.hom.app muTwoGrp ≫ scalarGrpHomQ M at hnat
  rw [hnat]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare.chosenHopfMuTwoToMuTwoGrpIso
#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare.chosenScalarSquare

end CliffAuto.Representability.SpinMuTwoGeneralChosenScalarSquare
