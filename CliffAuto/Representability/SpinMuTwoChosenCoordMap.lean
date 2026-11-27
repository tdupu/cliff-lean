import CliffAuto.Representability.SpinChosenCoordIso
import CliffAuto.Representability.SpinMuTwoHopfIdealCentral
import CliffAuto.Representability.SpinMuTwoGroupMapUnderlying

/-!
# Compare the scalar maps in chosen and displayed coordinates

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen
Hopf-coordinate scalar map and the displayed `scalarCoordHom` induce the
same underlying scheme map after the previously checked coordinate
isomorphisms. The corresponding Hopf-structure comparison is separate.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoChosenCoordMap

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdealCentral
open SpinMuTwoChosenCoordIso SpinChosenCoordIso
open SpinMuTwoGroupMapUnderlying SpinMuTwoGroupMap SpinMuTwoRelative
open SpinMuTwoCoord

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The scalar map commutes with the two underlying scheme-coordinate
comparisons. -/
theorem scalarSpec_comm :
    chosenSpecIso.hom ≫ Spec.map (scalarCoordHom M) =
      (F.map (scalarHopf M).op).hom.hom.left ≫
        (chosenSpinSpecIso M).hom := by
  rw [← scalarGrpHom_hom_eq M, scalarHopf_hopfSpec_map M]
  change
    muTwoHopfIso.hom.hom.hom.left ≫ (scalarRelative M).hom.hom.left =
      ((muTwoHopfIso.hom ≫ scalarRelative M ≫ (spinHopfIso M).inv).hom.hom.left) ≫
        (spinHopfIso M).hom.hom.hom.left
  have hcancel := congrArg
    (fun f : spinRelative M ⟶ spinRelative M => f.hom.hom.left)
    (Iso.inv_hom_id (spinHopfIso M))
  change (spinHopfIso M).inv.hom.hom.left ≫
    (spinHopfIso M).hom.hom.hom.left = 𝟙 _ at hcancel
  simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    hcancel, Category.comp_id]

#print axioms CliffAuto.Representability.SpinMuTwoChosenCoordMap.scalarSpec_comm

end CliffAuto.Representability.SpinMuTwoChosenCoordMap
