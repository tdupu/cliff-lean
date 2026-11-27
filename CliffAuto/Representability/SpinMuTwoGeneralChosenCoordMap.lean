import CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso
import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentral
import CliffAuto.Representability.SpinMuTwoGeneralGroupMapUnderlying

/-!
# Chosen and displayed scalar maps for arbitrary integral forms

The scalar Hopf-coordinate map and explicit `CFq M` scalar coordinate
map induce the same underlying affine scheme map after the checked
coordinate isomorphisms. This is a scheme-coordinate comparison; the
Hopf-structure comparison is separate.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGeneralChosenCoordMap

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdealCentral
open SpinMuTwoHopfPresentation
open SpinMuTwoGeneralChosenCoordIso SpinMuTwoChosenCoordIso
open SpinMuTwoGeneralGroupMapUnderlying SpinMuTwoGeneralFunctor
open SpinMuTwoGeneralRelative SpinMuTwoGeneralCoord

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The scalar maps commute with the chosen and displayed underlying
scheme-coordinate comparisons. -/
theorem scalarSpecQ_comm :
    chosenSpecIso.hom ≫ Spec.map (scalarCoordHomCF (CFq M)) =
      (F.map (scalarHopfQ M).op).hom.hom.left ≫
        (chosenSpinSpecIsoQ M).hom := by
  rw [← scalarGrpHomQ_hom_eq M, scalarHopfQ_hopfSpec_map M]
  change
    muTwoHopfIso.hom.hom.hom.left ≫ (scalarRelativeQ M).hom.hom.left =
      ((muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv).hom.hom.left) ≫
        (spinHopfIsoQ M).hom.hom.hom.left
  have hcancel := congrArg
    (fun f : spinRelativeQ M ⟶ spinRelativeQ M => f.hom.hom.left)
    (Iso.inv_hom_id (spinHopfIsoQ M))
  change (spinHopfIsoQ M).inv.hom.hom.left ≫
    (spinHopfIsoQ M).hom.hom.hom.left = 𝟙 _ at hcancel
  simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    hcancel, Category.comp_id]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralChosenCoordMap.scalarSpecQ_comm

end CliffAuto.Representability.SpinMuTwoGeneralChosenCoordMap
