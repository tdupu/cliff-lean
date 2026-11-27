import CliffAuto.Representability.SpinMuTwoGeneralRelative
import CliffAuto.Representability.SpinMuTwoHopfPresentation

/-!
# Hopf coordinates for arbitrary integral matrix-form scalar μ₂

The relative Spin group of any `CFq M` and its scalar μ₂ subgroup are affine.
The Hopf-spectrum essential-image theorem gives chosen Hopf-coordinate
presentations and lifts the scalar subgroup map to a Hopf morphism.
This does not construct the quotient or compare the chosen coordinates with
the displayed polynomial presentation.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation

open SpinMuTwoGeneralRelative SpinMuTwoHopfPresentation
open SpinMuTwoRelative SpinMuTwoCoord

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The arbitrary matrix-form Spin group is in the image of Hopf spectrum. -/
theorem spinEssQ : F.essImage (spinRelativeQ M) := by
  apply AlgebraicGeometry.essImage_hopfSpec.mpr
  change IsAffine (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
  infer_instance

/-- A chosen Hopf-coordinate presentation of the arbitrary form's Spin group. -/
noncomputable def spinHopfObjQ : (_root_.CommHopfAlgCat ℤ)ᵒᵖ :=
  (spinEssQ M).witness

/-- Its Hopf spectrum represents the relative Spin group. -/
noncomputable def spinHopfIsoQ : F.obj (spinHopfObjQ M) ≅ spinRelativeQ M :=
  (spinEssQ M).getIso

/-- The scalar inclusion lifts to a morphism of chosen Hopf coordinates. -/
noncomputable def scalarHopfOpQ : muTwoHopfObj ⟶ spinHopfObjQ M :=
  (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
    (muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv)

/-- The coordinate Hopf morphism, in its usual contravariant orientation. -/
noncomputable def scalarHopfQ : (spinHopfObjQ M).unop ⟶ muTwoHopfObj.unop :=
  (scalarHopfOpQ M).unop

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation.spinEssQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation.scalarHopfQ

end CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation
