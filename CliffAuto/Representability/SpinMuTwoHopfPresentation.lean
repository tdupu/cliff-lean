import CliffAuto.Representability.SpinMuTwoRelative

/-!
# Abstract Hopf coordinates for the scalar μ₂ inclusion

For `thm:short-exact-sequence` (auto-tex L3594–L3614), both relative group
schemes in the scalar inclusion are affine. Mathlib's essential-image theorem
therefore supplies Hopf-coordinate presentations, and full faithfulness
recovers a morphism of Hopf algebras from the represented group morphism.
These chosen coordinates are not yet identified with the displayed Clifford
coordinate ring and `ℤ[t]/(t²-1)`.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoHopfPresentation

open SpinMuTwoRelative SpinMuTwoCoord

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The represented scalar μ₂ group belongs to the essential image of
the Hopf-spectrum functor. -/
theorem muTwoEss : F.essImage muTwoRelative := by
  apply AlgebraicGeometry.essImage_hopfSpec.mpr
  change IsAffine (Spec (CommRingCat.of MuTwoCoord))
  infer_instance

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The represented matrix-form Spin group belongs to the essential image
of the Hopf-spectrum functor. -/
theorem spinEss : F.essImage (spinRelative M) := by
  apply AlgebraicGeometry.essImage_hopfSpec.mpr
  change IsAffine (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
  infer_instance

/-- A chosen Hopf-coordinate presentation of scalar μ₂. -/
noncomputable def muTwoHopfObj : (_root_.CommHopfAlgCat ℤ)ᵒᵖ :=
  muTwoEss.witness

/-- A chosen Hopf-coordinate presentation of the matrix-form Spin scheme. -/
noncomputable def spinHopfObj : (_root_.CommHopfAlgCat ℤ)ᵒᵖ :=
  (spinEss M).witness

/-- The chosen μ₂ Hopf spectrum represents the relative scalar group. -/
noncomputable def muTwoHopfIso : F.obj muTwoHopfObj ≅ muTwoRelative :=
  muTwoEss.getIso

/-- The chosen Spin Hopf spectrum represents the relative Spin group. -/
noncomputable def spinHopfIso : F.obj (spinHopfObj M) ≅ spinRelative M :=
  (spinEss M).getIso

/-- The scalar inclusion induces a morphism between the chosen Hopf
coordinate algebras, in the contravariant direction. -/
noncomputable def scalarHopfOp : muTwoHopfObj ⟶ spinHopfObj M :=
  (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
    (muTwoHopfIso.hom ≫ scalarRelative M ≫ (spinHopfIso M).inv)

/-- The same map oriented as a morphism of commutative Hopf algebras. -/
noncomputable def scalarHopf : (spinHopfObj M).unop ⟶ muTwoHopfObj.unop :=
  (scalarHopfOp M).unop

#print axioms CliffAuto.Representability.SpinMuTwoHopfPresentation.scalarHopf

end CliffAuto.Representability.SpinMuTwoHopfPresentation
