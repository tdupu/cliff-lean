import CliffAuto.Representability.SpinMuTwoHopfPresentation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Classification

/-!
# The Hopf ideal of scalar μ₂ in matrix-form Spin

For `thm:short-exact-sequence` (auto-tex L3594–L3614), Tau Ceti's
classification of closed subgroups of affine group schemes recovers a
Hopf ideal from the already verified relative closed subgroup. The ambient
Hopf algebra is a chosen abstract presentation. Normality and the quotient
claims are separate obligations.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoHopfIdeal

open SpinMuTwoRelative SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The Hopf-coordinate map of the scalar closed immersion is surjective.
The coordinates are the chosen abstract presentations. -/
theorem scalarHopf_surjective : Function.Surjective (scalarHopf M).hom := by
  apply (TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff
    (S := CommRingCat.of ℤ) (scalarHopf M)).mp
  have hclosed : TauCeti.closedSubgroupMorphismProperty
      (Spec (CommRingCat.of ℤ))
      (muTwoHopfIso.hom ≫ scalarRelative M ≫ (spinHopfIso M).inv) := by
    let P := TauCeti.closedSubgroupMorphismProperty (Spec (CommRingCat.of ℤ))
    have hrelative : P (scalarRelative M) :=
      (TauCeti.closedSubgroupMorphismProperty_iff _ _).mpr
        (scalarRelative_isClosedImmersion M)
    have hpre : P (muTwoHopfIso.hom ≫ scalarRelative M) :=
      MorphismProperty.RespectsIso.precomp P muTwoHopfIso.hom _ hrelative
    exact MorphismProperty.RespectsIso.postcomp P (spinHopfIso M).inv _ hpre
  have hmap :
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map (scalarHopf M).op =
        muTwoHopfIso.hom ≫ scalarRelative M ≫ (spinHopfIso M).inv := by
    exact (AlgebraicGeometry.hopfSpec.fullyFaithful
      (R := CommRingCat.of ℤ)).map_preimage _
  rw [hmap]
  exact (TauCeti.closedSubgroupMorphismProperty_iff _ _).mp hclosed

/-- The Hopf ideal given by the kernel of the surjective scalar
coordinate map in the chosen abstract presentation. -/
noncomputable def scalarKernelIdeal : TauCeti.HopfIdeal ℤ (spinHopfObj M).unop :=
  TauCeti.HopfIdeal.kerOfSurjective (scalarHopf M).hom
    (scalarHopf_surjective M)

/-- Quotienting the chosen Spin Hopf algebra by that kernel recovers the
chosen scalar μ₂ Hopf algebra. This is a coordinate-algebra quotient, not the
manuscript's quotient `Spin/μ₂`. -/
noncomputable def scalarKernelQuotientIso :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop
      (scalarKernelIdeal M) ≅ muTwoHopfObj.unop :=
  TauCeti.CommHopfAlgCat.quotientKerOfSurjectiveIso
    (scalarHopf M) (scalarHopf_surjective M)

/-- Transport the scalar closed subgroup through the chosen Hopf-spectrum
presentation of the ambient Spin group scheme. -/
noncomputable def scalarSubgroupAtHopf :
    TauCeti.ClosedSubgroupScheme
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).obj (spinHopfObj M)) :=
  (TauCeti.ClosedSubgroupScheme.mapIso (spinHopfIso M).symm)
    (scalarClosedSubgroup M)

/-- The Hopf ideal cutting out the scalar μ₂ closed subgroup of the
chosen matrix-form Spin Hopf algebra. -/
noncomputable def scalarIdeal : TauCeti.HopfIdeal ℤ (spinHopfObj M).unop :=
  OrderDual.ofDual
    ((TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup
      (spinHopfObj M).unop).symm (scalarSubgroupAtHopf M))

/-- The ideal recovered by classification cuts out the transported scalar
closed subgroup exactly. -/
theorem scalarIdeal_subgroup :
    TauCeti.CommHopfAlgCat.quotientClosedSubgroup
        (spinHopfObj M).unop (scalarIdeal M) =
      scalarSubgroupAtHopf M := by
  exact TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_apply_symm_apply
    (spinHopfObj M).unop (scalarSubgroupAtHopf M)

#print axioms CliffAuto.Representability.SpinMuTwoHopfIdeal.scalarIdeal
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdeal.scalarIdeal_subgroup
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdeal.scalarHopf_surjective
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdeal.scalarKernelIdeal
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdeal.scalarKernelQuotientIso

end CliffAuto.Representability.SpinMuTwoHopfIdeal
