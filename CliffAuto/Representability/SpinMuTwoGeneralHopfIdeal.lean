import CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Classification

/-!
# Scalar Hopf ideal for arbitrary integral matrix forms

For the scalar μ₂ subgroup of `CFq M` Spin, the closed-subgroup
classification supplies a Hopf ideal in the chosen abstract Spin
coordinates. This ideal cuts out the subgroup; it is not the coordinate
ring of the manuscript's quotient `Spin/μ₂`.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfIdeal

open SpinMuTwoGeneralRelative SpinMuTwoGeneralHopfPresentation
open SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar coordinate Hopf map is surjective because its spectrum is
the checked closed immersion. -/
theorem scalarHopfQ_surjective : Function.Surjective (scalarHopfQ M).hom := by
  apply (TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff
    (S := CommRingCat.of ℤ) (scalarHopfQ M)).mp
  have hclosed : TauCeti.closedSubgroupMorphismProperty
      (Spec (CommRingCat.of ℤ))
      (muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv) := by
    let P := TauCeti.closedSubgroupMorphismProperty (Spec (CommRingCat.of ℤ))
    have hrelative : P (scalarRelativeQ M) :=
      (TauCeti.closedSubgroupMorphismProperty_iff _ _).mpr
        (scalarRelativeQ_isClosedImmersion M)
    have hpre : P (muTwoHopfIso.hom ≫ scalarRelativeQ M) :=
      MorphismProperty.RespectsIso.precomp P muTwoHopfIso.hom _ hrelative
    exact MorphismProperty.RespectsIso.postcomp P (spinHopfIsoQ M).inv _ hpre
  have hmap :
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).map (scalarHopfQ M).op =
        muTwoHopfIso.hom ≫ scalarRelativeQ M ≫ (spinHopfIsoQ M).inv := by
    exact (AlgebraicGeometry.hopfSpec.fullyFaithful
      (R := CommRingCat.of ℤ)).map_preimage _
  rw [hmap]
  exact (TauCeti.closedSubgroupMorphismProperty_iff _ _).mp hclosed

/-- The kernel of the scalar coordinate Hopf map is a Hopf ideal. -/
noncomputable def scalarKernelIdealQ :
    TauCeti.HopfIdeal ℤ (spinHopfObjQ M).unop :=
  TauCeti.HopfIdeal.kerOfSurjective (scalarHopfQ M).hom
    (scalarHopfQ_surjective M)

/-- Quotienting Spin coordinates by this kernel recovers the scalar
subgroup's chosen Hopf coordinates. -/
noncomputable def scalarKernelQuotientIsoQ :
    TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop
      (scalarKernelIdealQ M) ≅ muTwoHopfObj.unop :=
  TauCeti.CommHopfAlgCat.quotientKerOfSurjectiveIso
    (scalarHopfQ M) (scalarHopfQ_surjective M)

/-- The scalar subgroup transported to the chosen Hopf spectrum. -/
noncomputable def scalarSubgroupAtHopfQ :
    TauCeti.ClosedSubgroupScheme
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)).obj
        (spinHopfObjQ M)) :=
  (TauCeti.ClosedSubgroupScheme.mapIso (spinHopfIsoQ M).symm)
    (scalarClosedSubgroupQ M)

/-- The classified Hopf ideal of the scalar subgroup. -/
noncomputable def scalarIdealQ :
    TauCeti.HopfIdeal ℤ (spinHopfObjQ M).unop :=
  OrderDual.ofDual
    ((TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup
      (spinHopfObjQ M).unop).symm (scalarSubgroupAtHopfQ M))

/-- The classified ideal cuts out the scalar subgroup exactly. -/
theorem scalarIdealQ_subgroup :
    TauCeti.CommHopfAlgCat.quotientClosedSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) =
      scalarSubgroupAtHopfQ M := by
  exact TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_apply_symm_apply
    (spinHopfObjQ M).unop (scalarSubgroupAtHopfQ M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdeal.scalarHopfQ_surjective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdeal.scalarIdealQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdeal.scalarIdealQ_subgroup

end CliffAuto.Representability.SpinMuTwoGeneralHopfIdeal
