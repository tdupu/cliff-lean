import CliffAuto.Representability.SpinMuTwoCoinvariantPresentation
import CliffAuto.Representability.SpinMuTwoActionFiniteProjective
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Both maps of the scalar action relation are finite and fppf

For matrix-form `Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the source map of the affine scalar
action relation is a base change of the rank-two faithfully flat
scalar coordinate algebra. The inversion of the checked affine
equivalence relation exchanges its source and target. These are
finite locally free relation hypotheses for the affine quotient
route; they do not construct the quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionEquivRel
open SpinMuTwoActionFiniteProjective SpinMuTwoScalarQuotientFree
open SpinMuTwoFiniteFlat SpinMuTwoRoot
open SpinMuTwoCoinvariantsFinite
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev RawScalarCoord :=
  (SpinCoord M) ⧸ (scalarIdeal M).toIdeal

/-- The source coordinate map is finite. -/
theorem actionSource_finite : (actionSource M).Finite := by
  rw [actionSource_eq_algebraMap]
  exact RingHom.finite_algebraMap.mpr (moduleFinite_actionCoord M)

/-- The source coordinate map is faithfully flat. -/
theorem actionSource_faithfullyFlat : (actionSource M).FaithfullyFlat := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.FaithfullyFlat ℤ MuTwoCoord := moduleFaithfullyFlat_muTwoCoord
  letI : Module.FaithfullyFlat ℤ (RawScalarCoord M) :=
    Module.FaithfullyFlat.of_linearEquiv ℤ MuTwoCoord
      (scalarQuotientAlgEquiv M).symm.toLinearEquiv
  have h : Module.FaithfullyFlat (SpinCoord M) (actionCoord M) := by
    change Module.FaithfullyFlat (SpinCoord M)
      ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M))
    infer_instance
  rw [actionSource_eq_algebraMap, RingHom.faithfullyFlat_algebraMap_iff]
  exact h

/-- Inversion of the scalar affine equivalence relation exchanges
its coordinate source and target maps. -/
theorem actionTarget_eq_inversion_comp :
    actionTarget M =
      ((action_isSpecEquivRel M).inv : actionCoord M →+* actionCoord M).comp
        (actionSource M) := by
  ext x
  exact ((action_isSpecEquivRel M).inv_apply_left x).symm

/-- The scalar action target coordinate map is finite. -/
theorem actionTarget_finite : (actionTarget M).Finite := by
  rw [actionTarget_eq_inversion_comp]
  exact (action_isSpecEquivRel M).inv.finite.comp (actionSource_finite M)

/-- The scalar action target coordinate map is faithfully flat. -/
theorem actionTarget_faithfullyFlat : (actionTarget M).FaithfullyFlat := by
  rw [actionTarget_eq_inversion_comp]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (actionSource_faithfullyFlat M)
    (RingHom.FaithfullyFlat.of_bijective (action_isSpecEquivRel M).inv.bijective)

/-- The source coordinate map is finitely presented over the Noetherian
Spin coordinate ring. -/
theorem actionSource_finitePresentation :
    (actionSource M).FinitePresentation := by
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoord M
  letI : IsNoetherianRing (SpinCoord M) :=
    Algebra.FiniteType.isNoetherianRing ℤ (SpinCoord M)
  exact RingHom.FinitePresentation.of_finiteType.mp (actionSource_finite M).finiteType

/-- The target coordinate map is finitely presented as well. -/
theorem actionTarget_finitePresentation :
    (actionTarget M).FinitePresentation := by
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoord M
  letI : IsNoetherianRing (SpinCoord M) :=
    Algebra.FiniteType.isNoetherianRing ℤ (SpinCoord M)
  exact RingHom.FinitePresentation.of_finiteType.mp (actionTarget_finite M).finiteType

#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionSource_finite
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionSource_faithfullyFlat
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionTarget_eq_inversion_comp
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionTarget_finite
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionTarget_faithfullyFlat
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionSource_finitePresentation
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat.actionTarget_finitePresentation

end CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat
