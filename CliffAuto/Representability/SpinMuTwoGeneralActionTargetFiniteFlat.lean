import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPresentation
import CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Both maps of the scalar action relation are finite and fppf

For every integral matrix form in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the source map of the generic affine scalar
action relation is a base change of the rank-two faithfully flat
scalar coordinate algebra. The inversion of the checked affine
equivalence relation exchanges its source and target. These are
finite locally free relation hypotheses for the affine quotient
route; they do not construct the quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionEquivRel
open SpinMuTwoGeneralActionFiniteProjective SpinMuTwoGeneralScalarQuotientFree
open SpinMuTwoFiniteFlat SpinMuTwoRoot
open SpinMuTwoGeneralCoinvariantsFinite
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev RawScalarCoord :=
  (SpinCoord M) ⧸ (scalarIdealQ M).toIdeal

/-- The source coordinate map is finite. -/
theorem actionSourceQ_finite : (actionSourceQ M).Finite := by
  rw [actionSourceQ_eq_algebraMap]
  exact RingHom.finite_algebraMap.mpr (moduleFinite_actionCoordQ M)

/-- The source coordinate map is faithfully flat. -/
theorem actionSourceQ_faithfullyFlat : (actionSourceQ M).FaithfullyFlat := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.FaithfullyFlat ℤ MuTwoCoord := moduleFaithfullyFlat_muTwoCoord
  letI : Module.FaithfullyFlat ℤ (RawScalarCoord M) :=
    Module.FaithfullyFlat.of_linearEquiv ℤ MuTwoCoord
      (scalarQuotientQAlgEquiv M).symm.toLinearEquiv
  have h : Module.FaithfullyFlat (SpinCoord M) (actionCoordQ M) := by
    change Module.FaithfullyFlat (SpinCoord M)
      ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M))
    infer_instance
  rw [actionSourceQ_eq_algebraMap, RingHom.faithfullyFlat_algebraMap_iff]
  exact h

/-- Inversion of the scalar affine equivalence relation exchanges
its coordinate source and target maps. -/
theorem actionTargetQ_eq_inversion_comp :
    actionTargetQ M =
      ((actionQ_isSpecEquivRel M).inv : actionCoordQ M →+* actionCoordQ M).comp
        (actionSourceQ M) := by
  ext x
  exact ((actionQ_isSpecEquivRel M).inv_apply_left x).symm

/-- The scalar action target coordinate map is finite. -/
theorem actionTargetQ_finite : (actionTargetQ M).Finite := by
  rw [actionTargetQ_eq_inversion_comp]
  exact (actionQ_isSpecEquivRel M).inv.finite.comp (actionSourceQ_finite M)

/-- The scalar action target coordinate map is faithfully flat. -/
theorem actionTargetQ_faithfullyFlat : (actionTargetQ M).FaithfullyFlat := by
  rw [actionTargetQ_eq_inversion_comp]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (actionSourceQ_faithfullyFlat M)
    (RingHom.FaithfullyFlat.of_bijective (actionQ_isSpecEquivRel M).inv.bijective)

/-- The source coordinate map is finitely presented over the Noetherian
Spin coordinate ring. -/
theorem actionSourceQ_finitePresentation :
    (actionSourceQ M).FinitePresentation := by
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoordQ M
  letI : IsNoetherianRing (SpinCoord M) :=
    Algebra.FiniteType.isNoetherianRing ℤ (SpinCoord M)
  exact RingHom.FinitePresentation.of_finiteType.mp (actionSourceQ_finite M).finiteType

/-- The target coordinate map is finitely presented as well. -/
theorem actionTargetQ_finitePresentation :
    (actionTargetQ M).FinitePresentation := by
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoordQ M
  letI : IsNoetherianRing (SpinCoord M) :=
    Algebra.FiniteType.isNoetherianRing ℤ (SpinCoord M)
  exact RingHom.FinitePresentation.of_finiteType.mp (actionTargetQ_finite M).finiteType

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionSourceQ_finite
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionSourceQ_faithfullyFlat
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionTargetQ_eq_inversion_comp
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionTargetQ_finite
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionTargetQ_faithfullyFlat
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionSourceQ_finitePresentation
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat.actionTargetQ_finitePresentation

end CliffAuto.Representability.SpinMuTwoGeneralActionTargetFiniteFlat
