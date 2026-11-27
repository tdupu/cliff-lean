import CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel
import CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientFree
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite projectivity of the scalar action coordinate algebra

For every integral matrix form in `thm:short-exact-sequence`
(auto-tex L3594–L3614), base change of the finite free
scalar coordinates makes the action relation's coordinate
algebra finite projective over Spin through its source map. These
are the hypotheses of Tau Ceti's invariant-integrality theorem.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralScalarQuotientFree
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)
private noncomputable abbrev RawScalarCoord :=
  (SpinCoord M) ⧸ (scalarIdealQ M).toIdeal

/-- The generic scalar action source map is its tensor-product algebra map. -/
theorem actionSourceQ_eq_algebraMap :
    actionSourceQ M = algebraMap (SpinCoord M) (actionCoordQ M) := by
  rfl

/-- The generic action coordinate algebra is free over the Spin coordinate algebra. -/
theorem moduleFree_actionCoordQ : Module.Free (SpinCoord M) (actionCoordQ M) := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI scalarModule : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.Free ℤ (RawScalarCoord M) := by
    have hmod : (AddCommGroup.toIntModule _ : Module ℤ (RawScalarCoord M)) =
        scalarModule := Subsingleton.elim _ _
    exact hmod ▸ moduleFree_scalarQuotientQ M
  change Module.Free (SpinCoord M) ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M))
  infer_instance

/-- The generic action coordinate algebra is finite over the Spin coordinate algebra. -/
theorem moduleFinite_actionCoordQ : Module.Finite (SpinCoord M) (actionCoordQ M) := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI scalarModule : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.Finite ℤ (RawScalarCoord M) := by
    have hmod : (AddCommGroup.toIntModule _ : Module ℤ (RawScalarCoord M)) =
        scalarModule := Subsingleton.elim _ _
    exact hmod ▸ moduleFinite_scalarQuotientQ M
  change Module.Finite (SpinCoord M) ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M))
  infer_instance

/-- The generic action coordinate algebra is projective over the Spin coordinate algebra. -/
theorem moduleProjective_actionCoordQ : Module.Projective (SpinCoord M) (actionCoordQ M) := by
  letI : Module.Free (SpinCoord M) (actionCoordQ M) := moduleFree_actionCoordQ M
  infer_instance

/-- The Spin coordinate algebra is integral over the equalizer of the
generic scalar action source and target maps. This is the invariant-ring
integrality step of the finite locally free quotient route, not yet
affine quotient representability. -/
theorem actionInvariant_isIntegral :
    Algebra.IsIntegral
      ((algebraMap (SpinCoord M) (actionCoordQ M)).eqLocus (actionTargetQ M))
      (SpinCoord M) := by
  letI : Module.Finite (SpinCoord M) (actionCoordQ M) := moduleFinite_actionCoordQ M
  letI : Module.Projective (SpinCoord M) (actionCoordQ M) :=
    moduleProjective_actionCoordQ M
  have h : (algebraMap (SpinCoord M) (actionCoordQ M)).IsSpecEquivRel
      (actionTargetQ M) := by
    rw [← actionSourceQ_eq_algebraMap]
    exact SpinMuTwoGeneralActionEquivRel.actionQ_isSpecEquivRel M
  exact h.isIntegral

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective.actionSourceQ_eq_algebraMap
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective.moduleFree_actionCoordQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective.moduleFinite_actionCoordQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective.moduleProjective_actionCoordQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective.actionInvariant_isIntegral

end CliffAuto.Representability.SpinMuTwoGeneralActionFiniteProjective
