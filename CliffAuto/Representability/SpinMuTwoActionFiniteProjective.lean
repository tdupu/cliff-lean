import CliffAuto.Representability.SpinMuTwoActionEquivRel
import CliffAuto.Representability.SpinMuTwoScalarQuotientFree
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite projectivity of the scalar action coordinate algebra

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), base change of the finite free
scalar coordinates should make the action relation's coordinate
algebra finite projective over Spin through its source map. These
are the hypotheses of Tau Ceti's invariant-integrality theorem.
-/

namespace CliffAuto.Representability.SpinMuTwoActionFiniteProjective

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoScalarQuotientFree
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)
private noncomputable abbrev RawScalarCoord :=
  (SpinCoord M) ⧸ (scalarIdeal M).toIdeal

/-- The chosen scalar action source map is its tensor-product algebra map. -/
theorem actionSource_eq_algebraMap :
    actionSource M = algebraMap (SpinCoord M) (actionCoord M) := by
  rfl

/-- The action coordinate algebra is free over the Spin coordinate algebra. -/
theorem moduleFree_actionCoord : Module.Free (SpinCoord M) (actionCoord M) := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI scalarModule : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.Free ℤ (RawScalarCoord M) := by
    have hmod : (AddCommGroup.toIntModule _ : Module ℤ (RawScalarCoord M)) =
        scalarModule := Subsingleton.elim _ _
    exact hmod ▸ moduleFree_scalarQuotient M
  change Module.Free (SpinCoord M) ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M))
  infer_instance

/-- The action coordinate algebra is finite over the Spin coordinate algebra. -/
theorem moduleFinite_actionCoord : Module.Finite (SpinCoord M) (actionCoord M) := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI scalarModule : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.Finite ℤ (RawScalarCoord M) := by
    have hmod : (AddCommGroup.toIntModule _ : Module ℤ (RawScalarCoord M)) =
        scalarModule := Subsingleton.elim _ _
    exact hmod ▸ moduleFinite_scalarQuotient M
  change Module.Finite (SpinCoord M) ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M))
  infer_instance

/-- The action coordinate algebra is projective over the Spin coordinate algebra. -/
theorem moduleProjective_actionCoord : Module.Projective (SpinCoord M) (actionCoord M) := by
  letI : Module.Free (SpinCoord M) (actionCoord M) := moduleFree_actionCoord M
  infer_instance

/-- The Spin coordinate algebra is integral over the equalizer of the
chosen scalar action source and target maps. This is the invariant-ring
integrality step of the finite locally free quotient route, not yet
affine quotient representability. -/
theorem actionInvariant_isIntegral :
    Algebra.IsIntegral
      ((algebraMap (SpinCoord M) (actionCoord M)).eqLocus (actionTarget M))
      (SpinCoord M) := by
  letI : Module.Finite (SpinCoord M) (actionCoord M) := moduleFinite_actionCoord M
  letI : Module.Projective (SpinCoord M) (actionCoord M) :=
    moduleProjective_actionCoord M
  have h : (algebraMap (SpinCoord M) (actionCoord M)).IsSpecEquivRel
      (actionTarget M) := by
    rw [← actionSource_eq_algebraMap]
    exact SpinMuTwoActionEquivRel.action_isSpecEquivRel M
  exact h.isIntegral

#print axioms CliffAuto.Representability.SpinMuTwoActionFiniteProjective.actionSource_eq_algebraMap
#print axioms CliffAuto.Representability.SpinMuTwoActionFiniteProjective.moduleFree_actionCoord
#print axioms CliffAuto.Representability.SpinMuTwoActionFiniteProjective.moduleFinite_actionCoord
#print axioms CliffAuto.Representability.SpinMuTwoActionFiniteProjective.moduleProjective_actionCoord
#print axioms CliffAuto.Representability.SpinMuTwoActionFiniteProjective.actionInvariant_isIntegral

end CliffAuto.Representability.SpinMuTwoActionFiniteProjective
