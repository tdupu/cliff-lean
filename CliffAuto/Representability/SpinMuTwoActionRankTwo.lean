import CliffAuto.Representability.SpinMuTwoActionTargetFiniteFlat
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank two of the scalar action relation

For the matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the scalar subgroup has rank two over
`ℤ`. Its action-coordinate algebra is a rank-two free module over
Spin through the source map. This records the rank used by the
finite locally free equivalence-relation quotient argument;
it does not prove the quotient's existence.
-/

namespace CliffAuto.Representability.SpinMuTwoActionRankTwo

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoScalarQuotientFree
open SpinMuTwoActionFiniteProjective SpinMuTwoFiniteFlat SpinMuTwoRoot
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev RawScalarCoord :=
  (SpinCoord M) ⧸ (scalarIdeal M).toIdeal

/-- The classified scalar Hopf-coordinate quotient has module rank two
over `ℤ`, transported from the explicit integral μ₂ group algebra. -/
theorem finrank_scalarQuotient : Module.finrank ℤ (RawScalarCoord M) = 2 := by
  letI scalarModule : Module ℤ (RawScalarCoord M) := Algebra.toModule
  have h : Module.finrank ℤ (RawScalarCoord M) = 2 :=
    (scalarQuotientAlgEquiv M).toLinearEquiv.finrank_eq.symm.trans finrank_muTwoCoord
  have hmod : scalarModule = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  exact hmod ▸ h

/-- The scalar action relation has rank two over Spin through its
source coordinate map. -/
theorem finrank_actionCoord_source :
    Module.finrank (SpinCoord M) (actionCoord M) = 2 := by
  letI : Module ℤ (SpinCoord M) := Algebra.toModule
  letI scalarModule : Module ℤ (RawScalarCoord M) := Algebra.toModule
  letI : Module.Free ℤ (RawScalarCoord M) := by
    have hmod : (AddCommGroup.toIntModule _ : Module ℤ (RawScalarCoord M)) =
      scalarModule := Subsingleton.elim _ _
    exact hmod ▸ moduleFree_scalarQuotient M
  letI : Module.Finite ℤ (RawScalarCoord M) := by
    have hmod : (AddCommGroup.toIntModule _ : Module ℤ (RawScalarCoord M)) =
      scalarModule := Subsingleton.elim _ _
    exact hmod ▸ moduleFinite_scalarQuotient M
  letI : Nontrivial (SpinCoord M) :=
    RingHom.domain_nontrivial (Bialgebra.counitAlgHom ℤ (SpinCoord M)).toRingHom
  change Module.finrank (SpinCoord M)
    ((SpinCoord M) ⊗[ℤ] (RawScalarCoord M)) = 2
  rw [Module.finrank_baseChange]
  have hmod : scalarModule = AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  exact hmod ▸ finrank_scalarQuotient M

#print axioms CliffAuto.Representability.SpinMuTwoActionRankTwo.finrank_scalarQuotient
#print axioms CliffAuto.Representability.SpinMuTwoActionRankTwo.finrank_actionCoord_source

end CliffAuto.Representability.SpinMuTwoActionRankTwo
