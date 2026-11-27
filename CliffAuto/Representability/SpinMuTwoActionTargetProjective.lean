import CliffAuto.Representability.SpinMuTwoActionRankTwo
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Rank

/-!
# Projectivity of the target leg of the scalar action relation

For the matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the chosen scalar action relation has
finite locally free target as well as source. The target coordinate
module is finite and flat over the Noetherian Spin coordinate ring,
hence finitely presented and projective. This is a hypothesis of the
affine quotient route; the quotient itself is not constructed here.
-/

namespace CliffAuto.Representability.SpinMuTwoActionTargetProjective

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoActionRelation
open SpinMuTwoActionTargetFiniteFlat SpinMuTwoCoinvariantsFinite
open SpinMuTwoActionFiniteProjective SpinMuTwoActionEquivRel
open SpinMuTwoActionRankTwo

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop

/-- The action-coordinate algebra is projective over Spin through the
target coordinate map. -/
theorem actionTarget_moduleProjective :
    letI : Algebra (SpinCoord M) (actionCoord M) := (actionTarget M).toAlgebra
    letI : Module (SpinCoord M) (actionCoord M) := Algebra.toModule
    Module.Projective (SpinCoord M) (actionCoord M) := by
  letI targetAlgebra : Algebra (SpinCoord M) (actionCoord M) :=
    (actionTarget M).toAlgebra
  letI targetModule : Module (SpinCoord M) (actionCoord M) := Algebra.toModule
  letI : Module.Finite (SpinCoord M) (actionCoord M) := by
    exact actionTarget_finite M
  letI : Module.Flat (SpinCoord M) (actionCoord M) := by
    exact (actionTarget_faithfullyFlat M).flat
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoord M
  letI : IsNoetherianRing (SpinCoord M) :=
    Algebra.FiniteType.isNoetherianRing ℤ (SpinCoord M)
  letI : Module.FinitePresentation (SpinCoord M) (actionCoord M) :=
    Module.finitePresentation_of_finite _ _
  exact Module.Flat.projective_of_finitePresentation

/-- The source leg has constant degree two on the prime spectrum of Spin. -/
theorem actionSource_finrankAtStalk (p : PrimeSpectrum (SpinCoord M)) :
    (actionSource M).finrank p = 2 := by
  letI : Module.Free (SpinCoord M) (actionCoord M) :=
    moduleFree_actionCoord M
  rw [actionSource_eq_algebraMap, RingHom.finrank_algebraMap,
    Module.rankAtStalk_eq_finrank_of_free]
  exact finrank_actionCoord_source M

/-- Inversion of the relation transfers the constant degree two to its target leg. -/
theorem actionTarget_finrankAtStalk (p : PrimeSpectrum (SpinCoord M)) :
    (actionTarget M).finrank p = 2 := by
  rw [actionTarget_eq_inversion_comp]
  exact (RingHom.finrank_comp_left_of_bijective
    (actionSource M)
    ((action_isSpecEquivRel M).inv : actionCoord M →+* actionCoord M)
    (action_isSpecEquivRel M).inv.bijective
    (actionSource_finite M) (actionSource_faithfullyFlat M).flat p).trans
      (actionSource_finrankAtStalk M p)

#print axioms CliffAuto.Representability.SpinMuTwoActionTargetProjective.actionTarget_moduleProjective
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetProjective.actionSource_finrankAtStalk
#print axioms CliffAuto.Representability.SpinMuTwoActionTargetProjective.actionTarget_finrankAtStalk

end CliffAuto.Representability.SpinMuTwoActionTargetProjective
