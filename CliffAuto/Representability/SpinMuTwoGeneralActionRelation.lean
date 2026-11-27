import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import TauCeti.RingTheory.Invariant.EquivalenceRelation

/-!
# Coordinate maps for the generic scalar action relation

For every `CFq M`, the scalar action relation has coordinates
`H ⊗[ℤ] H/I`, where `H` is the chosen Spin Hopf algebra and `I`
is the classified scalar subgroup ideal. The source includes the
left factor; the target uses the coproduct and scalar quotient.
These maps are prerequisites for an affine equivalence relation.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionRelation

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop

/-- The source map of the generic scalar action relation. -/
noncomputable def actionSourceQ :=
  (Algebra.TensorProduct.includeLeftRingHom
    (R := ℤ) (A := SpinCoordQ M)
    (B := ((SpinCoordQ M) ⧸ (scalarIdealQ M).toIdeal)))

/-- The target map of the generic scalar action relation. -/
noncomputable def actionTargetQ :=
  (scalarIdealQ M).canonicalMap.toRingHom.comp
    (Algebra.TensorProduct.includeRight
      (R := (scalarIdealQ M).coinvariants)
      (A := SpinCoordQ M) (B := SpinCoordQ M)).toRingHom

private abbrev ringHomCodomain {X Y : Type*} [CommRing X] [CommRing Y]
    (_f : X →+* Y) := Y

/-- The tensor-product coordinate ring used by both action maps. -/
noncomputable abbrev actionCoordQ := ringHomCodomain (actionSourceQ M)

/-- Inclusion of scalar coordinates in the right tensor factor. -/
noncomputable def actionRightQ :=
  (Algebra.TensorProduct.includeRight
    (R := ℤ) (A := SpinCoordQ M)
    (B := ((SpinCoordQ M) ⧸ (scalarIdealQ M).toIdeal))).toRingHom

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionRelation.actionSourceQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionRelation.actionTargetQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionRelation.actionRightQ

end CliffAuto.Representability.SpinMuTwoGeneralActionRelation
