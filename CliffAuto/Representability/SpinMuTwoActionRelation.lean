import CliffAuto.Representability.SpinMuTwoHopfActionGraph
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import TauCeti.RingTheory.Invariant.EquivalenceRelation

/-!
# Coordinate maps for the scalar action relation

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the action relation has coordinate ring
`H ⊗[ℤ] H/I`, where `H` is the chosen Spin Hopf algebra and `I`
is the classified scalar Hopf ideal. Its source map is inclusion
into the left factor and its target map is the coproduct followed
by the quotient in the right factor. These maps are prerequisites
for a checked affine equivalence relation; no quotient is asserted here.
-/

namespace CliffAuto.Representability.SpinMuTwoActionRelation

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop

/-- The source of the scalar action relation on coordinate rings. -/
noncomputable def actionSource :=
  (Algebra.TensorProduct.includeLeftRingHom
    (R := ℤ) (A := SpinCoord M)
    (B := ((SpinCoord M) ⧸ (scalarIdeal M).toIdeal)))

/-- The target of the scalar action relation on coordinate rings. -/
noncomputable def actionTarget :=
  (scalarIdeal M).canonicalMap.toRingHom.comp
    (Algebra.TensorProduct.includeRight
      (R := (scalarIdeal M).coinvariants)
      (A := SpinCoord M) (B := SpinCoord M)).toRingHom

private abbrev ringHomCodomain {X Y : Type*} [CommRing X] [CommRing Y]
    (_f : X →+* Y) := Y

/-- The algebra-tensor coordinate ring used by both action maps. -/
noncomputable abbrev actionCoord := ringHomCodomain (actionSource M)

/-- Inclusion of the scalar coordinate ring into the right tensor factor. -/
noncomputable def actionRight :=
  (Algebra.TensorProduct.includeRight
    (R := ℤ) (A := SpinCoord M)
    (B := ((SpinCoord M) ⧸ (scalarIdeal M).toIdeal))).toRingHom

#print axioms CliffAuto.Representability.SpinMuTwoActionRelation.actionSource
#print axioms CliffAuto.Representability.SpinMuTwoActionRelation.actionTarget
#print axioms CliffAuto.Representability.SpinMuTwoActionRelation.actionRight

end CliffAuto.Representability.SpinMuTwoActionRelation
