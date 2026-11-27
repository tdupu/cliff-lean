import CliffAuto.Representability.SpinMuTwoActionRefl

/-!
# Symmetry of the chosen scalar action relation

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), reversing a scalar action arrow
uses the inverse scalar point. This is a pointwise component of
the affine equivalence relation.
-/

namespace CliffAuto.Representability.SpinMuTwoActionSymm

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPoints
open SpinMuTwoActionPointGraph

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Every chosen scalar-action relation point has a reverse arrow. -/
theorem actionRelation_symm (A : CommAlgCat ℤ)
    (x : actionCoord M →+* A) :
    ∃ z : actionCoord M →+* A,
      z.comp (actionSource M) = x.comp (actionTarget M) ∧
      z.comp (actionTarget M) = x.comp (actionSource M) := by
  obtain ⟨g, n, hx⟩ :=
    SpinMuTwoActionPointSurj.actionOfPoints_surjective M A x
  rw [← hx]
  let i := TauCeti.CommHopfAlgCat.quotientPointsHom
    (spinHopfObj M).unop (scalarIdeal M) A
  refine ⟨actionOfPoints M A (g * i n) n⁻¹, ?_, ?_⟩
  · rw [actionOfPoints_source_hom, actionOfPoints_target_hom]
  · rw [actionOfPoints_target_hom, actionOfPoints_source_hom]
    simp [i, mul_assoc]

#print axioms CliffAuto.Representability.SpinMuTwoActionSymm.actionRelation_symm

end CliffAuto.Representability.SpinMuTwoActionSymm
