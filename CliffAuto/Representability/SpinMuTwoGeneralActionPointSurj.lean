import CliffAuto.Representability.SpinMuTwoGeneralActionPoints

/-!
# Every generic action-relation point comes from a pair

For each integral matrix form, any point of the scalar action tensor
coordinates is induced by its Spin and scalar-subgroup restrictions.
This is a pointwise input for the affine equivalence relation.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionPointSurj

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Every generic action-coordinate point comes from a Spin point
and a scalar-subgroup point. -/
theorem actionOfPointsQ_surjective (A : CommAlgCat ℤ)
    (x : actionCoordQ M →+* A) :
    ∃ g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A,
      ∃ n : HopfAlgebra.points (R := ℤ)
        (H := TauCeti.CommHopfAlgCat.quotient
          (spinHopfObjQ M).unop (scalarIdealQ M)) A,
        actionOfPointsQ M A g n = x := by
  let g : (spinHopfObjQ M).unop →ₐ[ℤ] A :=
    { x.comp (actionSourceQ M) with commutes' := by intro z; simp }
  let n : (TauCeti.CommHopfAlgCat.quotient
      (spinHopfObjQ M).unop (scalarIdealQ M)) →ₐ[ℤ] A :=
    { x.comp (actionRightQ M) with commutes' := by intro z; simp }
  refine ⟨WithConv.toConv g, WithConv.toConv n, ?_⟩
  apply Algebra.TensorProduct.ringHom_ext
  · ext h
    change actionOfPointsQ M A _ _ (actionSourceQ M h) = x (actionSourceQ M h)
    rw [actionOfPointsQ_source]
    rfl
  · ext k
    change actionOfPointsQ M A _ _ (actionRightQ M k) = x (actionRightQ M k)
    rw [actionOfPointsQ_right]
    rfl

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective

end CliffAuto.Representability.SpinMuTwoGeneralActionPointSurj
