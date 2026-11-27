import CliffAuto.Representability.SpinMuTwoActionTarget

/-!
# Points of the scalar action relation come from pairs

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), every point of the chosen action
coordinate ring is determined by a Spin point and a scalar-subgroup
point. This is a pointwise prerequisite for the affine equivalence
relation; it does not construct the quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoActionPointSurj

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPoints

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Every point of the chosen scalar-action coordinate ring is
`actionOfPoints` of its restrictions to the two tensor factors. -/
theorem actionOfPoints_surjective (A : CommAlgCat ℤ)
    (x : actionCoord M →+* A) :
    ∃ g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A,
      ∃ n : HopfAlgebra.points (R := ℤ)
        (H := TauCeti.CommHopfAlgCat.quotient
          (spinHopfObj M).unop (scalarIdeal M)) A,
        actionOfPoints M A g n = x := by
  let g : (spinHopfObj M).unop →ₐ[ℤ] A :=
    { x.comp (actionSource M) with commutes' := by intro z; simp }
  let n : (TauCeti.CommHopfAlgCat.quotient
      (spinHopfObj M).unop (scalarIdeal M)) →ₐ[ℤ] A :=
    { x.comp (actionRight M) with commutes' := by intro z; simp }
  refine ⟨WithConv.toConv g, WithConv.toConv n, ?_⟩
  apply Algebra.TensorProduct.ringHom_ext
  · ext h
    change actionOfPoints M A _ _ (actionSource M h) = x (actionSource M h)
    rw [actionOfPoints_source]
    rfl
  · ext k
    change actionOfPoints M A _ _ (actionRight M k) = x (actionRight M k)
    rw [actionOfPoints_right]
    rfl

#print axioms CliffAuto.Representability.SpinMuTwoActionPointSurj.actionOfPoints_surjective

end CliffAuto.Representability.SpinMuTwoActionPointSurj
