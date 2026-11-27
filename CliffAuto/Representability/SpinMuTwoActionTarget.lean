import CliffAuto.Representability.SpinMuTwoActionPoints

/-!
# The scalar action target on points

This file develops the remaining pointwise target-map comparison for
the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614).
-/

namespace CliffAuto.Representability.SpinMuTwoActionTarget

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPoints
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop

/-- Quotient the second factor of the Spin coproduct. -/
noncomputable def mapQuot := by
  letI : SMul ℤ (SpinCoord M) := Algebra.toSMul
  letI : IsScalarTower ℤ ℤ (SpinCoord M) :=
    IsScalarTower.of_algebraMap_eq' (by rfl)
  exact Algebra.TensorProduct.map (AlgHom.id ℤ (SpinCoord M))
    (Ideal.Quotient.mkₐ ℤ (scalarIdeal M).toIdeal)

noncomputable def comulMap := Bialgebra.comulAlgHom ℤ (SpinCoord M)

private abbrev algHomDomain {R X Y : Type*} [CommSemiring R] [Semiring X] [Semiring Y]
    [Algebra R X] [Algebra R Y] (_f : X →ₐ[R] Y) := X

private noncomputable abbrev spinTensor := algHomDomain (mapQuot M)

/-- Tensor evaluation by a Spin point and the included scalar point. -/
noncomputable def convolutionTensorEval (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A) :
    spinTensor M →+* A := by
  apply Algebra.TensorProduct.liftRingHom g.ofConv.toRingHom
    (TauCeti.CommHopfAlgCat.quotientPointsHom
      (spinHopfObj M).unop (scalarIdeal M) A n).ofConv.toRingHom
  ext z
  simp

/-- Evaluating an action point after quotienting the second factor
equals tensor evaluation by the ambient Spin and scalar-subgroup points. -/
theorem actionOfPoints_comp_mapQuot (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A) :
    (actionOfPoints M A g n).comp (mapQuot M).toRingHom =
      convolutionTensorEval M A g n := by
  apply Algebra.TensorProduct.ringHom_ext
  · ext h
    simp [actionOfPoints, mapQuot, convolutionTensorEval]
  · ext h
    simp [actionOfPoints, mapQuot, convolutionTensorEval]
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      (TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
        (spinHopfObj M).unop (scalarIdeal M) A n h).symm

/-- Tensor evaluation on the Spin coproduct is convolution of the
Spin point with the included scalar point. -/
theorem convolutionTensorEval_comul (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A)
    (h : (spinHopfObj M).unop) :
    convolutionTensorEval M A g n (comulMap M h) =
      (g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObj M).unop (scalarIdeal M) A n).ofConv h := by
  rw [AlgHom.convMul_apply]
  rfl

/-- The target ring map is the coproduct followed by quotienting the
second coordinate factor. -/
theorem actionTarget_eq :
    actionTarget M = ((mapQuot M).comp (comulMap M)).toRingHom := by
  ext h
  simp [actionTarget, mapQuot, comulMap, TauCeti.HopfIdeal.canonicalMap_tmul]
  change (1 : _) * _ = _
  exact one_mul _

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614), evaluating the
chosen scalar action target at a relation point gives the product of the
Spin point with the included scalar point. This proves the pointwise action
formula for the matrix-form `Q` and chosen abstract Hopf coordinates; it does
not establish the quotient or the theorem for every finite-free form. -/
theorem actionOfPoints_target (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A)
    (h : (spinHopfObj M).unop) :
    actionOfPoints M A g n (actionTarget M h) =
      (g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObj M).unop (scalarIdeal M) A n).ofConv h := by
  calc
    actionOfPoints M A g n (actionTarget M h) =
        actionOfPoints M A g n (mapQuot M (comulMap M h)) := by
      rw [actionTarget_eq]
      rfl
    _ = convolutionTensorEval M A g n (comulMap M h) := by
      simpa using
        congrArg (fun f => f (comulMap M h)) (actionOfPoints_comp_mapQuot M A g n)
    _ = _ := convolutionTensorEval_comul M A g n h

#print axioms CliffAuto.Representability.SpinMuTwoActionTarget.actionTarget_eq
#print axioms CliffAuto.Representability.SpinMuTwoActionTarget.actionOfPoints_comp_mapQuot
#print axioms CliffAuto.Representability.SpinMuTwoActionTarget.convolutionTensorEval_comul
#print axioms CliffAuto.Representability.SpinMuTwoActionTarget.actionOfPoints_target

end CliffAuto.Representability.SpinMuTwoActionTarget
