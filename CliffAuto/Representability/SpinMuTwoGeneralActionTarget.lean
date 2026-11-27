import CliffAuto.Representability.SpinMuTwoGeneralActionPoints

/-!
# The generic scalar action target on points

For each integral matrix form `CFq M`, evaluating the target map of the
scalar action relation at a pair of points gives multiplication of the
Spin point by the included scalar point. This is a prerequisite for the
affine quotient in `thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionTarget

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionPoints
open scoped TensorProduct

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop

/-- Quotient the second factor of the Spin coproduct. -/
noncomputable def mapQuotQ := by
  letI : SMul ℤ (SpinCoordQ M) := Algebra.toSMul
  letI : IsScalarTower ℤ ℤ (SpinCoordQ M) :=
    IsScalarTower.of_algebraMap_eq' (by rfl)
  exact Algebra.TensorProduct.map (AlgHom.id ℤ (SpinCoordQ M))
    (Ideal.Quotient.mkₐ ℤ (scalarIdealQ M).toIdeal)

noncomputable def comulMapQ := Bialgebra.comulAlgHom ℤ (SpinCoordQ M)

private abbrev algHomDomain {R X Y : Type*} [CommSemiring R] [Semiring X] [Semiring Y]
    [Algebra R X] [Algebra R Y] (_f : X →ₐ[R] Y) := X

private noncomputable abbrev spinTensorQ := algHomDomain (mapQuotQ M)

/-- Tensor evaluation by a Spin point and the included scalar point. -/
noncomputable def convolutionTensorEvalQ (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A) :
    spinTensorQ M →+* A := by
  apply Algebra.TensorProduct.liftRingHom g.ofConv.toRingHom
    (TauCeti.CommHopfAlgCat.quotientPointsHom
      (spinHopfObjQ M).unop (scalarIdealQ M) A n).ofConv.toRingHom
  ext z
  simp

/-- Evaluating an action point after quotienting the second coproduct
factor equals tensor evaluation by the Spin and scalar points. -/
theorem actionOfPointsQ_comp_mapQuotQ (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A) :
    (actionOfPointsQ M A g n).comp (mapQuotQ M).toRingHom =
      convolutionTensorEvalQ M A g n := by
  apply Algebra.TensorProduct.ringHom_ext
  · ext h
    simp [actionOfPointsQ, mapQuotQ, convolutionTensorEvalQ]
  · ext h
    simp [actionOfPointsQ, mapQuotQ, convolutionTensorEvalQ]
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      (TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply
        (spinHopfObjQ M).unop (scalarIdealQ M) A n h).symm

/-- Tensor evaluation on the Spin coproduct is convolution by the
included scalar point. -/
theorem convolutionTensorEvalQ_comul (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A)
    (h : (spinHopfObjQ M).unop) :
    convolutionTensorEvalQ M A g n (comulMapQ M h) =
      (g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n).ofConv h := by
  rw [AlgHom.convMul_apply]
  rfl

/-- The target ring map is the coproduct followed by quotienting the
second coordinate factor. -/
theorem actionTargetQ_eq :
    actionTargetQ M = ((mapQuotQ M).comp (comulMapQ M)).toRingHom := by
  ext h
  simp [actionTargetQ, mapQuotQ, comulMapQ, TauCeti.HopfIdeal.canonicalMap_tmul]
  change (1 : _) * _ = _
  exact one_mul _

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614), the generic
scalar action target evaluates as multiplication in chosen Hopf points.
This does not itself establish quotient representability. -/
theorem actionOfPointsQ_target (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A)
    (h : (spinHopfObjQ M).unop) :
    actionOfPointsQ M A g n (actionTargetQ M h) =
      (g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n).ofConv h := by
  calc
    actionOfPointsQ M A g n (actionTargetQ M h) =
        actionOfPointsQ M A g n (mapQuotQ M (comulMapQ M h)) := by
      rw [actionTargetQ_eq]
      rfl
    _ = convolutionTensorEvalQ M A g n (comulMapQ M h) := by
      simpa using
        congrArg (fun f => f (comulMapQ M h)) (actionOfPointsQ_comp_mapQuotQ M A g n)
    _ = _ := convolutionTensorEvalQ_comul M A g n h

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTarget.actionTargetQ_eq
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTarget.actionOfPointsQ_comp_mapQuotQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTarget.convolutionTensorEvalQ_comul
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionTarget.actionOfPointsQ_target

end CliffAuto.Representability.SpinMuTwoGeneralActionTarget
