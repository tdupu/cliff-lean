import CliffAuto.Representability.SpinMuTwoGeneralActionRelation

/-!
# Points of the generic scalar action relation

A Spin point and a scalar subgroup point jointly give a point of the
tensor-coordinate relation for every integral matrix form `CFq M`.
The source and right-coordinate restrictions recover the two points.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionPoints

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The tensor-product point induced by a Spin point and a scalar point. -/
noncomputable def actionOfPointsQ (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A) :
    actionCoordQ M →+* A := by
  apply Algebra.TensorProduct.liftRingHom g.ofConv.toRingHom n.ofConv.toRingHom
  ext z
  simp

/-- The source restriction recovers the Spin component. -/
theorem actionOfPointsQ_source (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A)
    (h : (spinHopfObjQ M).unop) :
    actionOfPointsQ M A g n (actionSourceQ M h) = g.ofConv h := by
  simp [actionOfPointsQ, actionSourceQ]

/-- The right inclusion recovers the scalar component. -/
theorem actionOfPointsQ_right (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A)
    (k : (spinHopfObjQ M).unop ⧸ (scalarIdealQ M).toIdeal) :
    actionOfPointsQ M A g n (actionRightQ M k) = n.ofConv k := by
  simp [actionOfPointsQ, actionRightQ]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPoints.actionOfPointsQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPoints.actionOfPointsQ_source
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPoints.actionOfPointsQ_right

end CliffAuto.Representability.SpinMuTwoGeneralActionPoints
