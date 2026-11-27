import CliffAuto.Representability.SpinMuTwoActionRelation

/-!
# Points of the chosen scalar action relation

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), construct a point of the chosen action
relation coordinate ring from a Spin point and a scalar subgroup
point. The comparison with the action graph is a separate target.
-/

namespace CliffAuto.Representability.SpinMuTwoActionPoints

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The tensor-product point induced by a Spin point and a scalar point. -/
noncomputable def actionOfPoints (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A) :
    actionCoord M →+* A := by
  apply Algebra.TensorProduct.liftRingHom g.ofConv.toRingHom n.ofConv.toRingHom
  ext z
  simp

/-- The source of the relation point recovers its Spin component. -/
theorem actionOfPoints_source (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A)
    (h : (spinHopfObj M).unop) :
    actionOfPoints M A g n (actionSource M h) = g.ofConv h := by
  simp [actionOfPoints, actionSource]

/-- The right inclusion recovers the scalar component. -/
theorem actionOfPoints_right (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A)
    (k : (spinHopfObj M).unop ⧸ (scalarIdeal M).toIdeal) :
    actionOfPoints M A g n (actionRight M k) = n.ofConv k := by
  simp [actionOfPoints, actionRight]

#print axioms CliffAuto.Representability.SpinMuTwoActionPoints.actionOfPoints
#print axioms CliffAuto.Representability.SpinMuTwoActionPoints.actionOfPoints_source
#print axioms CliffAuto.Representability.SpinMuTwoActionPoints.actionOfPoints_right

end CliffAuto.Representability.SpinMuTwoActionPoints
