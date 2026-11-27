import CliffAuto.Representability.SpinMuTwoActionSymm

/-!
# Transitivity of the chosen scalar action relation

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), composing two scalar action arrows
multiplies their scalar points. This is the final pointwise component
of the affine equivalence relation.
-/

namespace CliffAuto.Representability.SpinMuTwoActionTrans

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPoints
open SpinMuTwoActionPointGraph

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Two composable chosen scalar-action arrows have a composite. -/
theorem actionRelation_trans (A : CommAlgCat ℤ)
    (x y : actionCoord M →+* A)
    (hxy : x.comp (actionTarget M) = y.comp (actionSource M)) :
    ∃ z : actionCoord M →+* A,
      z.comp (actionSource M) = x.comp (actionSource M) ∧
      z.comp (actionTarget M) = y.comp (actionTarget M) := by
  obtain ⟨g, n, hx⟩ :=
    SpinMuTwoActionPointSurj.actionOfPoints_surjective M A x
  obtain ⟨g', n', hy⟩ :=
    SpinMuTwoActionPointSurj.actionOfPoints_surjective M A y
  rw [← hx, ← hy] at hxy ⊢
  let i := TauCeti.CommHopfAlgCat.quotientPointsHom
    (spinHopfObj M).unop (scalarIdeal M) A
  have hg : g * i n = g' := by
    apply WithConv.ofConv_injective
    ext h
    simpa [actionOfPoints_target_hom, actionOfPoints_source_hom, i] using
      congrArg (fun f => f h) hxy
  have hgrp : g * i (n * n') = g' * i n' := by
    calc
      g * i (n * n') = g * (i n * i n') := by rw [map_mul]
      _ = (g * i n) * i n' := by rw [mul_assoc]
      _ = g' * i n' := by rw [hg]
  refine ⟨actionOfPoints M A g (n * n'), ?_, ?_⟩
  · rw [actionOfPoints_source_hom, actionOfPoints_source_hom]
  · rw [actionOfPoints_target_hom, actionOfPoints_target_hom]
    exact congrArg (fun p => p.ofConv.toRingHom) hgrp

#print axioms CliffAuto.Representability.SpinMuTwoActionTrans.actionRelation_trans

end CliffAuto.Representability.SpinMuTwoActionTrans
