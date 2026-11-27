import CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph

/-!
# The generic scalar action is an affine equivalence relation

For every integral matrix form `CFq M`, the chosen Spin Hopf-coordinate
scalar action satisfies Tau Ceti's affine equivalence-relation predicate.
This is the finite locally free relation used in the quotient argument of
`thm:short-exact-sequence` (auto-tex L3594–L3614). The quotient and the
basis-free, big-site, Orthogonal/GSpin, and Picard clauses remain separate.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionPoints
open SpinMuTwoGeneralActionPointGraph

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar unit gives an arrow from every Spin point to itself. -/
theorem actionRelationQ_refl (A : CommAlgCat ℤ)
    (u : (spinHopfObjQ M).unop →+* A) :
    ∃ z : actionCoordQ M →+* A,
      z.comp (actionSourceQ M) = u ∧ z.comp (actionTargetQ M) = u := by
  let gAlg : (spinHopfObjQ M).unop →ₐ[ℤ] A :=
    { u with commutes' := by intro z; simp }
  let g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A :=
    WithConv.toConv gAlg
  have hu : g.ofConv.toRingHom = u := by
    ext h
    rfl
  refine ⟨actionOfPointsQ M A g 1, ?_, ?_⟩
  · rw [actionOfPointsQ_source_hom]
  · rw [actionOfPointsQ_target_hom]
    simpa using hu

/-- Inverting the scalar point reverses every action arrow. -/
theorem actionRelationQ_symm (A : CommAlgCat ℤ)
    (x : actionCoordQ M →+* A) :
    ∃ z : actionCoordQ M →+* A,
      z.comp (actionSourceQ M) = x.comp (actionTargetQ M) ∧
      z.comp (actionTargetQ M) = x.comp (actionSourceQ M) := by
  obtain ⟨g, n, hx⟩ :=
    SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective M A x
  rw [← hx]
  let i := TauCeti.CommHopfAlgCat.quotientPointsHom
    (spinHopfObjQ M).unop (scalarIdealQ M) A
  refine ⟨actionOfPointsQ M A (g * i n) n⁻¹, ?_, ?_⟩
  · rw [actionOfPointsQ_source_hom, actionOfPointsQ_target_hom]
  · rw [actionOfPointsQ_target_hom, actionOfPointsQ_source_hom]
    simp [i, mul_assoc]

/-- Multiplying scalar points composes two composable arrows. -/
theorem actionRelationQ_trans (A : CommAlgCat ℤ)
    (x y : actionCoordQ M →+* A)
    (hxy : x.comp (actionTargetQ M) = y.comp (actionSourceQ M)) :
    ∃ z : actionCoordQ M →+* A,
      z.comp (actionSourceQ M) = x.comp (actionSourceQ M) ∧
      z.comp (actionTargetQ M) = y.comp (actionTargetQ M) := by
  obtain ⟨g, n, hx⟩ :=
    SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective M A x
  obtain ⟨g', n', hy⟩ :=
    SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective M A y
  rw [← hx, ← hy] at hxy ⊢
  let i := TauCeti.CommHopfAlgCat.quotientPointsHom
    (spinHopfObjQ M).unop (scalarIdealQ M) A
  have hg : g * i n = g' := by
    apply WithConv.ofConv_injective
    ext h
    simpa [actionOfPointsQ_target_hom, actionOfPointsQ_source_hom, i] using
      congrArg (fun f => f h) hxy
  have hgrp : g * i (n * n') = g' * i n' := by
    calc
      g * i (n * n') = g * (i n * i n') := by rw [map_mul]
      _ = (g * i n) * i n' := by rw [mul_assoc]
      _ = g' * i n' := by rw [hg]
  refine ⟨actionOfPointsQ M A g (n * n'), ?_, ?_⟩
  · rw [actionOfPointsQ_source_hom, actionOfPointsQ_source_hom]
  · rw [actionOfPointsQ_target_hom, actionOfPointsQ_target_hom]
    exact congrArg (fun p => p.ofConv.toRingHom) hgrp

/-- The arbitrary matrix-form scalar action is an affine equivalence relation
in the chosen Hopf coordinates. -/
theorem actionQ_isSpecEquivRel :
    (actionSourceQ M).IsSpecEquivRel (actionTargetQ M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ x y hs ht
    exact actionPointGraphQ_injective M (CommAlgCat.of ℤ T)
      (Prod.ext hs ht)
  · intro T _ u
    exact actionRelationQ_refl M (CommAlgCat.of ℤ T) u
  · intro T _ x
    exact actionRelationQ_symm M (CommAlgCat.of ℤ T) x
  · intro T _ x y hxy
    exact actionRelationQ_trans M (CommAlgCat.of ℤ T) x y hxy

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel.actionRelationQ_refl
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel.actionRelationQ_symm
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel.actionRelationQ_trans
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel.actionQ_isSpecEquivRel

end CliffAuto.Representability.SpinMuTwoGeneralActionEquivRel
