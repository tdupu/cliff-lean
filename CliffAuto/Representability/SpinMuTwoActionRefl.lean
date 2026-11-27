import CliffAuto.Representability.SpinMuTwoActionPointGraph

/-!
# Reflexivity of the chosen scalar action relation

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the scalar unit gives a relation
point from every Spin point to itself. This checks the reflexivity
component before assembling the affine equivalence relation.
-/

namespace CliffAuto.Representability.SpinMuTwoActionRefl

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPoints
open SpinMuTwoActionPointGraph

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The chosen action coordinate relation is reflexive on points of
every commutative `ℤ`-algebra. -/
theorem actionRelation_refl (A : CommAlgCat ℤ)
    (u : (spinHopfObj M).unop →+* A) :
    ∃ z : actionCoord M →+* A,
      z.comp (actionSource M) = u ∧ z.comp (actionTarget M) = u := by
  let gAlg : (spinHopfObj M).unop →ₐ[ℤ] A :=
    { u with commutes' := by intro z; simp }
  let g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A :=
    WithConv.toConv gAlg
  have hu : g.ofConv.toRingHom = u := by
    ext h
    rfl
  refine ⟨actionOfPoints M A g 1, ?_, ?_⟩
  · rw [actionOfPoints_source_hom]
  · rw [actionOfPoints_target_hom]
    simpa using hu

#print axioms CliffAuto.Representability.SpinMuTwoActionRefl.actionRelation_refl

end CliffAuto.Representability.SpinMuTwoActionRefl
