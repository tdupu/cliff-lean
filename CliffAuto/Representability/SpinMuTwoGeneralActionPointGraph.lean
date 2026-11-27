import CliffAuto.Representability.SpinMuTwoGeneralActionPointSurj
import CliffAuto.Representability.SpinMuTwoGeneralActionTarget

/-!
# The generic scalar action graph on affine points

For every integral matrix form `CFq M`, source and target restrictions
of an action-coordinate point recover the chosen Hopf-point action graph.
This is a prerequisite for the quotient in `thm:short-exact-sequence`
(auto-tex L3594–L3614). It does not identify the full manuscript quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionPoints
open SpinMuTwoGeneralActionTarget

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The source restriction of an action point is its Spin point. -/
theorem actionOfPointsQ_source_hom (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A) :
    (actionOfPointsQ M A g n).comp (actionSourceQ M) = g.ofConv.toRingHom := by
  ext h
  exact actionOfPointsQ_source M A g n h

/-- The target restriction is multiplication by the included scalar point. -/
theorem actionOfPointsQ_target_hom (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A) :
    (actionOfPointsQ M A g n).comp (actionTargetQ M) =
      (g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n).ofConv.toRingHom := by
  ext h
  exact actionOfPointsQ_target M A g n h

/-- The source and target images determine the pair of Spin and scalar points. -/
theorem actionOfPointsQ_pair_injective (A : CommAlgCat ℤ)
    (g g' : HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A)
    (n n' : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObjQ M).unop (scalarIdealQ M)) A)
    (hs : (actionOfPointsQ M A g n).comp (actionSourceQ M) =
      (actionOfPointsQ M A g' n').comp (actionSourceQ M))
    (ht : (actionOfPointsQ M A g n).comp (actionTargetQ M) =
      (actionOfPointsQ M A g' n').comp (actionTargetQ M)) :
    g = g' ∧ n = n' := by
  have hg : g = g' := by
    apply WithConv.ofConv_injective
    ext h
    simpa [actionOfPointsQ_source_hom] using
      congrArg (fun f => f h) hs
  have hp : g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n =
      g' * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n' := by
    apply WithConv.ofConv_injective
    ext h
    simpa [actionOfPointsQ_target_hom] using
      congrArg (fun f => f h) ht
  have hn : n = n' := by
    rw [hg] at hp
    exact TauCeti.CommHopfAlgCat.quotientPointsHom_injective
      (spinHopfObjQ M).unop (scalarIdealQ M) A (mul_left_cancel hp)
  exact ⟨hg, hn⟩

/-- Source and target point images jointly identify an action-coordinate point. -/
theorem actionPointGraphQ_injective (A : CommAlgCat ℤ) :
    Function.Injective (fun x : actionCoordQ M →+* A =>
      (x.comp (actionSourceQ M), x.comp (actionTargetQ M))) := by
  intro x y h
  obtain ⟨g, n, hx⟩ :=
    SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective M A x
  obtain ⟨g', n', hy⟩ :=
    SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective M A y
  rw [← hx, ← hy] at h ⊢
  obtain ⟨hg, hn⟩ := actionOfPointsQ_pair_injective M A g g' n n'
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [hg, hn]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph.actionOfPointsQ_source_hom
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph.actionOfPointsQ_target_hom
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph.actionOfPointsQ_pair_injective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph.actionPointGraphQ_injective

end CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph
