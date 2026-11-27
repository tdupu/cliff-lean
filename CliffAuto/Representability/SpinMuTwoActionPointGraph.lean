import CliffAuto.Representability.SpinMuTwoActionPointSurj

/-!
# The chosen scalar action graph on affine points

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the source and target restrictions of
an action-coordinate point recover the Hopf-point action graph.
The affine equivalence relation and quotient remain separate.
-/

namespace CliffAuto.Representability.SpinMuTwoActionPointGraph

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPoints SpinMuTwoActionTarget

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The source restriction of an action point is its Spin point. -/
theorem actionOfPoints_source_hom (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A) :
    (actionOfPoints M A g n).comp (actionSource M) = g.ofConv.toRingHom := by
  ext h
  exact actionOfPoints_source M A g n h

/-- The target restriction is multiplication by the included scalar point. -/
theorem actionOfPoints_target_hom (A : CommAlgCat ℤ)
    (g : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A) :
    (actionOfPoints M A g n).comp (actionTarget M) =
      (g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObj M).unop (scalarIdeal M) A n).ofConv.toRingHom := by
  ext h
  exact actionOfPoints_target M A g n h

/-- The source and target point images determine a point of the chosen
scalar action relation. -/
theorem actionOfPoints_pair_injective (A : CommAlgCat ℤ)
    (g g' : HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A)
    (n n' : HopfAlgebra.points (R := ℤ)
      (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A)
    (hs : (actionOfPoints M A g n).comp (actionSource M) =
      (actionOfPoints M A g' n').comp (actionSource M))
    (ht : (actionOfPoints M A g n).comp (actionTarget M) =
      (actionOfPoints M A g' n').comp (actionTarget M)) :
    g = g' ∧ n = n' := by
  have hg : g = g' := by
    apply WithConv.ofConv_injective
    ext h
    simpa [actionOfPoints_source_hom] using
      congrArg (fun f => f h) hs
  have hp : g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObj M).unop (scalarIdeal M) A n =
      g' * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObj M).unop (scalarIdeal M) A n' := by
    apply WithConv.ofConv_injective
    ext h
    simpa [actionOfPoints_target_hom] using
      congrArg (fun f => f h) ht
  have hn : n = n' := by
    rw [hg] at hp
    exact TauCeti.CommHopfAlgCat.quotientPointsHom_injective
      (spinHopfObj M).unop (scalarIdeal M) A (mul_left_cancel hp)
  exact ⟨hg, hn⟩

/-- The two affine point images determine a point of the relation. -/
theorem actionPointGraph_injective (A : CommAlgCat ℤ) :
    Function.Injective (fun x : actionCoord M →+* A =>
      (x.comp (actionSource M), x.comp (actionTarget M))) := by
  intro x y h
  obtain ⟨g, n, hx⟩ :=
    SpinMuTwoActionPointSurj.actionOfPoints_surjective M A x
  obtain ⟨g', n', hy⟩ :=
    SpinMuTwoActionPointSurj.actionOfPoints_surjective M A y
  rw [← hx, ← hy] at h ⊢
  obtain ⟨hg, hn⟩ := actionOfPoints_pair_injective M A g g' n n'
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [hg, hn]

#print axioms CliffAuto.Representability.SpinMuTwoActionPointGraph.actionOfPoints_source_hom
#print axioms CliffAuto.Representability.SpinMuTwoActionPointGraph.actionOfPoints_target_hom
#print axioms CliffAuto.Representability.SpinMuTwoActionPointGraph.actionOfPoints_pair_injective
#print axioms CliffAuto.Representability.SpinMuTwoActionPointGraph.actionPointGraph_injective

end CliffAuto.Representability.SpinMuTwoActionPointGraph
