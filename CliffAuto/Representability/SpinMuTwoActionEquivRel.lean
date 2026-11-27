import CliffAuto.Representability.SpinMuTwoActionTrans

/-!
# The scalar action is an affine equivalence relation

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the chosen coordinate maps of the
scalar action satisfy Tau Ceti's affine equivalence-relation
predicate. This establishes the relation required by the finite
locally free quotient route, but does not construct its affine quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoActionEquivRel

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionRelation SpinMuTwoActionPointGraph
open SpinMuTwoActionRefl SpinMuTwoActionSymm SpinMuTwoActionTrans

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-form `Q` scalar action is an affine equivalence relation in
the chosen abstract Hopf coordinates. The arbitrary finite-free
case and quotient representability remain separate obligations. -/
theorem action_isSpecEquivRel :
    (actionSource M).IsSpecEquivRel (actionTarget M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ x y hs ht
    exact actionPointGraph_injective M (CommAlgCat.of ℤ T)
      (Prod.ext hs ht)
  · intro T _ u
    exact actionRelation_refl M (CommAlgCat.of ℤ T) u
  · intro T _ x
    exact actionRelation_symm M (CommAlgCat.of ℤ T) x
  · intro T _ x y hxy
    exact actionRelation_trans M (CommAlgCat.of ℤ T) x y hxy

#print axioms CliffAuto.Representability.SpinMuTwoActionEquivRel.action_isSpecEquivRel

end CliffAuto.Representability.SpinMuTwoActionEquivRel
