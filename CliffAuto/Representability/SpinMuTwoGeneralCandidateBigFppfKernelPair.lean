import CliffAuto.Representability.SpinMuTwoGeneralCanonicalPullback
import Mathlib.CategoryTheory.Sites.PreservesLimits

/-!
# The scalar action is the kernel pair on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the checked
scheme-level scalar-action relation remains the kernel pair of the
coinvariant candidate after embedding schemes as representable
sheaves of types on the big fppf site. Coequalizer descent and the
group-sheaf quotient remain separate obligations.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfKernelPair

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

private noncomputable abbrev projectionQ :
    Spec (CommRingCat.of (SpinCoordQ M)) ⟶
      Spec (CommRingCat.of (CoinvariantsQ M)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))

/-- The scalar-action relation is the self-fiber product of the
candidate projection in big-fppf representable sheaves of types. -/
theorem scalarAction_bigFppf_isPullback :
    IsPullback
      ((Scheme.fppfTopology).yoneda.map
        (Spec.map (CommRingCat.ofHom (actionSourceQ M))))
      ((Scheme.fppfTopology).yoneda.map
        (Spec.map (CommRingCat.ofHom (actionTargetQ M))))
      ((Scheme.fppfTopology).yoneda.map (projectionQ M))
      ((Scheme.fppfTopology).yoneda.map (projectionQ M)) := by
  exact (SpinMuTwoGeneralCanonicalPullback.scalarAction_isPullback M).map
    (Scheme.fppfTopology).yoneda

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfKernelPair.scalarAction_bigFppf_isPullback

end CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfKernelPair
