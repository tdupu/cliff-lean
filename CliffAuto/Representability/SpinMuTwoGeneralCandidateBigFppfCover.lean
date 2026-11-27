import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# The scalar coinvariant projection covers the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-form candidate projection is an fppf covering morphism of
schemes, so its singleton is a cover in Mathlib's big fppf site.
This is a scheme-level descent input; identifying the big-site
quotient sheaf and its kernel remains a separate obligation.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfCover

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCoinvariantFppfCover

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

private noncomputable abbrev projectionQ : Scheme :=
  Spec (CommRingCat.of (CoinvariantsQ M))

/-- The candidate projection is a single covering arrow in the big
fppf site of schemes. -/
theorem projectionQ_bigFppfCover :
    Presieve.singleton (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) ∈
      Scheme.fppfPrecoverage (projectionQ M) := by
  have h := projectionQ_fppfCover M
  letI : Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := h.1
  letI : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := h.2.1
  letI : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := h.2.2
  exact Scheme.Hom.singleton_mem_fppfPrecoverage _

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfCover.projectionQ_bigFppfCover

end CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfCover
