import CliffAuto.Representability.SpinMuTwoChosenFiniteFlat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The source of the scalar action relation is finite flat over Spin

For matrix-form `Spin_Q` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the first projection from
`Spin_Q ×_{Spec ℤ} μ₂` is a base change of the checked finite fppf
structure map of scalar `μ₂`. These are the finite-locally-free source
properties needed by the manuscript's affine equivalence-relation
quotient route. This file does not construct that quotient.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoActionSourceFiniteFlat

open SpinMuTwoHopfPresentation SpinMuTwoChosenFiniteFlat

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The first projection from the scalar action source is finite. -/
theorem finite_scalarActionSource :
    IsFinite (pullback.fst
      (F.obj (spinHopfObj M)).X.hom (F.obj muTwoHopfObj).X.hom) := by
  letI : IsFinite (F.obj muTwoHopfObj).X.hom := finite_chosenMuTwo
  infer_instance

/-- The first projection from the scalar action source is an fppf cover. -/
theorem fppfCover_scalarActionSource :
    Surjective (pullback.fst
      (F.obj (spinHopfObj M)).X.hom (F.obj muTwoHopfObj).X.hom) ∧
    Flat (pullback.fst
      (F.obj (spinHopfObj M)).X.hom (F.obj muTwoHopfObj).X.hom) ∧
    LocallyOfFinitePresentation (pullback.fst
      (F.obj (spinHopfObj M)).X.hom (F.obj muTwoHopfObj).X.hom) := by
  obtain ⟨hs, hf, hp⟩ := fppfCover_chosenMuTwo
  letI : Surjective (F.obj muTwoHopfObj).X.hom := hs
  letI : Flat (F.obj muTwoHopfObj).X.hom := hf
  letI : LocallyOfFinitePresentation (F.obj muTwoHopfObj).X.hom := hp
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms CliffAuto.Representability.SpinMuTwoActionSourceFiniteFlat.finite_scalarActionSource
#print axioms CliffAuto.Representability.SpinMuTwoActionSourceFiniteFlat.fppfCover_scalarActionSource

end CliffAuto.Representability.SpinMuTwoActionSourceFiniteFlat
