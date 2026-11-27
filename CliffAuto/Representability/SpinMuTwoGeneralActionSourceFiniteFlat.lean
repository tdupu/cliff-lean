import CliffAuto.Representability.SpinMuTwoGeneralHopfPresentation
import CliffAuto.Representability.SpinMuTwoChosenFiniteFlat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Finite flat source of the generic scalar action relation

For every integral matrix form `CFq M`, the projection from
`Spin_q ×_{Spec ℤ} μ₂` to `Spin_q` is a base change of the finite
fppf structure map of μ₂. This supplies the source condition for
the finite locally free equivalence-relation quotient route.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralActionSourceFiniteFlat

open SpinMuTwoGeneralHopfPresentation SpinMuTwoHopfPresentation
open SpinMuTwoChosenFiniteFlat

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The first projection from the generic scalar action source is finite. -/
theorem finite_scalarActionSourceQ :
    IsFinite (pullback.fst
      (F.obj (spinHopfObjQ M)).X.hom (F.obj muTwoHopfObj).X.hom) := by
  letI : IsFinite (F.obj muTwoHopfObj).X.hom := finite_chosenMuTwo
  infer_instance

/-- The first projection from the generic scalar action source is
an fppf cover. -/
theorem fppfCover_scalarActionSourceQ :
    Surjective (pullback.fst
      (F.obj (spinHopfObjQ M)).X.hom (F.obj muTwoHopfObj).X.hom) ∧
    Flat (pullback.fst
      (F.obj (spinHopfObjQ M)).X.hom (F.obj muTwoHopfObj).X.hom) ∧
    LocallyOfFinitePresentation (pullback.fst
      (F.obj (spinHopfObjQ M)).X.hom (F.obj muTwoHopfObj).X.hom) := by
  obtain ⟨hs, hf, hp⟩ := fppfCover_chosenMuTwo
  letI : Surjective (F.obj muTwoHopfObj).X.hom := hs
  letI : Flat (F.obj muTwoHopfObj).X.hom := hf
  letI : LocallyOfFinitePresentation (F.obj muTwoHopfObj).X.hom := hp
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionSourceFiniteFlat.finite_scalarActionSourceQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralActionSourceFiniteFlat.fppfCover_scalarActionSourceQ

end CliffAuto.Representability.SpinMuTwoGeneralActionSourceFiniteFlat
