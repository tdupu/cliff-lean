import CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat
import CliffAuto.Representability.SpinMuTwoHopfPresentation

/-!
# Finite flatness of the chosen scalar Hopf presentation

The abstract Hopf presentation selected for the scalar group in
`thm:short-exact-sequence` (auto-tex L3594–L3614) is isomorphic, over
`Spec ℤ`, to the explicit relative μ₂ scheme. Consequently its structure
map has the same finite flat and fppf properties. This does not identify
the chosen coordinate algebra explicitly with `ℤ[t]/(t²-1)`.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoChosenFiniteFlat

open SpinMuTwoHopfPresentation SpinMuTwoRelative SpinMuTwoRelativeFiniteFlat

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The structure map of the chosen Hopf spectrum factors through the
checked isomorphism to the explicit relative μ₂ group scheme. -/
theorem chosen_structureMap :
    (F.obj muTwoHopfObj).X.hom =
      (muTwoHopfIso.hom.hom.hom.left) ≫ muTwoRelative.X.hom := by
  exact (muTwoHopfIso.hom.hom.hom).w.symm

/-- The chosen abstract μ₂ Hopf spectrum is finite over `Spec ℤ`. -/
theorem finite_chosenMuTwo : IsFinite (F.obj muTwoHopfObj).X.hom := by
  rw [chosen_structureMap]
  haveI : IsIso muTwoHopfIso.hom.hom.hom := inferInstance
  haveI : IsIso muTwoHopfIso.hom.hom.hom.left := inferInstance
  letI : IsFinite muTwoRelative.X.hom := finite_muTwoRelative
  infer_instance

/-- The chosen abstract μ₂ Hopf spectrum is flat, surjective, and locally
of finite presentation over `Spec ℤ`. -/
theorem fppfCover_chosenMuTwo :
    Surjective (F.obj muTwoHopfObj).X.hom ∧
      Flat (F.obj muTwoHopfObj).X.hom ∧
      LocallyOfFinitePresentation (F.obj muTwoHopfObj).X.hom := by
  rw [chosen_structureMap]
  haveI : IsIso muTwoHopfIso.hom.hom.hom := inferInstance
  haveI : IsIso muTwoHopfIso.hom.hom.hom.left := inferInstance
  obtain ⟨hs, hf, hp⟩ := fppfCover_muTwoRelative
  letI : Surjective muTwoRelative.X.hom := hs
  letI : Flat muTwoRelative.X.hom := hf
  letI : LocallyOfFinitePresentation muTwoRelative.X.hom := hp
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The chosen μ₂ Hopf coordinate algebra map is finite over `ℤ`. -/
theorem finite_algebraMap_chosenMuTwo :
    (algebraMap ℤ muTwoHopfObj.unop).Finite := by
  have h := finite_chosenMuTwo
  change IsFinite (Spec.map
    (CommRingCat.ofHom (algebraMap ℤ muTwoHopfObj.unop))) at h
  rw [IsFinite.SpecMap_iff] at h
  change (algebraMap ℤ muTwoHopfObj.unop).Finite at h
  exact h

/-- The chosen μ₂ Hopf coordinate algebra map is faithfully flat over `ℤ`. -/
theorem faithfullyFlat_algebraMap_chosenMuTwo :
    (algebraMap ℤ muTwoHopfObj.unop).FaithfullyFlat := by
  have h := fppfCover_chosenMuTwo
  have hf : Flat (F.obj muTwoHopfObj).X.hom ∧
      Surjective (F.obj muTwoHopfObj).X.hom := ⟨h.2.1, h.1⟩
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ muTwoHopfObj.unop))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℤ muTwoHopfObj.unop))) at hf
  rw [flat_and_surjective_SpecMap_iff] at hf
  change (algebraMap ℤ muTwoHopfObj.unop).FaithfullyFlat at hf
  exact hf

/-- The chosen μ₂ Hopf coordinate algebra is finitely presented over `ℤ`. -/
theorem finitePresentation_chosenMuTwo :
    (algebraMap ℤ muTwoHopfObj.unop).FinitePresentation := by
  have h := (fppfCover_chosenMuTwo).2.2
  change LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ muTwoHopfObj.unop))) at h
  rw [LocallyOfFinitePresentation.SpecMap_iff] at h
  exact h

#print axioms CliffAuto.Representability.SpinMuTwoChosenFiniteFlat.chosen_structureMap
#print axioms CliffAuto.Representability.SpinMuTwoChosenFiniteFlat.finite_chosenMuTwo
#print axioms CliffAuto.Representability.SpinMuTwoChosenFiniteFlat.fppfCover_chosenMuTwo
#print axioms CliffAuto.Representability.SpinMuTwoChosenFiniteFlat.finite_algebraMap_chosenMuTwo
#print axioms CliffAuto.Representability.SpinMuTwoChosenFiniteFlat.faithfullyFlat_algebraMap_chosenMuTwo
#print axioms CliffAuto.Representability.SpinMuTwoChosenFiniteFlat.finitePresentation_chosenMuTwo

end CliffAuto.Representability.SpinMuTwoChosenFiniteFlat
