import CliffAuto.Representability.SpinMuTwoFiniteFlat
import CliffAuto.Representability.SpinMuTwoRelative

/-!
# The scalar relative μ₂ group scheme is finite flat

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the relative
group scheme already used to define the scalar inclusion has underlying
scheme `Spec ℤ[Multiplicative (ZMod 2)]`. Its structure map agrees with
the coordinate-algebra structure map, so the finite flat and fppf
properties proved there apply to this group scheme itself. The quotient
representability step remains separate.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat

open SpinMuTwoRelative SpinMuTwoRoot SpinMuTwoFiniteFlat

/-- The relative scalar group scheme's structure morphism is the expected
map of spectra from its integral coordinate algebra. -/
theorem muTwoRelative_structureMap :
    muTwoRelative.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord)) := by
  exact specZIsTerminal.hom_ext _ _

/-- The relative scalar μ₂ group scheme is finite over `Spec ℤ`. -/
theorem finite_muTwoRelative : IsFinite muTwoRelative.X.hom := by
  rw [muTwoRelative_structureMap]
  exact finite_muTwoSpec

/-- Its structure map is flat and surjective. -/
theorem flat_surjective_muTwoRelative :
    Flat muTwoRelative.X.hom ∧ Surjective muTwoRelative.X.hom := by
  rw [muTwoRelative_structureMap]
  exact flat_surjective_muTwoSpec

/-- The relative scalar μ₂ structure map is an fppf cover. -/
theorem fppfCover_muTwoRelative :
    Surjective muTwoRelative.X.hom ∧ Flat muTwoRelative.X.hom ∧
      LocallyOfFinitePresentation muTwoRelative.X.hom := by
  rw [muTwoRelative_structureMap]
  exact fppfCover_muTwoSpec

#print axioms CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat.muTwoRelative_structureMap
#print axioms CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat.finite_muTwoRelative
#print axioms CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat.flat_surjective_muTwoRelative
#print axioms CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat.fppfCover_muTwoRelative

end CliffAuto.Representability.SpinMuTwoRelativeFiniteFlat
