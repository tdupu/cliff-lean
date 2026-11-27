import CliffAuto.Representability.SpinMuTwoRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Finite free coordinates for the integral μ₂ group scheme

The proof of `thm:short-exact-sequence` (auto-tex L3594–L3614) uses that
`μ₂` is finite locally free over `ℤ`. Its group-algebra coordinate ring has
the standard basis indexed by `Multiplicative (ZMod 2)`, so it is free of
rank two and faithfully flat over `ℤ`. These are coordinate-ring
prerequisites; no quotient representability is asserted here.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFlat

open SpinMuTwoRoot
open AlgebraicGeometry

/-- The integral coordinate ring of `μ₂` is a free `ℤ`-module. -/
theorem moduleFree_muTwoCoord : Module.Free ℤ MuTwoCoord := by
  infer_instance

/-- The integral coordinate ring of `μ₂` is a finite `ℤ`-module. -/
theorem moduleFinite_muTwoCoord : Module.Finite ℤ MuTwoCoord := by
  exact Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ)

/-- The standard group-algebra basis has two elements. -/
theorem finrank_muTwoCoord : Module.finrank ℤ MuTwoCoord = 2 := by
  let _ : Module.Finite ℤ MuTwoCoord := moduleFinite_muTwoCoord
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ)]
  simp

/-- The integral `μ₂` coordinate ring is faithfully flat over `ℤ`. -/
theorem moduleFaithfullyFlat_muTwoCoord : Module.FaithfullyFlat ℤ MuTwoCoord := by
  let _ : Module.Free ℤ MuTwoCoord := moduleFree_muTwoCoord
  infer_instance

/-- The structure map of the integral `μ₂` coordinate scheme is finite. -/
theorem finite_muTwoSpec :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord))) := by
  rw [IsFinite.SpecMap_iff]
  change (algebraMap ℤ MuTwoCoord).Finite
  rw [RingHom.finite_algebraMap]
  exact moduleFinite_muTwoCoord

/-- The structure map of the integral `μ₂` coordinate scheme is faithfully flat. -/
theorem flat_surjective_muTwoSpec :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord))) := by
  rw [flat_and_surjective_SpecMap_iff]
  change (algebraMap ℤ MuTwoCoord).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  exact moduleFaithfullyFlat_muTwoCoord

/-- Over the Noetherian base `ℤ`, the finite μ₂ coordinate algebra is
finitely presented as an algebra. -/
theorem finitePresentation_muTwoCoord :
    (algebraMap ℤ MuTwoCoord).FinitePresentation := by
  have hft : Algebra.FiniteType ℤ MuTwoCoord :=
    (moduleFinite_muTwoCoord).finiteType
  have hfp : Algebra.FinitePresentation ℤ MuTwoCoord :=
    Algebra.FinitePresentation.of_finiteType.mp hft
  exact RingHom.finitePresentation_algebraMap.mpr hfp

/-- The structure map of integral μ₂ is an fppf covering morphism. -/
theorem fppfCover_muTwoSpec :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord))) ∧
      Flat (Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord))) ∧
      LocallyOfFinitePresentation
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ MuTwoCoord))) := by
  refine ⟨(flat_surjective_muTwoSpec).2, (flat_surjective_muTwoSpec).1, ?_⟩
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  change (algebraMap ℤ MuTwoCoord).FinitePresentation
  exact finitePresentation_muTwoCoord

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.moduleFree_muTwoCoord
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.moduleFinite_muTwoCoord
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.finrank_muTwoCoord
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.moduleFaithfullyFlat_muTwoCoord
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.finite_muTwoSpec
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.flat_surjective_muTwoSpec
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.finitePresentation_muTwoCoord
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFlat.fppfCover_muTwoSpec

end CliffAuto.Representability.SpinMuTwoFiniteFlat
