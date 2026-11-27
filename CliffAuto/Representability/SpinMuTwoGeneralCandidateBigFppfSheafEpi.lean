import CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfCover
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# The scalar coinvariant projection is epi on the big fppf site

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
matrix-form candidate projection is locally surjective as a map
between the representable sheaves of types on Mathlib's big fppf
site of schemes. Thus it is an epimorphism there. Identification of
the group-sheaf quotient and its kernel is separate.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfSheafEpi

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCandidateBigFppfCover

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

private noncomputable abbrev projectionQ :
    Spec (CommRingCat.of (SpinCoordQ M)) ⟶
      Spec (CommRingCat.of (CoinvariantsQ M)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))

/-- The candidate projection is locally surjective as a morphism
of representable sheaves on the big fppf site. -/
theorem projectionQ_bigFppfYoneda_locallySurjective :
    Sheaf.IsLocallySurjective
      ((Scheme.fppfTopology).yoneda.map (projectionQ M)) := by
  let π := projectionQ M
  have hcover : Sieve.generate (Presieve.singleton π) ∈
      Scheme.fppfTopology (Spec (CommRingCat.of (CoinvariantsQ M))) :=
    Precoverage.generate_mem_toGrothendieck (projectionQ_bigFppfCover M)
  constructor
  intro U s
  change (Presheaf.imageSieve
    ((Scheme.fppfTopology).yoneda.map π).hom s) ∈ Scheme.fppfTopology U
  refine Scheme.fppfTopology.superset_covering ?_
    (Scheme.fppfTopology.pullback_stable (s : U ⟶ _) hcover)
  intro V g hg
  change (Sieve.generate (Presieve.singleton π)).arrows (g ≫ s) at hg
  obtain ⟨Z, h, k, hk, heq⟩ := hg
  cases hk
  change ∃ t : V ⟶ Spec (CommRingCat.of (SpinCoordQ M)),
    t ≫ π = g ≫ s
  exact ⟨h, heq⟩

/-- The candidate projection is epimorphic as a map of
representable sheaves of types on the big fppf site. -/
theorem projectionQ_bigFppfYoneda_epi :
    Epi ((Scheme.fppfTopology).yoneda.map (projectionQ M)) := by
  letI : Sheaf.IsLocallySurjective
      ((Scheme.fppfTopology).yoneda.map (projectionQ M)) :=
    projectionQ_bigFppfYoneda_locallySurjective M
  infer_instance

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfSheafEpi.projectionQ_bigFppfYoneda_locallySurjective
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfSheafEpi.projectionQ_bigFppfYoneda_epi

end CliffAuto.Representability.SpinMuTwoGeneralCandidateBigFppfSheafEpi
