import CliffAuto.Representability.SpinMuTwoClosed
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Surjectivity of the scalar μ₂ coordinate map

This is the coordinate-algebra part of the closed subgroup assertion in
`thm:short-exact-sequence` (auto-tex L3594–L3614). The Hopf compatibility,
centrality as a group scheme, quotient, and Picard statement are separate.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford Polynomial

namespace CliffAuto.Representability.SpinMuTwoSurj

open SpinMuTwoCoord SpinMuTwoClosed

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

set_option maxHeartbeats 1000000

/-- The scalar μ₂ coordinate map for `thm:short-exact-sequence`
(auto-tex L3594–L3614) is surjective; hence the underlying scheme map
is a closed immersion. This does not assert Hopf compatibility. -/
theorem scalarCoordHom_surjective : Function.Surjective (scalarCoordHom M).hom := by
  let e := TauCeti.RootsOfUnityGroup.adjoinRootEquiv (R := ℤ) 2
  have hgen : Algebra.adjoin ℤ
      ({MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)} :
        Set MuTwoCoord) = ⊤ := by
    calc
      Algebra.adjoin ℤ
          ({MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)} :
            Set MuTwoCoord) =
          (Algebra.adjoin ℤ {AdjoinRoot.root (Polynomial.X ^ 2 - 1 : ℤ[X])}).map
            e.toAlgHom := by
        rw [AlgHom.map_adjoin_singleton]
        change _ = Algebra.adjoin ℤ
          {e (AdjoinRoot.root (X ^ 2 - 1 : ℤ[X]))}
        rw [TauCeti.RootsOfUnityGroup.adjoinRootEquiv_root]
      _ = ⊤ := by
        rw [AdjoinRoot.adjoinRoot_eq_top, Algebra.map_top]
        exact (AlgHom.range_eq_top e.toAlgHom).2 e.surjective
  let f : (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem) : Type) →ₐ[ℤ]
      MuTwoCoord :=
    { (scalarCoordHom M).hom with
      commutes' := by
        intro n
        exact map_intCast (scalarCoordHom M).hom n }
  have hf : Function.Surjective f := by
    apply (AlgHom.range_eq_top f).1
    have hroot : ∃ x, (scalarCoordHom M).hom x =
        (((universalRoot : MuTwoCoordˣ) : MuTwoCoord)) :=
      ⟨_, scalarCoordHom_empty M⟩
    have hle : Algebra.adjoin ℤ
        ({MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)} :
          Set MuTwoCoord) ≤ f.range := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      obtain ⟨x, hx⟩ := hroot
      refine ⟨x, ?_⟩
      change (scalarCoordHom M).hom x =
        MonoidAlgebra.single (TauCeti.RootsOfUnityGroup.generator 2) (1 : ℤ)
      rw [hx]
      exact SpinMuTwoRoot.universalRoot_eq_generator
    rw [hgen] at hle
    exact le_antisymm le_top hle
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, hx⟩

/-- The underlying scalar map from the affine μ₂ scheme to the affine Spin scheme
is a closed immersion for `thm:short-exact-sequence` (auto-tex L3594–L3614).
Its group-scheme compatibility is a separate obligation. -/
theorem scalarScheme_isClosedImmersion :
    IsClosedImmersion (Spec.map (scalarCoordHom M)) :=
  IsClosedImmersion.spec_of_surjective _ (scalarCoordHom_surjective M)

#print axioms CliffAuto.Representability.SpinMuTwoSurj.scalarCoordHom_surjective
#print axioms CliffAuto.Representability.SpinMuTwoSurj.scalarScheme_isClosedImmersion

end CliffAuto.Representability.SpinMuTwoSurj
