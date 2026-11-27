import CliffAuto.Representability.SpinMuTwoCoord
import CliffAuto.Representability.SpinMuTwoEval

/-!
# The scalar Spin point at every μ₂-point

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this checks the
coordinate map for the central scalar inclusion on every `R`-point. The
closed immersion, Hopf compatibility, and quotient theorem are separate.
-/

open CategoryTheory AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoScalar

open SpinMuTwoCoord SpinMuTwoEval

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- For the scalar inclusion in `thm:short-exact-sequence` (auto-tex
L3594–L3614), evaluation of the coordinate map at the group-algebra point
associated to `ζ` recovers the scalar element of `Spin_Q(R)`. The Hopf map,
closed immersion, and quotient remain separate obligations. -/
theorem scalarCoordHom_at_root {R : Type} [CommRing R]
    (ζ : rootsOfUnity 2 R) :
    ((CFQ M).spinIso.hom.app (CommRingCat.of R))
      (scalarCoordHom M ≫ CommRingCat.ofHom (pointOfRoot ζ).toRingHom) =
        (CFQ M).muTwo R ζ := by
  rw [scalarCoordHom_baseChange M (pointOfRoot ζ).toRingHom]
  apply Subtype.ext
  rw [(CFQ M).muTwo_natural]
  change algebraMap R _ ((pointOfRoot ζ) (((universalRoot : MuTwoCoordˣ) : MuTwoCoord))) =
    algebraMap R _ (((ζ : Rˣ) : R))
  rw [pointOfRoot_universalRoot]

#print axioms CliffAuto.Representability.SpinMuTwoScalar.scalarCoordHom_at_root

end CliffAuto.Representability.SpinMuTwoScalar
