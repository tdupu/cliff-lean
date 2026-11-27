import CliffAuto.Representability.SpinMuTwoCanonicalInjective
import CliffAuto.Representability.SpinMuTwoCanonicalMap
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# The scalar action relation is the candidate quotient kernel pair

For the matrix-form case of `thm:short-exact-sequence` (auto-tex
L3594–L3614), the scalar Hopf-ideal canonical map is bijective. Its
opposite map on affine spectra is therefore an isomorphism. This is
the affine-scheme kernel-pair comparison, prior to identifying the
candidate coinvariant scheme with the fppf quotient sheaf.
-/

open AlgebraicGeometry CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoCanonicalSchemeIso

open SpinMuTwoHopfIdeal SpinMuTwoCanonicalInjective

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar action relation is isomorphic to the fiber product over
the candidate affine coinvariant quotient, in the chosen matrix-form
Spin Hopf coordinates. -/
theorem scalarCanonicalMap_spec_isIso :
    IsIso (Spec.map
      (CommRingCat.ofHom (scalarIdeal M).canonicalMap.toRingHom)) := by
  apply (isIso_SpecMap_iff).2
  exact scalar_canonicalMap_bijective M

#print axioms CliffAuto.Representability.SpinMuTwoCanonicalSchemeIso.scalarCanonicalMap_spec_isIso

end CliffAuto.Representability.SpinMuTwoCanonicalSchemeIso
