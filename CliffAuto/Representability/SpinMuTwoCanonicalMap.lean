import CliffAuto.Representability.SpinMuTwoFppfRepresentabilityCriterion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The scalar action relation in affine Hopf coordinates

For the matrix-form part of `thm:short-exact-sequence` (auto-tex
L3594–L3614), the canonical map from the tensor square of Spin
over the scalar coinvariants to Spin tensored with the scalar subgroup
coordinates is surjective. Thus the associated morphism of affine
schemes is a closed immersion. This is one input to an affine quotient
construction over `ℤ`; it does not establish that the map is an
isomorphism or that Spin is faithfully flat over its coinvariants.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoCanonicalMap

open SpinMuTwoHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar action relation maps surjectively on coordinate rings
to the tensor product with the classified scalar subgroup. -/
theorem scalarCanonicalMap_surjective :
    Function.Surjective (scalarIdeal M).canonicalMap :=
  TauCeti.HopfIdeal.canonicalMap_surjective (scalarIdeal M)

/-- Geometrically, the scalar action relation is a closed immersion
into the kernel pair over the candidate affine coinvariant quotient. -/
theorem scalarCanonicalMap_spec_closedImmersion :
    IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (scalarIdeal M).canonicalMap.toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (scalarCanonicalMap_surjective M)

#print axioms CliffAuto.Representability.SpinMuTwoCanonicalMap.scalarCanonicalMap_surjective
#print axioms CliffAuto.Representability.SpinMuTwoCanonicalMap.scalarCanonicalMap_spec_closedImmersion

end CliffAuto.Representability.SpinMuTwoCanonicalMap
