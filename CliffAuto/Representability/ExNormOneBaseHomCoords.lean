import CliffAuto.Representability.ExNormOneScalarRescale

/-!
# Coordinates under the tensor-product Hom equivalence

For `L8290-example` (auto tex lines 7994–7998), these identities expose
the universal coordinates in the scalar-extended integral algebra. They
prepare the comparison of the actual base-changed rescaling morphism with
the pointwise equivalence. No scheme isomorphism is claimed here.
-/

namespace CliffAuto.Representability.ExNormOneBaseHomCoords

open CliffAuto.Representability.ExNormOneBaseChangeTensor
open CliffAuto.Representability.ExNormOneBaseChangeNatural
open CliffAuto.Representability.ExNormOneScalarRescale
open CliffAuto.Representability.ExNormOneIntegralRescaleCoordinates
open CliffAuto.Representability.ExNormOneCoord

theorem baseHomEquiv_x (n : ℤ) (R : CommAlgCat ℚ)
    (φ : BaseCoord n →ₐ[ℚ] R) :
    (baseHomEquiv n R φ) (integralX n) = φ (baseX n) := by
  rfl

theorem baseHomEquiv_y (n : ℤ) (R : CommAlgCat ℚ)
    (φ : BaseCoord n →ₐ[ℚ] R) :
    (baseHomEquiv n R φ) (integralY n) = φ (baseY n) := by
  rfl

/-- The two scalar-extended coordinates determine an algebra map. -/
theorem baseAlgHom_ext (n : ℤ) (R : CommAlgCat.{0} ℚ)
    {φ ψ : BaseCoord n →ₐ[ℚ] R}
    (hx : φ (baseX n) = ψ (baseX n))
    (hy : φ (baseY n) = ψ (baseY n)) : φ = ψ := by
  apply (baseHomEquiv n R).injective
  have h : ExNormOneCoord.coordinateHomEquiv.{0} n R (baseHomEquiv n R φ) =
      ExNormOneCoord.coordinateHomEquiv.{0} n R (baseHomEquiv n R ψ) := by
    apply CliffAuto.Representability.ExNormOneScheme.Point.ext
    · change (baseHomEquiv n R φ) (integralX n) =
          (baseHomEquiv n R ψ) (integralX n)
      rw [baseHomEquiv_x, baseHomEquiv_x]
      exact hx
    · change (baseHomEquiv n R φ) (integralY n) =
          (baseHomEquiv n R ψ) (integralY n)
      rw [baseHomEquiv_y, baseHomEquiv_y]
      exact hy
  exact (ExNormOneCoord.coordinateHomEquiv.{0} n R).injective h

#print axioms baseHomEquiv_x
#print axioms baseHomEquiv_y
#print axioms baseAlgHom_ext

end CliffAuto.Representability.ExNormOneBaseHomCoords
