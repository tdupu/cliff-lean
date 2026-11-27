import CliffAuto.Representability.SpinMuTwoCoinvariantsFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The affine coinvariant projection

For the matrix-form case of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the checked integrality and finite-module
structure make the projection from Spin to the spectrum of its
classified scalar Hopf coinvariants finite and surjective. These
properties alone do not identify the latter with the fppf quotient.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoCoinvariantProjection

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionCoinvariants SpinMuTwoCoinvariantsFinite

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev Coinvariants := (scalarIdeal M).coinvariants.toSubring

/-- The inclusion of scalar coinvariants into the chosen Spin coordinate
algebra is a finite ring map. -/
theorem coinvariantMap_finite :
    (algebraMap (Coinvariants M) (SpinCoord M)).Finite := by
  exact RingHom.finite_algebraMap.mpr (moduleFinite_spinOverCoinvariants M)

/-- The candidate affine quotient projection is a finite morphism. -/
theorem projection_isFinite :
    IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  rw [IsFinite.SpecMap_iff]
  exact coinvariantMap_finite M

/-- The candidate affine quotient projection is surjective on its
underlying topological spaces by lying over for the integral inclusion. -/
theorem projection_surjective :
    Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (Coinvariants M) (SpinCoord M)))) := by
  letI : Algebra.IsIntegral (Coinvariants M) (SpinCoord M) :=
    spinIntegral_coinvariants M
  have hinj : Function.Injective (algebraMap (Coinvariants M) (SpinCoord M)) := by
    intro x y h
    exact Subtype.ext h
  letI : FaithfulSMul (Coinvariants M) (SpinCoord M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact ⟨Algebra.IsIntegral.comap_surjective _ _⟩

#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantProjection.coinvariantMap_finite
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantProjection.projection_isFinite
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantProjection.projection_surjective

end CliffAuto.Representability.SpinMuTwoCoinvariantProjection
