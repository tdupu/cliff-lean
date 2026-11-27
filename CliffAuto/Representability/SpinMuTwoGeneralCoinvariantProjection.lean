import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantsFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The generic affine coinvariant projection

For each integral matrix form `CFq M`, the checked integral and
finite-module structure makes the projection from Spin to the
spectrum of its classified scalar Hopf coinvariants finite and
surjective. This is a prerequisite for `thm:short-exact-sequence`
(auto-tex L3594–L3614); it does not identify the fppf quotient.
-/

open AlgebraicGeometry

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantProjection

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionCoinvariants SpinMuTwoGeneralCoinvariantsFinite

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev CoinvariantsQ := (scalarIdealQ M).coinvariants.toSubring

/-- The inclusion of generic scalar coinvariants into chosen Spin
coordinates is a finite ring map. -/
theorem coinvariantMapQ_finite :
    (algebraMap (CoinvariantsQ M) (SpinCoordQ M)).Finite := by
  exact RingHom.finite_algebraMap.mpr (moduleFinite_spinOverCoinvariantsQ M)

/-- The generic candidate affine quotient projection is finite. -/
theorem projectionQ_isFinite :
    IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := by
  rw [IsFinite.SpecMap_iff]
  exact coinvariantMapQ_finite M

/-- The generic candidate affine quotient projection is surjective
by lying over for the integral inclusion. -/
theorem projectionQ_surjective :
    Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (CoinvariantsQ M) (SpinCoordQ M)))) := by
  letI : Algebra.IsIntegral (CoinvariantsQ M) (SpinCoordQ M) :=
    spinIntegralQ_coinvariants M
  have hinj : Function.Injective (algebraMap (CoinvariantsQ M) (SpinCoordQ M)) := by
    intro x y h
    exact Subtype.ext h
  letI : FaithfulSMul (CoinvariantsQ M) (SpinCoordQ M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact ⟨Algebra.IsIntegral.comap_surjective _ _⟩

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantProjection.coinvariantMapQ_finite
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantProjection.projectionQ_isFinite
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantProjection.projectionQ_surjective

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantProjection
