import CliffAuto.Representability.SpinMuTwoActionCoinvariants
import CliffAuto.Representability.SpinChosenCoordIso
import Mathlib.RingTheory.FiniteType

/-!
# Finiteness over the scalar coinvariants

For matrix-form `Q` in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the chosen Spin coordinates are of finite type over
`ℤ`. Together with their checked integrality over the scalar
coinvariants, this makes them a finite module over those coinvariants.
This is an intermediate quotient-map property, not representability.
-/

namespace CliffAuto.Representability.SpinMuTwoCoinvariantsFinite

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoActionCoinvariants

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev RawSpinCoord :=
  MvPolynomial (Finset (Fin (m + 3))) ℤ ⧸
    zeroIdeal ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)

/-- The chosen abstract Spin coordinates inherit finite type from their
explicit finite-variable polynomial-quotient presentation. -/
theorem finiteType_spinCoord : Algebra.FiniteType ℤ (SpinCoord M) := by
  have hRaw : Algebra.FiniteType ℤ (RawSpinCoord M) := inferInstance
  have hLift : Algebra.FiniteType ℤ (ULift (RawSpinCoord M)) :=
    Algebra.FiniteType.equiv hRaw ULift.algEquiv.symm
  exact Algebra.FiniteType.equiv hLift (SpinChosenCoordIso.chosenSpinAlgEquiv M)

/-- The chosen Spin coordinate algebra is a finite module over its
classified scalar Hopf coinvariant subring. -/
theorem moduleFinite_spinOverCoinvariants :
    Module.Finite (scalarIdeal M).coinvariants.toSubring (SpinCoord M) := by
  let B := (scalarIdeal M).coinvariants.toSubring
  letI : Algebra.FiniteType ℤ (SpinCoord M) := finiteType_spinCoord M
  letI : SMul ℤ B := Algebra.toSMul
  letI : SMul ℤ (SpinCoord M) := Algebra.toSMul
  letI : IsScalarTower ℤ B (SpinCoord M) :=
    IsScalarTower.of_algebraMap_eq' (by ext z; simp)
  have hftB : Algebra.FiniteType B (SpinCoord M) :=
    Algebra.FiniteType.of_restrictScalars_finiteType
      (R := ℤ) (S := B) (A := SpinCoord M)
  letI : Algebra.IsIntegral B (SpinCoord M) := spinIntegral_coinvariants M
  exact Algebra.IsIntegral.finite (h' := hftB)

#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantsFinite.finiteType_spinCoord
#print axioms CliffAuto.Representability.SpinMuTwoCoinvariantsFinite.moduleFinite_spinOverCoinvariants

end CliffAuto.Representability.SpinMuTwoCoinvariantsFinite
