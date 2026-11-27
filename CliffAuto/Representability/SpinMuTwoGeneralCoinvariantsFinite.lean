import CliffAuto.Representability.SpinMuTwoGeneralActionCoinvariants
import CliffAuto.Representability.SpinMuTwoGeneralChosenCoordIso
import Mathlib.RingTheory.FiniteType

/-!
# Finiteness over generic scalar coinvariants

For every integral matrix form `CFq M`, the chosen Spin coordinates are
of finite type over `ℤ`. Their checked integrality over the scalar
coinvariants then makes them a finite module over those coinvariants.
This is a quotient-map prerequisite for `thm:short-exact-sequence`
(auto-tex L3594–L3614), not affine quotient representability.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantsFinite

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionCoinvariants

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev RawSpinCoordQ :=
  MvPolynomial (Finset (Fin m)) ℤ ⧸
    zeroIdeal ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)

/-- The generic chosen abstract Spin coordinates inherit finite type from
their explicit finite-variable polynomial-quotient presentation. -/
theorem finiteType_spinCoordQ : Algebra.FiniteType ℤ (SpinCoordQ M) := by
  have hRaw : Algebra.FiniteType ℤ (RawSpinCoordQ M) := inferInstance
  have hLift : Algebra.FiniteType ℤ (ULift (RawSpinCoordQ M)) :=
    Algebra.FiniteType.equiv hRaw ULift.algEquiv.symm
  exact Algebra.FiniteType.equiv hLift
    (SpinMuTwoGeneralChosenCoordIso.chosenSpinAlgEquivQ M)

/-- The chosen Spin coordinate algebra is a finite module over its
classified scalar Hopf coinvariant subring. -/
theorem moduleFinite_spinOverCoinvariantsQ :
    Module.Finite (scalarIdealQ M).coinvariants.toSubring (SpinCoordQ M) := by
  let B := (scalarIdealQ M).coinvariants.toSubring
  letI : Algebra.FiniteType ℤ (SpinCoordQ M) := finiteType_spinCoordQ M
  letI : SMul ℤ B := Algebra.toSMul
  letI : SMul ℤ (SpinCoordQ M) := Algebra.toSMul
  letI : IsScalarTower ℤ B (SpinCoordQ M) :=
    IsScalarTower.of_algebraMap_eq' (by ext z; simp)
  have hftB : Algebra.FiniteType B (SpinCoordQ M) :=
    Algebra.FiniteType.of_restrictScalars_finiteType
      (R := ℤ) (S := B) (A := SpinCoordQ M)
  letI : Algebra.IsIntegral B (SpinCoordQ M) := spinIntegralQ_coinvariants M
  exact Algebra.IsIntegral.finite (h' := hftB)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantsFinite.finiteType_spinCoordQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantsFinite.moduleFinite_spinOverCoinvariantsQ

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantsFinite
