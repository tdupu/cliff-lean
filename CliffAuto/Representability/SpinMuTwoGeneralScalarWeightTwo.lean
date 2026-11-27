import CliffAuto.Representability.SpinMuTwoComoduleTransport
import CliffAuto.Representability.SpinMuTwoGeneralQuotientComoduleAlgebra
import CliffAuto.Representability.SpinMuTwoGeneralScalarQuotientHopfIso
import CliffAuto.Representability.SpinMuTwoWeightTwo

/-!
# Two weights for the generic scalar action on Spin coordinates

For each integral matrix form `CFq M`, the classified scalar μ₂ coaction
on chosen Spin coordinates is transported through the checked Hopf
isomorphism to the displayed integral μ₂ group algebra. The generic
two-character formulas then give the even and odd decomposition.
This is a weight input for `thm:short-exact-sequence`
(auto-tex L3594–L3614), not quotient representability.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralScalarWeightTwo

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralScalarQuotientHopfIso
open SpinMuTwoGeneralQuotientComoduleAlgebra
open SpinMuTwoComoduleTransport SpinMuTwoWeightTwo SpinMuTwoRoot

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoordQ := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoordQ :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoordQ M) (scalarIdealQ M)

private noncomputable instance : Module ℤ (SpinCoordQ M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoordQ M) := Algebra.toModule

/-- The generic scalar coaction with coefficients transported to the
displayed μ₂ Hopf algebra. -/
noncomputable def standardScalarComoduleAlgebraQ :
    ComoduleAlgebra ℤ MuTwoCoord (SpinCoordQ M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoordQ M) (SpinCoordQ M) :=
    scalarComoduleAlgebraQ M
  exact corestrictComoduleAlgebra
    (scalarQuotientQDisplayedHopfIso M).hom.hom

/-- Every generic Spin coordinate is the sum of its even and odd
scalar weights. -/
theorem scalar_even_add_oddQ (h : SpinCoordQ M) :
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoordQ M) :=
      standardScalarComoduleAlgebraQ M
    Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoordQ M) 1 h +
      Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoordQ M)
        (Multiplicative.ofAdd 1) h = h := by
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoordQ M) :=
    standardScalarComoduleAlgebraQ M
  exact even_add_odd (SpinCoordQ M) h

/-- The transported scalar coaction has exactly the two character terms. -/
theorem scalar_coact_even_oddQ (h : SpinCoordQ M) :
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoordQ M) :=
      standardScalarComoduleAlgebraQ M
    Comodule.coact (R := ℤ) (C := MuTwoCoord) h =
      (Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoordQ M) 1 h) ⊗ₜ[ℤ] 1 +
        (Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoordQ M)
          (Multiplicative.ofAdd 1) h) ⊗ₜ[ℤ]
            MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoordQ M) :=
    standardScalarComoduleAlgebraQ M
  exact coact_even_odd (SpinCoordQ M) h

#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarWeightTwo.standardScalarComoduleAlgebraQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarWeightTwo.scalar_even_add_oddQ
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarWeightTwo.scalar_coact_even_oddQ

end CliffAuto.Representability.SpinMuTwoGeneralScalarWeightTwo
