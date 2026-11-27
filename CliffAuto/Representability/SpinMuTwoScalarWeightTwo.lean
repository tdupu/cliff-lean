import CliffAuto.Representability.SpinMuTwoComoduleTransport
import CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra
import CliffAuto.Representability.SpinMuTwoWeightTwo

/-!
# Two weights for the actual scalar action on Spin coordinates

The classified scalar μ₂ coaction on the chosen matrix-form Spin
coordinate algebra is transported through its checked Hopf-algebra
isomorphism to the standard integral group algebra. The generic
two-weight formulas therefore apply to this particular scalar action.
-/

namespace CliffAuto.Representability.SpinMuTwoScalarWeightTwo

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoScalarQuotientHopfIso SpinMuTwoQuotientComoduleAlgebra
open SpinMuTwoComoduleTransport SpinMuTwoWeightTwo SpinMuTwoRoot

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The classified scalar coaction on Spin coordinates, with its
coefficient Hopf algebra identified with the displayed μ₂ group algebra. -/
noncomputable def standardScalarComoduleAlgebra :
    ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  exact corestrictComoduleAlgebra
    (scalarQuotientDisplayedHopfIso M).hom.hom

/-- Every Spin coordinate is the sum of its even and odd scalar weights. -/
theorem scalar_even_add_odd (h : SpinCoord M) :
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
      standardScalarComoduleAlgebra M
    Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoord M) 1 h +
      Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoord M)
        (Multiplicative.ofAdd 1) h = h := by
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
    standardScalarComoduleAlgebra M
  exact even_add_odd (SpinCoord M) h

/-- The transported scalar coaction has exactly the two character terms. -/
theorem scalar_coact_even_odd (h : SpinCoord M) :
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
      standardScalarComoduleAlgebra M
    Comodule.coact (R := ℤ) (C := MuTwoCoord) h =
      (Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoord M) 1 h) ⊗ₜ[ℤ] 1 +
        (Comodule.weightProj ℤ (Multiplicative (ZMod 2)) (SpinCoord M)
          (Multiplicative.ofAdd 1) h) ⊗ₜ[ℤ]
            MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
    standardScalarComoduleAlgebra M
  exact coact_even_odd (SpinCoord M) h

#print axioms CliffAuto.Representability.SpinMuTwoScalarWeightTwo.standardScalarComoduleAlgebra
#print axioms CliffAuto.Representability.SpinMuTwoScalarWeightTwo.scalar_even_add_odd
#print axioms CliffAuto.Representability.SpinMuTwoScalarWeightTwo.scalar_coact_even_odd

end CliffAuto.Representability.SpinMuTwoScalarWeightTwo
