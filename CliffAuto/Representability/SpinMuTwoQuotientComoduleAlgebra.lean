import CliffAuto.Representability.SpinMuTwoQuotientComodule
import CliffAuto.Representability.SpinMuTwoActionTarget
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra

/-!
# The scalar quotient coaction is an algebra action

For the matrix-form case of `thm:short-exact-sequence` (auto-tex
L3594–L3614), the classified scalar Hopf quotient coacts on the
chosen Spin coordinate algebra by algebra homomorphisms. This is the
multiplicative input for the proposed μ₂ weight grading. It does not
establish faithful flatness or affine quotient representability.
-/

namespace CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoQuotientComodule SpinMuTwoActionTarget

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The scalar quotient coaction is the already constructed quotient
coproduct algebra map. -/
theorem scalar_coact_eq_algHom (h : SpinCoord M) :
    letI : Comodule ℤ (ScalarCoord M) (SpinCoord M) := scalarComodule M
    Comodule.coact (R := ℤ) (C := ScalarCoord M) h =
      mapQuot M (comulMap M h) := by
  rw [scalar_coact]
  rfl

/-- The scalar quotient gives a comodule algebra structure on Spin
coordinates. -/
noncomputable def scalarComoduleAlgebra :
    ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) where
  __ := scalarComodule M
  coact_one := by
    rw [scalar_coact_eq_algHom]
    simp
  coact_mul a b := by
    rw [scalar_coact_eq_algHom, scalar_coact_eq_algHom,
      scalar_coact_eq_algHom]
    simp

/-- The invariant algebra of the scalar quotient coaction is the
classified Hopf-coinvariant algebra. -/
theorem scalar_coinvariants_eq :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    ComoduleAlgebra.coinvariants ℤ (ScalarCoord M) (SpinCoord M) =
      (scalarIdeal M).coinvariants := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  ext h
  change (letI : Comodule ℤ (ScalarCoord M) (SpinCoord M) := scalarComodule M
    h ∈ Comodule.fixedSubcomodule ℤ (ScalarCoord M) (SpinCoord M)) ↔
      h ∈ (scalarIdeal M).coinvariants
  exact fixed_iff_coinvariant M h

#print axioms CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra.scalar_coact_eq_algHom
#print axioms CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra.scalarComoduleAlgebra
#print axioms CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra.scalar_coinvariants_eq

end CliffAuto.Representability.SpinMuTwoQuotientComoduleAlgebra
