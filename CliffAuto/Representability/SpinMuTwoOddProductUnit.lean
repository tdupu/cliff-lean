import CliffAuto.Representability.SpinMuTwoStrongGrading
import CliffAuto.Representability.SpinMuTwoStandardGaloisSurjective

/-!
# Odd scalar Spin coordinates generate the unit

For the chosen matrix-form Spin coordinate algebra, the displayed
μ₂ Galois map is surjective. The generic strong-grading argument
therefore puts the unit in the ℤ-span of products of two odd scalar
weights. This is one algebraic step toward the affine quotient clause
of `thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoOddProductUnit

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoRoot
open SpinMuTwoScalarQuotientHopfIso SpinMuTwoScalarWeightTwo
open SpinMuTwoQuotientComoduleAlgebra SpinMuTwoGaloisTransport

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

private theorem old_coinvariant_mem (b : (scalarIdeal M).coinvariants) :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    algebraMap (scalarIdeal M).coinvariants (SpinCoord M) b ∈
      ComoduleAlgebra.coinvariants ℤ (ScalarCoord M) (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  rw [scalar_coinvariants_eq M]
  exact b.property

set_option maxRecDepth 2048 in
/-- The unit is a finite ℤ-linear combination of products of two odd
weights for the classified scalar μ₂ action on matrix-form Spin. -/
theorem spin_one_mem_oddProductSpan :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
    (1 : SpinCoord M) ∈
      SpinMuTwoStrongGrading.oddProductSpan (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
  let hB := coinvariant_after_corestrict
    (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M))
    (old_coinvariant_mem M)
  let β := ComoduleAlgebra.galoisMap (B := (scalarIdeal M).coinvariants) hB
  apply SpinMuTwoStrongGrading.one_mem_oddProductSpan
    (A := SpinCoord M) (B := (scalarIdeal M).coinvariants) β
  · intro a b
    exact ComoduleAlgebra.galoisMap_tmul hB a b
  · intro x y
    exact map_add β x y
  · exact SpinMuTwoStandardGaloisSurjective.standardScalar_galoisMap_surjective M

#print axioms CliffAuto.Representability.SpinMuTwoOddProductUnit.spin_one_mem_oddProductSpan

end CliffAuto.Representability.SpinMuTwoOddProductUnit
