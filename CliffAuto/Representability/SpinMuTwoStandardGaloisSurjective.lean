import CliffAuto.Representability.SpinMuTwoGaloisTransport
import CliffAuto.Representability.SpinMuTwoScalarWeightTwo
import CliffAuto.Representability.SpinMuTwoGaloisMap

/-!
# Surjectivity of the standard μ₂ Galois map on Spin coordinates

For matrix-form `Q` in `thm:short-exact-sequence` (auto-tex
L3594–L3614), the classified scalar Hopf coaction has a surjective
Galois map. Its Hopf-coordinate equivalence with the displayed integral
μ₂ group algebra transports that surjectivity to the two-weight model.
Injectivity and faithful flatness over coinvariants remain separate.
-/

namespace CliffAuto.Representability.SpinMuTwoStandardGaloisSurjective

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoRoot
open SpinMuTwoScalarQuotientHopfIso SpinMuTwoScalarWeightTwo
open SpinMuTwoQuotientComoduleAlgebra SpinMuTwoGaloisMap
open SpinMuTwoGaloisTransport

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
/-- The Galois map of the classified scalar action remains surjective
when the coefficient Hopf algebra is written as the standard group
algebra of `C₂`. -/
theorem standardScalar_galoisMap_surjective :
    letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
      scalarComoduleAlgebra M
    letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
      SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
        (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)).toBialgHom
    Function.Surjective
      (ComoduleAlgebra.galoisMap (B := (scalarIdeal M).coinvariants)
        (coinvariant_after_corestrict
          (CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M))
          (old_coinvariant_mem M))) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebra M
  let e : ScalarCoord M ≃ₐc[ℤ] MuTwoCoord :=
    CommHopfAlgCat.ofIso (scalarQuotientDisplayedHopfIso M)
  have hs : Function.Surjective
      (ComoduleAlgebra.galoisMap (B := (scalarIdeal M).coinvariants)
        (old_coinvariant_mem M)) := scalar_galoisMap_surjective M
  exact galoisMap_corestrict_surjective
    (R := ℤ) (C := ScalarCoord M) (D := MuTwoCoord)
    (A := SpinCoord M) (B := (scalarIdeal M).coinvariants)
    e (old_coinvariant_mem M) hs

#print axioms CliffAuto.Representability.SpinMuTwoStandardGaloisSurjective.standardScalar_galoisMap_surjective

end CliffAuto.Representability.SpinMuTwoStandardGaloisSurjective
