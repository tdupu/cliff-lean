import CliffAuto.Representability.SpinMuTwoCanonicalMap
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Fixed

/-!
# The scalar quotient coaction on Spin coordinates

For the matrix-form part of `thm:short-exact-sequence` (auto-tex
L3594–L3614), the classified scalar Hopf quotient acts on the chosen
Spin coordinate algebra by the coproduct followed by its quotient map.
Its fixed vectors are exactly the Hopf coinvariants. This makes the
weight-decomposition route to the missing faithful-flatness and
canonical-map injectivity statements available once the chosen scalar
Hopf algebra is identified with the displayed group algebra as a Hopf
algebra, rather than only as an algebra.
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoQuotientComodule

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObj M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdeal M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The right coaction of the classified scalar subgroup on Spin
coordinates, obtained by corestricting the regular Hopf comodule. -/
noncomputable def scalarComodule : Comodule ℤ (ScalarCoord M) (SpinCoord M) :=
  Comodule.Corestrict
    ((TauCeti.CommHopfAlgCat.mkQuotient (SpinCoord M) (scalarIdeal M)).hom.toCoalgHom)

/-- Its coaction is the quotient of the coproduct in the second factor. -/
theorem scalar_coact (h : SpinCoord M) :
    letI : Comodule ℤ (ScalarCoord M) (SpinCoord M) := scalarComodule M
    Comodule.coact (R := ℤ) (C := ScalarCoord M) h =
      TensorProduct.map LinearMap.id
        (TauCeti.CommHopfAlgCat.mkQuotient (SpinCoord M) (scalarIdeal M)).hom.toLinearMap
        (Coalgebra.comul (R := ℤ) h) := by
  rfl

/-- Fixed vectors of the scalar coaction are exactly scalar Hopf
coinvariants. -/
theorem fixed_iff_coinvariant (h : SpinCoord M) :
    letI : Comodule ℤ (ScalarCoord M) (SpinCoord M) := scalarComodule M
    h ∈ Comodule.fixedSubcomodule ℤ (ScalarCoord M) (SpinCoord M) ↔
      h ∈ (scalarIdeal M).coinvariants := by
  letI : Comodule ℤ (ScalarCoord M) (SpinCoord M) := scalarComodule M
  rw [Comodule.mem_fixedSubcomodule, TauCeti.HopfIdeal.mem_coinvariants_iff,
    scalar_coact]
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoQuotientComodule.scalarComodule
#print axioms CliffAuto.Representability.SpinMuTwoQuotientComodule.scalar_coact
#print axioms CliffAuto.Representability.SpinMuTwoQuotientComodule.fixed_iff_coinvariant

end CliffAuto.Representability.SpinMuTwoQuotientComodule
