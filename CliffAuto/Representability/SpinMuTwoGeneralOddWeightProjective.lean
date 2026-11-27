import CliffAuto.Representability.SpinMuTwoOddDualBasisProjective
import CliffAuto.Representability.SpinMuTwoGeneralOddProductWitness
import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantWeight

/-!
# The odd Spin weight is finite projective over scalar coinvariants

For every integral matrix-form Spin coordinate algebra in `thm:short-exact-sequence`
(auto-tex L3594–L3614), the nontrivial scalar μ₂ weight is a finite
projective module over the classified coinvariant subring. The proof
uses the checked finite odd-product witness and the odd-coordinate
dual-basis decomposition. This is a component of the flatness route,
not the full affine quotient or the manuscript theorem.
-/

namespace CliffAuto.Representability.SpinMuTwoGeneralOddWeightProjective

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoRoot
open SpinMuTwoGeneralScalarQuotientHopfIso SpinMuTwoGeneralScalarWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdealQ M)
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants.toSubring

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

/-- The nontrivial weight, viewed as a module over the classified
scalar coinvariants. -/
noncomputable def oddSubmodule : Submodule (Coinvariants M) (SpinCoord M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  let odd := Comodule.weightSpace ℤ G (SpinCoord M) σ
  refine {
    carrier := {x | x ∈ odd}
    zero_mem' := odd.zero_mem
    add_mem' := fun hx hy => odd.add_mem hx hy
    smul_mem' := ?_ }
  intro r x hx
  have hr : (r : SpinCoord M) ∈ Comodule.weightSpace ℤ G (SpinCoord M) 1 :=
    (SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even M (r : SpinCoord M)).1
      r.property
  have hmul := SpinMuTwoWeightTwo.weight_mul (SpinCoord M)
    (r : SpinCoord M) x hr hx
  change (r : SpinCoord M) • x ∈
    Comodule.weightSpace ℤ G (SpinCoord M) σ
  simpa only [Subring.smul_def, smul_eq_mul, one_mul] using hmul

set_option maxRecDepth 2048 in
/-- The odd scalar weight in every chosen integral matrix-form Spin coordinate
ring is finite projective over the classified coinvariant ring. -/
theorem spin_odd_finite_projective :
    Module.Finite (Coinvariants M) (oddSubmodule M) ∧
      Module.Projective (Coinvariants M) (oddSubmodule M) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    SpinMuTwoGeneralQuotientComoduleAlgebra.scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ C (SpinCoord M) :=
    SpinMuTwoComoduleTransport.corestrictComoduleAlgebra
      (CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)).toBialgHom
  obtain ⟨n, u, v, hu, hv, hunit⟩ :=
    SpinMuTwoGeneralOddProductWitness.spin_exists_odd_product_sumQ M
  let v' : Fin n → oddSubmodule M := fun i => ⟨v i, by
    change v i ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ
    exact hv i⟩
  have hcoeff (x : oddSubmodule M) (i : Fin n) :
      (x : SpinCoord M) * u i ∈ Coinvariants M := by
    have hx : (x : SpinCoord M) ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ :=
      (show (x : SpinCoord M) ∈ oddSubmodule M from x.property)
    have heven :=
      (SpinMuTwoOddCoordinateDecomposition.odd_coordinate_decomposition
        (SpinCoord M) u v hu hv hunit (x : SpinCoord M) hx).1 i
    exact (SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even M
      ((x : SpinCoord M) * u i)).2 heven
  have hdecomp (x : oddSubmodule M) :
      (x : SpinCoord M) = ∑ i, ((x : SpinCoord M) * u i) * (v' i : SpinCoord M) := by
    have hx : (x : SpinCoord M) ∈ Comodule.weightSpace ℤ G (SpinCoord M) σ :=
      (show (x : SpinCoord M) ∈ oddSubmodule M from x.property)
    exact (SpinMuTwoOddCoordinateDecomposition.odd_coordinate_decomposition
      (SpinCoord M) u v hu hv hunit (x : SpinCoord M) hx).2
  exact SpinMuTwoOddDualBasisProjective.finite_projective_of_odd_decomposition
    (Coinvariants M) (oddSubmodule M) u v' hcoeff hdecomp

#print axioms CliffAuto.Representability.SpinMuTwoGeneralOddWeightProjective.spin_odd_finite_projective

end CliffAuto.Representability.SpinMuTwoGeneralOddWeightProjective
