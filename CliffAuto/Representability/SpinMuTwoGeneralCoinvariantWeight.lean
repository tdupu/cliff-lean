import CliffAuto.Representability.SpinMuTwoGeneralScalarWeightTwo

/-!
# Scalar coinvariants are the even weight

For every integral matrix form, the Hopf-coordinate isomorphism preserves which Spin coordinates
are fixed by scalar μ₂. In the standard two-character presentation,
fixed coordinates are precisely the trivial-weight coordinates. This is a prerequisite for `thm:short-exact-sequence` (auto-tex L3594–L3614).
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantWeight

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoRoot
open SpinMuTwoGeneralScalarQuotientHopfIso SpinMuTwoGeneralScalarWeightTwo
open SpinMuTwoGeneralQuotientComoduleAlgebra SpinMuTwoWeightTwo

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev ScalarCoord :=
  TauCeti.CommHopfAlgCat.quotient (SpinCoord M) (scalarIdealQ M)

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule
private noncomputable instance : Module ℤ (ScalarCoord M) := Algebra.toModule

private noncomputable def coeffEquiv :
    ScalarCoord M ≃ₐc[ℤ] MuTwoCoord :=
  CommHopfAlgCat.ofIso (scalarQuotientQDisplayedHopfIso M)

private theorem tensorMap_injective :
    Function.Injective
      (TensorProduct.map (LinearMap.id : SpinCoord M →ₗ[ℤ] SpinCoord M)
        (coeffEquiv M).toCoalgEquiv.toLinearEquiv.toLinearMap) := by
  let e := coeffEquiv M
  let f := TensorProduct.map (LinearMap.id : SpinCoord M →ₗ[ℤ] SpinCoord M)
    e.toCoalgEquiv.toLinearEquiv.toLinearMap
  let g := TensorProduct.map (LinearMap.id : SpinCoord M →ₗ[ℤ] SpinCoord M)
    e.symm.toCoalgEquiv.toLinearEquiv.toLinearMap
  have hgf (t : SpinCoord M ⊗[ℤ] ScalarCoord M) : g (f t) = t := by
    induction t using TensorProduct.inductionOn with
    | tmul a c => simp [f, g]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  exact Function.LeftInverse.injective hgf

/-- The classified scalar Hopf coinvariants coincide with the even
weight of the transported, standard μ₂ coaction. -/
theorem mem_coinvariants_iff_even (h : SpinCoord M) :
    h ∈ (scalarIdealQ M).coinvariants ↔
      (letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
        standardScalarComoduleAlgebraQ M
      h ∈ Comodule.weightSpace ℤ (Multiplicative (ZMod 2))
        (SpinCoord M) 1) := by
  letI : ComoduleAlgebra ℤ (ScalarCoord M) (SpinCoord M) :=
    scalarComoduleAlgebraQ M
  letI : ComoduleAlgebra ℤ MuTwoCoord (SpinCoord M) :=
    standardScalarComoduleAlgebraQ M
  rw [← scalar_coinvariantsQ_eq M]
  rw [← SpinMuTwoWeightTwo.mem_coinvariants_iff_even (SpinCoord M) h]
  rw [ComoduleAlgebra.mem_coinvariants, ComoduleAlgebra.mem_coinvariants]
  let F := TensorProduct.map (LinearMap.id : SpinCoord M →ₗ[ℤ] SpinCoord M)
    (coeffEquiv M).toCoalgEquiv.toLinearEquiv.toLinearMap
  have hcoact : Comodule.coact (R := ℤ) (C := MuTwoCoord) h =
      F (Comodule.coact (R := ℤ) (C := ScalarCoord M) h) := by
    rfl
  have hone : F (h ⊗ₜ[ℤ] (1 : ScalarCoord M)) = h ⊗ₜ[ℤ] (1 : MuTwoCoord) := by
    change h ⊗ₜ[ℤ] (coeffEquiv M) (1 : ScalarCoord M) = _
    rw [map_one]
  rw [hcoact, ← hone]
  exact (tensorMap_injective M).eq_iff.symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantWeight.mem_coinvariants_iff_even

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantWeight
