import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantFppfCover
import Mathlib.RingTheory.FiniteStability

/-!
# Local lifting from the scalar coinvariant quotient candidate

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), every affine point of the candidate quotient
lifts to a Spin point after an fppf extension of its value algebra.
The extension is the base change of the checked fppf quotient
projection. This is a local-surjectivity ingredient, not an
identification of the fppf quotient sheaf.
-/

open CategoryTheory
open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantLocalLift

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants.toSubring

private noncomputable instance : Module ℤ (SpinCoord M) := Algebra.toModule

private noncomputable def coinvariantInclusion :
    Coinvariants M →ₐ[ℤ] SpinCoord M :=
  { toRingHom := algebraMap (Coinvariants M) (SpinCoord M)
    commutes' := by intro r; simp }

/-- A point of the coinvariant candidate lifts, after a faithfully flat
finitely presented algebra extension, to a point of matrix-form Spin.
The identity is the commutative square of the two point maps. -/
theorem exists_fppf_local_spin_lift
    {A : CommAlgCat ℤ} (y : Coinvariants M →ₐ[ℤ] A) :
    ∃ (B : CommAlgCat ℤ) (φ : A ⟶ B) (z : SpinCoord M →ₐ[ℤ] B),
      φ.hom.toRingHom.FaithfullyFlat ∧ φ.hom.toRingHom.FinitePresentation ∧
        z.comp (coinvariantInclusion M) = φ.hom.comp y := by
  let _ : Algebra (Coinvariants M) A := y.toRingHom.toAlgebra
  let _ : Algebra (Coinvariants M) (SpinCoord M) :=
    (algebraMap (Coinvariants M) (SpinCoord M)).toAlgebra
  have : Module.FaithfullyFlat (Coinvariants M) (SpinCoord M) :=
    (SpinMuTwoGeneralCoinvariantFppfCover.coinvariantMapQ_fppf M).1
  have : Algebra.FinitePresentation (Coinvariants M) (SpinCoord M) :=
    (SpinMuTwoGeneralCoinvariantFppfCover.coinvariantMapQ_fppf M).2
  let _ : Algebra ℤ (A ⊗[Coinvariants M] SpinCoord M) :=
    ((algebraMap A (A ⊗[Coinvariants M] SpinCoord M)).comp
      (algebraMap ℤ A)).toAlgebra
  have hsq (b : Coinvariants M) :
      (1 : A) ⊗ₜ[Coinvariants M] (b : SpinCoord M) =
        y b ⊗ₜ[Coinvariants M] (1 : SpinCoord M) :=
    (RingHom.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := Coinvariants M) (A := A) (B := SpinCoord M)) b).symm
  let φ : A →ₐ[ℤ] A ⊗[Coinvariants M] SpinCoord M :=
    { Algebra.TensorProduct.includeLeftRingHom with commutes' := fun _ ↦ rfl }
  let z : SpinCoord M →ₐ[ℤ] A ⊗[Coinvariants M] SpinCoord M :=
    { Algebra.TensorProduct.includeRight.toRingHom with
      commutes' := fun r ↦ by
        change (1 : A) ⊗ₜ[Coinvariants M] algebraMap ℤ (SpinCoord M) r =
          algebraMap ℤ A r ⊗ₜ[Coinvariants M] (1 : SpinCoord M)
        rw [← (coinvariantInclusion M).commutes r]
        change (1 : A) ⊗ₜ[Coinvariants M]
          ((algebraMap ℤ (Coinvariants M) r : Coinvariants M) : SpinCoord M) =
          algebraMap ℤ A r ⊗ₜ[Coinvariants M] (1 : SpinCoord M)
        rw [hsq, AlgHom.commutes] }
  refine ⟨CommAlgCat.of ℤ (A ⊗[Coinvariants M] SpinCoord M),
    CommAlgCat.ofHom φ, z, ?_, ?_, ?_⟩
  · exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  · exact RingHom.finitePresentation_algebraMap.2 inferInstance
  · apply AlgHom.ext
    intro b
    change (1 : A) ⊗ₜ[Coinvariants M] (b : SpinCoord M) =
      y b ⊗ₜ[Coinvariants M] (1 : SpinCoord M)
    exact hsq b

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantLocalLift.exists_fppf_local_spin_lift

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantLocalLift
