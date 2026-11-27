import CliffAuto.Representability.SpinMuTwoWeightTwo
import CliffAuto.Representability.SpinMuTwoStandardGaloisSurjective

/-!
# Odd products generate the unit for a surjective μ₂ Galois map

For the matrix-form route to `thm:short-exact-sequence` (auto-tex
L3594–L3614), the standard μ₂ Galois map is surjective. Taking the
nontrivial character coefficient of a preimage of `1 ⊗ σ` and then its
trivial-weight part shows that products of odd weights span the unit.
This is the generation half of strong grading, prior to the affine
quotient representability argument.
-/

open scoped TensorProduct

namespace CliffAuto.Representability.SpinMuTwoStrongGrading

open TauCeti SpinMuTwoWeightTwo

private abbrev G := Multiplicative (ZMod 2)
private abbrev C := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

variable (A : Type*) [CommRing A] [Algebra ℤ A] [ComoduleAlgebra ℤ C A]
variable {B : Type*} [CommRing B] [Algebra B A]

private noncomputable instance : Module ℤ A := Algebra.toModule
private noncomputable instance : Module ℤ C := Algebra.toModule

/-- The ℤ-submodule spanned by products of two odd-weight elements. -/
noncomputable def oddProductSpan : Submodule ℤ A :=
  Submodule.span ℤ {x : A | ∃ a b : A,
    a ∈ Comodule.weightSpace ℤ G A σ ∧
      b ∈ Comodule.weightSpace ℤ G A σ ∧ x = a * b}

private theorem oddProduct_mem (a b : A)
    (ha : a ∈ Comodule.weightSpace ℤ G A σ)
    (hb : b ∈ Comodule.weightSpace ℤ G A σ) :
    a * b ∈ oddProductSpan A :=
  Submodule.subset_span ⟨a, b, ha, hb, rfl⟩

private theorem coeff_one : Comodule.monoidCoeff ℤ G σ (1 : C) = 0 := by
  have hne : σ ≠ (1 : G) := Ne.symm TauCeti.one_ne_ofAdd_one
  simp [Comodule.monoidCoeff_apply, MonoidAlgebra.one_def, hne]

private theorem coeff_sigma :
    Comodule.monoidCoeff ℤ G σ (MonoidAlgebra.single σ 1 : C) = 1 := by
  simp [Comodule.monoidCoeff_apply]

private theorem even_mul_odd (a b : A) :
    Comodule.weightProj ℤ G A 1
      (a * Comodule.weightProj ℤ G A σ b) =
      Comodule.weightProj ℤ G A σ a *
        Comodule.weightProj ℤ G A σ b := by
  have hb : Comodule.weightProj ℤ G A σ b ∈
      Comodule.weightSpace ℤ G A σ :=
    Comodule.weightProj_mem_weightSpace σ b
  rw [SpinMuTwoWeightTwo.even_mul A,
    Comodule.weightProj_of_mem_of_ne TauCeti.one_ne_ofAdd_one hb,
    Comodule.weightProj_of_mem hb]
  simp

/-- Surjectivity of a μ₂ Galois-form map forces products of odd weights
to span the unit. The map is specified by its balanced-tensor formula. -/
theorem one_mem_oddProductSpan
    (β : A ⊗[B] A → A ⊗[ℤ] C)
    (hβ_tmul : ∀ a b : A, β (a ⊗ₜ[B] b) =
      (a ⊗ₜ[ℤ] (1 : C)) * Comodule.coact (R := ℤ) (C := C) b)
    (hβ_add : ∀ x y : A ⊗[B] A, β (x + y) = β x + β y)
    (hsurj : Function.Surjective β) :
    (1 : A) ∈ oddProductSpan A := by
  let coeff := LinearMap.tensorComponent (R := ℤ) (M := A)
    (Comodule.monoidCoeff ℤ G σ)
  let even := Comodule.weightProj ℤ G A 1
  let odd := Comodule.weightProj ℤ G A σ
  have hmem (t : A ⊗[B] A) : even (coeff (β t)) ∈ oddProductSpan A := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
        have hterm := SpinMuTwoWeightTwo.galoisTerm_two_weight A a b
        have hcoeff : coeff (β (a ⊗ₜ[B] b)) = a * odd b := by
          rw [hβ_tmul, hterm]
          have hz : (MonoidAlgebra.coeff (1 : C)) σ = 0 := by
            simpa only [Comodule.monoidCoeff_apply] using coeff_one
          have hs : (MonoidAlgebra.coeff
              (MonoidAlgebra.single σ 1 : C)) σ = 1 := by
            simpa only [Comodule.monoidCoeff_apply] using coeff_sigma
          simp [coeff, odd, hz, hs]
          letI : MulAction ℤ A :=
            (inferInstance : Module ℤ A).toDistribMulAction.toMulAction
          simpa only [Module.zero_smul, one_smul, zero_add]
        rw [hcoeff]
        change Comodule.weightProj ℤ G A 1
          (a * Comodule.weightProj ℤ G A σ b) ∈ oddProductSpan A
        rw [even_mul_odd A a b]
        exact oddProduct_mem A _ _
          (Comodule.weightProj_mem_weightSpace σ a)
          (Comodule.weightProj_mem_weightSpace σ b)
    | add x y hx hy =>
        simpa [hβ_add, coeff, even, map_add] using (oddProductSpan A).add_mem hx hy
  obtain ⟨t, ht⟩ := hsurj ((1 : A) ⊗ₜ[ℤ] (MonoidAlgebra.single σ 1 : C))
  have hunit : (1 : A) ∈ Comodule.weightSpace ℤ G A 1 := by
    rw [Comodule.mem_weightSpace, ComoduleAlgebra.coact_one]
    rfl
  have hone : even (coeff (β t)) = (1 : A) := by
    rw [ht]
    change Comodule.weightProj ℤ G A 1
      (LinearMap.tensorComponent (R := ℤ) (M := A)
        (Comodule.monoidCoeff ℤ G σ)
        ((1 : A) ⊗ₜ[ℤ] (MonoidAlgebra.single σ 1 : C))) = 1
    simp [coeff_sigma, Comodule.weightProj_of_mem hunit]
    letI : MulAction ℤ A :=
      (inferInstance : Module ℤ A).toDistribMulAction.toMulAction
    exact one_smul ℤ (1 : A)
  rw [← hone]
  exact hmem t

#print axioms CliffAuto.Representability.SpinMuTwoStrongGrading.one_mem_oddProductSpan

end CliffAuto.Representability.SpinMuTwoStrongGrading
