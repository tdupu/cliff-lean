import CliffAuto.Representability.SpinMuTwoOddCoordinateDecomposition
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite projectivity from odd coordinate decompositions

The dual-basis decomposition proved for the matrix-form scalar action in
`SpinMuTwoOddCoordinateDecomposition` has a general module-theoretic
consequence: an odd submodule whose coefficients are products with fixed
odd elements is a direct summand of a finite free module. This is an
intermediate step toward faithful flatness in `thm:short-exact-sequence`
(auto-tex L3594–L3614); it does not assert the quotient theorem.
-/

namespace CliffAuto.Representability.SpinMuTwoOddDualBasisProjective

variable {A : Type*} [CommRing A] (B : Subring A)
  (P : Submodule B A) {n : ℕ} (u : Fin n → A) (v : Fin n → P)

/-- A finite coefficient formula over a subring makes the corresponding
submodule finite projective. The `uᵢ` give coefficient maps and the `vᵢ`
give generators. -/
theorem finite_projective_of_odd_decomposition
    (hcoeff : ∀ (x : P) (i : Fin n), (x : A) * u i ∈ B)
    (hdecomp : ∀ x : P,
      (x : A) = ∑ i, ((x : A) * u i) * (v i : A)) :
    Module.Finite B P ∧ Module.Projective B P := by
  classical
  let coeff (i : Fin n) : P →ₗ[B] B :=
    { toFun := fun x => ⟨(x : A) * u i, hcoeff x i⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp [add_mul]
      map_smul' := by
        intro r x
        apply Subtype.ext
        change ((r : A) * (x : A)) * u i = (r : A) * ((x : A) * u i)
        ring }
  let f : P →ₗ[B] (Fin n → B) := LinearMap.pi coeff
  let g : (Fin n → B) →ₗ[B] P := Fintype.linearCombination B v
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simpa [g, f, coeff, Fintype.linearCombination_apply,
      Subring.smul_def, smul_eq_mul] using (hdecomp x).symm
  have hsurj : Function.Surjective g := by
    intro x
    exact ⟨f x, LinearMap.congr_fun hgf x⟩
  have hfinite : Module.Finite B P :=
    Module.Finite.of_surjective g hsurj
  exact ⟨hfinite, Module.Projective.of_split f g hgf⟩

#print axioms CliffAuto.Representability.SpinMuTwoOddDualBasisProjective.finite_projective_of_odd_decomposition

end CliffAuto.Representability.SpinMuTwoOddDualBasisProjective
