import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra
import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Two weights of a μ₂-comodule algebra

For the matrix-form route to `thm:short-exact-sequence` (auto-tex
L3594–L3614), the scalar action should become a coaction of the group
algebra `ℤ[Multiplicative (ZMod 2)]`. This module records the resulting
two-weight decomposition for any such comodule algebra. Applying it to
the chosen scalar Hopf quotient still requires a Hopf-algebra comparison.
-/

namespace CliffAuto.Representability.SpinMuTwoWeightTwo

open TauCeti

private abbrev G := Multiplicative (ZMod 2)
private abbrev MuTwoCoord := MonoidAlgebra ℤ G
private abbrev σ : G := Multiplicative.ofAdd 1

private noncomputable instance : Module ℤ MuTwoCoord := Algebra.toModule

variable (A : Type*) [CommRing A] [Algebra ℤ A]
  [ComoduleAlgebra ℤ MuTwoCoord A]

private noncomputable instance : Module ℤ A := Algebra.toModule
private noncomputable instance : Comodule ℤ MuTwoCoord A :=
  ComoduleAlgebra.toComodule

/-- The two character-weight projections sum to the original element.
This is the explicit `C₂` form of the generic comodule decomposition. -/
theorem even_add_odd (a : A) :
    Comodule.weightProj ℤ G A 1 a +
      Comodule.weightProj ℤ G A σ a = a := by
  classical
  have hsum := Comodule.weightDecomposition_sum (R := ℤ) (G := G) (V := A) a
  rw [Finsupp.sum_fintype _ _ (by simp)] at hsum
  have htwo : (Finset.univ : Finset G) = {1, σ} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (show g = 1 ∨ g = σ by revert g; decide)
  rw [htwo, Finset.sum_insert (by simp [σ, TauCeti.one_ne_ofAdd_one]),
    Finset.sum_singleton] at hsum
  simpa only [Comodule.weightDecomposition_apply] using hsum

/-- The scalar coaction has exactly the two displayed character terms. -/
theorem coact_even_odd (a : A) :
    Comodule.coact (R := ℤ) (C := MuTwoCoord) a =
      (Comodule.weightProj ℤ G A 1 a) ⊗ₜ[ℤ] 1 +
        (Comodule.weightProj ℤ G A σ a) ⊗ₜ[ℤ]
          MonoidAlgebra.single σ 1 := by
  calc
    Comodule.coact (R := ℤ) (C := MuTwoCoord) a =
        Comodule.coact (R := ℤ) (C := MuTwoCoord)
          (Comodule.weightProj ℤ G A 1 a +
            Comodule.weightProj ℤ G A σ a) := by
              rw [even_add_odd A a]
    _ = _ := by
      rw [map_add,
        Comodule.mem_weightSpace.mp (Comodule.weightProj_mem_weightSpace 1 a),
        Comodule.mem_weightSpace.mp (Comodule.weightProj_mem_weightSpace σ a)]
      rfl

/-- In the standard group-algebra coaction, the coinvariants are
exactly the trivial-weight elements. -/
theorem mem_coinvariants_iff_even (a : A) :
    a ∈ ComoduleAlgebra.coinvariants ℤ MuTwoCoord A ↔
      a ∈ Comodule.weightSpace ℤ G A 1 := by
  rw [ComoduleAlgebra.mem_coinvariants, Comodule.mem_weightSpace]
  rfl

/-- Products of homogeneous elements have the product character. -/
theorem weight_mul {g h : G} (a b : A)
    (ha : a ∈ Comodule.weightSpace ℤ G A g)
    (hb : b ∈ Comodule.weightSpace ℤ G A h) :
    a * b ∈ Comodule.weightSpace ℤ G A (g * h) := by
  rw [Comodule.mem_weightSpace]
  rw [ComoduleAlgebra.coact_mul,
    Comodule.mem_weightSpace.mp ha, Comodule.mem_weightSpace.mp hb]
  simp [MonoidAlgebra.single_mul_single]

/-- The product of two nontrivial-weight elements is invariant. -/
theorem odd_mul_odd_even (a b : A)
    (ha : a ∈ Comodule.weightSpace ℤ G A σ)
    (hb : b ∈ Comodule.weightSpace ℤ G A σ) :
    a * b ∈ ComoduleAlgebra.coinvariants ℤ MuTwoCoord A := by
  rw [ComoduleAlgebra.mem_coinvariants]
  rw [ComoduleAlgebra.coact_mul,
    Comodule.mem_weightSpace.mp ha, Comodule.mem_weightSpace.mp hb]
  simp [MonoidAlgebra.single_mul_single,
    σ, TauCeti.ofAdd_one_mul_ofAdd_one]
  rfl

/-- The even part of a product is the sum of the even-even and odd-odd
products. This is the multiplication rule for the trivial character of
the two-element character group. -/
theorem even_mul (a b : A) :
    Comodule.weightProj ℤ G A 1 (a * b) =
      Comodule.weightProj ℤ G A 1 a * Comodule.weightProj ℤ G A 1 b +
        Comodule.weightProj ℤ G A σ a * Comodule.weightProj ℤ G A σ b := by
  let e := Comodule.weightProj ℤ G A 1
  let o := Comodule.weightProj ℤ G A σ
  have hee : e a * e b ∈ Comodule.weightSpace ℤ G A 1 := by
    simpa [e] using weight_mul A (e a) (e b)
      (Comodule.weightProj_mem_weightSpace 1 a)
      (Comodule.weightProj_mem_weightSpace 1 b)
  have hoo : o a * o b ∈ Comodule.weightSpace ℤ G A 1 := by
    simpa [o, σ, TauCeti.ofAdd_one_mul_ofAdd_one] using
      weight_mul A (o a) (o b)
        (Comodule.weightProj_mem_weightSpace σ a)
        (Comodule.weightProj_mem_weightSpace σ b)
  have heo : e a * o b ∈ Comodule.weightSpace ℤ G A σ := by
    simpa [e, o] using weight_mul A (e a) (o b)
      (Comodule.weightProj_mem_weightSpace 1 a)
      (Comodule.weightProj_mem_weightSpace σ b)
  have hoe : o a * e b ∈ Comodule.weightSpace ℤ G A σ := by
    simpa [e, o] using weight_mul A (o a) (e b)
      (Comodule.weightProj_mem_weightSpace σ a)
      (Comodule.weightProj_mem_weightSpace 1 b)
  have hne : (1 : G) ≠ σ := by
    exact TauCeti.one_ne_ofAdd_one
  calc
    e (a * b) = e ((e a + o a) * (e b + o b)) := by
      rw [even_add_odd A a, even_add_odd A b]
    _ = e (e a * e b) + e (e a * o b) +
          e (o a * e b) + e (o a * o b) := by
      simp only [mul_add, add_mul, map_add]
      abel
    _ = e a * e b + o a * o b := by
      rw [Comodule.weightProj_of_mem hee,
        Comodule.weightProj_of_mem_of_ne hne heo,
        Comodule.weightProj_of_mem_of_ne hne hoe,
        Comodule.weightProj_of_mem hoo]
      simp

/-- The odd part of a product is the sum of the two mixed-weight
products. -/
theorem odd_mul (a b : A) :
    Comodule.weightProj ℤ G A σ (a * b) =
      Comodule.weightProj ℤ G A 1 a * Comodule.weightProj ℤ G A σ b +
        Comodule.weightProj ℤ G A σ a * Comodule.weightProj ℤ G A 1 b := by
  let e := Comodule.weightProj ℤ G A 1
  let o := Comodule.weightProj ℤ G A σ
  have hpart := even_add_odd A (a * b)
  change e (a * b) + o (a * b) = a * b at hpart
  have hodd : o (a * b) = a * b - e (a * b) := by
    linear_combination hpart
  rw [hodd, even_mul]
  calc
    a * b - (e a * e b + o a * o b) =
        (e a + o a) * (e b + o b) - (e a * e b + o a * o b) := by
          rw [even_add_odd A a, even_add_odd A b]
    _ = e a * o b + o a * e b := by ring

/-- The pure-tensor term in the Galois map has an even coefficient and
an odd coefficient. Balancing over a chosen base algebra is separate. -/
theorem galoisTerm_two_weight (a b : A) :
    ((a ⊗ₜ[ℤ] (1 : MuTwoCoord)) *
      Comodule.coact (R := ℤ) (C := MuTwoCoord) b) =
      (a * Comodule.weightProj ℤ G A 1 b) ⊗ₜ[ℤ] (1 : MuTwoCoord) +
        (a * Comodule.weightProj ℤ G A σ b) ⊗ₜ[ℤ]
          MonoidAlgebra.single σ (1 : ℤ) := by
  rw [coact_even_odd A b]
  simp [mul_add]

#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.even_add_odd
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.coact_even_odd
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.mem_coinvariants_iff_even
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.weight_mul
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.odd_mul_odd_even
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.even_mul
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.odd_mul
#print axioms CliffAuto.Representability.SpinMuTwoWeightTwo.galoisTerm_two_weight

end CliffAuto.Representability.SpinMuTwoWeightTwo
