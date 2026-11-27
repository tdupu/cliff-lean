import CliffAuto.CasesLarge.C1111O5bLinearAction

/-!
# Exclusion of an unsigned transposition code

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–L7438), this module excludes the signed action that swaps the
scalar basis vector with the first imaginary vector and leaves all
five signs positive. It is one of three representatives outside the
960 explicit codes; no exact count is asserted here.
-/

namespace CliffAuto.CasesLarge.C1111O5bTransposition

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bLinearAction (linear_action)

private abbrev U := CU O5b orders.2

private def swap01 : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]

private def diagWitness : Fin 16 → Fin 5 :=
  ![2, 2, 2, 2, 3, 3, 2, 2, 4, 4, 2, 2, 3, 3, 2, 2]

private theorem swap_diag (a : Fin 16) :
    swap01 (diagWitness a) = diagWitness a := by
  revert a; decide +kernel

private theorem diag_coefficients : ∀ a : Fin 16, 2 ≤ a.val →
    let k := diagWitness a
    let c := bladeCoef 4 G a.val (vi k).val
    let d := bladeCoef 4 G (vi k).val a.val
    let eps : ℚ := if CliffCases.grade 4 a.val % 2 = 0 then 1 else -1
    c = -(eps * d) ∧ c ≠ 0 := by
  decide +kernel

private theorem diagonal_zero (x : A)
    (h : ∀ k : Fin 5, x * E k = E (swap01 k) * Cl.par x)
    (a : Fin 16) (ha : 2 ≤ a.val) : x a = 0 := by
  obtain ⟨hcoeff, hcne⟩ := diag_coefficients a ha
  have hpar : (Cl.par x) a =
      (if CliffCases.grade 4 a.val % 2 = 0 then (1 : ℚ) else -1) * x a := by
    by_cases he : CliffCases.grade 4 a.val % 2 = 0 <;> simp [Cl.par, he]
  have hh := congrFun (h (diagWitness a)) (a ^^^ vi (diagWitness a))
  rw [swap_diag] at hh
  simp only [E] at hh
  rw [mul_blade_apply, blade_mul_apply, xor_cancel_r, xor_cancel_l] at hh
  rw [hpar] at hh
  have heq : x a * bladeCoef 4 G a.val (vi (diagWitness a)).val =
      -(x a * bladeCoef 4 G a.val (vi (diagWitness a)).val) := by
    calc
      x a * bladeCoef 4 G a.val (vi (diagWitness a)).val =
          bladeCoef 4 G (vi (diagWitness a)).val a.val *
            ((if CliffCases.grade 4 a.val % 2 = 0 then (1 : ℚ) else -1) * x a) := hh
      _ = ((if CliffCases.grade 4 a.val % 2 = 0 then (1 : ℚ) else -1) *
          bladeCoef 4 G (vi (diagWitness a)).val a.val) * x a := by ring
      _ = -(bladeCoef 4 G a.val (vi (diagWitness a)).val) * x a := by
            rw [hcoeff]; ring
      _ = -(x a * bladeCoef 4 G a.val (vi (diagWitness a)).val) := by ring
  have hz : x a * bladeCoef 4 G a.val (vi (diagWitness a)).val = 0 := by
    linarith
  exact (mul_eq_zero.mp hz).resolve_right hcne

/-- The unsigned swap of basis indices zero and one has no nonzero lift. -/
theorem unsigned_swap_zero (x : A)
    (h : ∀ k : Fin 5, x * E k = E (swap01 k) * Cl.par x) : x = 0 := by
  have hE0 : E 0 = (1 : A) := by decide +kernel
  have h0 := congrFun (h 0) (0 : Fin 16)
  have h1 := congrFun (h 1) (0 : Fin 16)
  have hc11 : bladeCoef 4 G 1 1 = (-1 : ℚ) := by decide +kernel
  have hpar0 : (Cl.par x) 0 = x 0 := by
    have hg : CliffCases.grade 4 0 % 2 = 0 := by decide +kernel
    simp [Cl.par, hg]
  have hpar1 : (Cl.par x) 1 = -x 1 := by
    have hg : CliffCases.grade 4 1 % 2 ≠ 0 := by decide +kernel
    simp [Cl.par, hg]
  have h01 : x 0 = x 1 := by
    have hs : swap01 0 = 1 := by decide +kernel
    rw [hs, hE0, mul_one, E, blade_mul_apply] at h0
    simpa [vi, hc11, hpar1] using h0
  have h10 : -x 1 = x 0 := by
    have hs : swap01 1 = 0 := by decide +kernel
    rw [hs, hE0, one_mul, E, mul_blade_apply] at h1
    simpa [vi, hc11, hpar0] using h1
  have hz0 : x 0 = 0 := by linarith
  have hz1 : x 1 = 0 := by linarith
  funext a
  change x a = 0
  by_cases ha0 : a.val = 0
  · have : a = 0 := Fin.ext ha0
    simpa [this] using hz0
  by_cases ha1 : a.val = 1
  · have : a = 1 := Fin.ext ha1
    simpa [this] using hz1
  exact diagonal_zero x h a (by omega)

/-- No concrete oddball Clifford unit realizes the unsigned swap code. -/
theorem no_unsigned_swap (u : U)
    (hperm : ∀ k : Fin 5, sig u k = swap01 k)
    (hsign : ∀ k : Fin 5, sgn u k = 1) : False := by
  have h : ∀ k : Fin 5,
      (((u : Aˣ) : A)) * E k = E (swap01 k) * Cl.par (((u : Aˣ) : A)) := by
    intro k
    simpa [hperm k, hsign k] using linear_action u k
  have hz := unsigned_swap_zero (((u : Aˣ) : A)) h
  exact (Units.ne_zero (u : Aˣ)) hz

#print axioms CliffAuto.CasesLarge.C1111O5bTransposition.unsigned_swap_zero
#print axioms CliffAuto.CasesLarge.C1111O5bTransposition.no_unsigned_swap

end CliffAuto.CasesLarge.C1111O5bTransposition
