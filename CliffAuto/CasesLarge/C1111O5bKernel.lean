import CliffAuto.CasesLarge.C1111UnitNorm
import CliffAuto.CasesO5.NotInvariant

/-!
# Kernel of the Clifford-unit action for `𝒪_{5,!}`

The proof of `rem:not-invariant` (auto tex L7437–7438) counts 1920 Clifford
units of `𝒪_{5,!}`. The following action on the five-dimensional Clifford
vector space is already known to be by signed permutations
(`CasesO5/NotInvariant.pi_signed`). This module proves that a unit acting
trivially on every Clifford-vector basis element is `±1`. The cardinality
of the action image remains to be established.
-/

namespace CliffAuto.CasesLarge.C1111O5bKernel

open CliffCases CliffAuto.CasesO5.NotInvariant

/-- The action on Clifford vectors has kernel `±1`. -/
theorem action_kernel (u : CU O5b orders.2)
    (hfix : ∀ k : Fin 5,
      ((u : Aˣ) : A) * E k * Cl.rev ((u : Aˣ) : A) = E k) :
    ((u : Aˣ) : A) = 1 ∨ ((u : Aˣ) : A) = -1 := by
  set U : A := ((u : Aˣ) : A) with hU
  have hE0 : E 0 = 1 := by decide +kernel
  have hrev : U * Cl.rev U = 1 := by simpa [hE0] using hfix 0
  have hrev' : Cl.rev U * U = 1 := by
    have hinv : Cl.rev U = ((u : Aˣ)⁻¹ : Aˣ) := by
      calc Cl.rev U = ((u : Aˣ)⁻¹ : Aˣ) * (U * Cl.rev U) := by
              rw [← mul_assoc, hU, Units.inv_mul, one_mul]
        _ = _ := by rw [hrev, mul_one]
    rw [hinv, hU, Units.inv_mul]
  have hcomm : ∀ k : Fin 4, U * E k.succ = E k.succ * U := by
    intro k
    calc U * E k.succ = U * E k.succ * Cl.rev U * U := by
          rw [mul_assoc _ (Cl.rev U), hrev', mul_one]
      _ = E k.succ * U := by rw [hfix]
  have hc := central U hcomm
  have hmem : U ∈ cliffordUnits O5b :=
    (coe_CU_iff O5b orders.2 U).2 ⟨u, u.2, rfl⟩
  have hnorm : U * Cl.conj U = 1 :=
    CliffAuto.CasesLarge.C1111UnitNorm.unit_norm5b hmem
  have hs2 : U 0 * U 0 = 1 := by
    have h := congrFun hnorm (0 : Fin 16)
    rw [hc, conj_smul, conj_one, smul_mul_smul_comm, one_mul] at h
    change U 0 * U 0 * 1 = 1 at h
    nlinarith
  rcases (mul_self_eq_one_iff.mp hs2) with hs | hs
  · left; rw [hc, hs, one_smul]
  · right; rw [hc, hs, neg_one_smul]

#print axioms CliffAuto.CasesLarge.C1111O5bKernel.action_kernel

end CliffAuto.CasesLarge.C1111O5bKernel
