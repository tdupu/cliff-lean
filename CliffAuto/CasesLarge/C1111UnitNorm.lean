import CliffAuto.CasesLarge.C1111NormCount
import CliffAuto.CasesO5.NotInvariant

/-!
# Norm one for Clifford units of the oddball order

The claimed order 1920 for the Clifford-unit group of `𝒪_{5,!}` occurs in the
proof of `rem:not-invariant` (auto tex L7437–7438) and at the start of
`sec:c5-oddball` (L7460). This supplies a necessary finite-count reduction,
using the checked `NotInvariant.norm_sq_one` (`q² = 1`) and positivity of
`C1111NormCount.scalar_coord` to eliminate `q = -1`. No cardinality is claimed.
-/

namespace CliffAuto.CasesLarge.C1111UnitNorm

open CliffCases CliffCases.C1111

/-- The scalar Clifford norm of an `𝒪_{5,!}` Clifford unit is one. -/
theorem unit_norm5b {u : A} (hu : u ∈ cliffordUnits O5b) :
    u * Cl.conj u = 1 := by
  have hu' : u ∈ cliffordUnits CliffAuto.CasesO5.NotInvariant.O5b := hu
  obtain ⟨v, hv, rfl⟩ :=
    (CliffAuto.CasesO5.NotInvariant.coe_CU_iff
      CliffAuto.CasesO5.NotInvariant.O5b CliffAuto.CasesO5.NotInvariant.orders.2 u).1 hu'
  obtain ⟨q, hq, hq2⟩ :=
    CliffAuto.CasesO5.NotInvariant.norm_sq_one ⟨v, hv⟩
  have hq_scalar : (((v : CliffAuto.CasesO5.NotInvariant.Aˣ) : A) *
      Cl.conj ((v : CliffAuto.CasesO5.NotInvariant.Aˣ) : A)) 0 = q := by
    have h := congrFun hq (0 : Fin 16)
    simpa [Cl.smul_apply, show (1 : A) 0 = 1 from rfl] using h
  have hsum : (∑ a : Fin 16, ((v : CliffAuto.CasesO5.NotInvariant.Aˣ) : A) a *
      ((v : CliffAuto.CasesO5.NotInvariant.Aˣ) : A) a) = q := by
    rw [← C1111NormCount.scalar_coord]
    exact hq_scalar
  have hq_nonneg : 0 ≤ q := by
    rw [← hsum]
    exact Finset.sum_nonneg (fun a _ => mul_self_nonneg _)
  have hq_one : q = 1 := by nlinarith
  simpa [hq_one] using hq

#print axioms CliffAuto.CasesLarge.C1111UnitNorm.unit_norm5b

end CliffAuto.CasesLarge.C1111UnitNorm
