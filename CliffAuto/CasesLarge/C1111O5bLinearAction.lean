import CliffAuto.CasesLarge.C1111UnitNorm
import CliffAuto.CasesO5.NotInvariant

/-!
# Linear equations for an oddball Clifford-unit action

The count of 1920 Clifford units of `𝒪_{5,!}` in `rem:not-invariant`
(auto tex L7437–L7438) can be bounded above by ruling out signed codes.
Every realized code satisfies the following linear equations in the sixteen
rational coordinates of its lift. This module does not assert the upper bound.
-/

namespace CliffAuto.CasesLarge.C1111O5bLinearAction

open CliffCases CliffAuto.CasesO5.NotInvariant

private abbrev U := CU O5b orders.2

/-- A norm-one Clifford unit has `rev u * par u = 1`. -/
theorem rev_mul_par_eq_one (u : U) :
    Cl.rev (((u : Aˣ) : A)) * Cl.par (((u : Aˣ) : A)) = 1 := by
  have hmem : (((u : Aˣ) : A)) ∈ cliffordUnits O5b :=
    (coe_CU_iff O5b orders.2 _).2 ⟨u, u.2, rfl⟩
  have hnorm := CliffAuto.CasesLarge.C1111UnitNorm.unit_norm5b hmem
  simpa using (rev_mul_par_of_norm (u : Aˣ) (q := 1) (by simpa using hnorm))

/-- The signed action code of any Clifford unit imposes linear equations on its lift. -/
theorem linear_action (u : U) (k : Fin 5) :
    (((u : Aˣ) : A)) * E k =
      (sgn u k • E (sig u k)) * Cl.par (((u : Aˣ) : A)) := by
  have hrev := rev_mul_par_eq_one u
  calc
    (((u : Aˣ) : A)) * E k =
        ((((u : Aˣ) : A)) * E k) *
          (Cl.rev (((u : Aˣ) : A)) * Cl.par (((u : Aˣ) : A))) := by
            rw [hrev, mul_one]
    _ = ((((u : Aˣ) : A)) * E k * Cl.rev (((u : Aˣ) : A))) *
          Cl.par (((u : Aˣ) : A)) := by noncomm_ring
    _ = (sgn u k • E (sig u k)) * Cl.par (((u : Aˣ) : A)) := by
          rw [(sgn_spec u k).2]

#print axioms CliffAuto.CasesLarge.C1111O5bLinearAction.rev_mul_par_eq_one
#print axioms CliffAuto.CasesLarge.C1111O5bLinearAction.linear_action

end CliffAuto.CasesLarge.C1111O5bLinearAction
