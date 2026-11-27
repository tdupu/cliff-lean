import CliffAuto.CasesLarge.C1111O5bSetCard

/-!
# Composition law for the oddball signed action

The 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438) is reduced to the image of a finite signed-permutation
action. This lemma records the sign component of the group action,
complementing `NotInvariant.sig_mul` for its permutation component.
It does not count the image.
-/

namespace CliffAuto.CasesLarge.C1111O5bSignMul

open CliffCases CliffAuto.CasesO5.NotInvariant

private abbrev U := CU O5b orders.2

/-- The sign at `k` for a product is the product of the second sign at `k`
and the first sign at the permuted basis index. -/
theorem sgn_mul (u w : U) (k : Fin 5) :
    sgn (u * w) k = sgn w k * sgn u (sig w k) := by
  obtain ⟨_, h1⟩ := sgn_spec w k
  obtain ⟨_, h2⟩ := sgn_spec u (sig w k)
  have hprod :
      (((u * w : U) : Aˣ) : A) * E k * Cl.rev (((u * w : U) : Aˣ) : A) =
        (sgn w k * sgn u (sig w k)) • E (sig u (sig w k)) := by
    simp only [Subgroup.coe_mul, Units.val_mul, rev_mul]
    rw [show ((u : Aˣ) : A) * (w : Aˣ) * E k *
        (Cl.rev ((w : Aˣ) : A) * Cl.rev ((u : Aˣ) : A)) =
        (u : Aˣ) * ((w : Aˣ) * E k * Cl.rev ((w : Aˣ) : A)) *
          Cl.rev ((u : Aˣ) : A) by noncomm_ring,
      h1, mul_smul_comm, smul_mul_assoc, h2, smul_smul]
  have hsame : sgn (u * w) k • E (sig (u * w) k) =
      (sgn w k * sgn u (sig w k)) • E (sig (u * w) k) := by
    rw [← (sgn_spec (u * w) k).2, sig_mul]
    exact hprod
  exact (smul_E_inj (sign_sq (sgn_spec (u * w) k).1) hsame).2

#print axioms CliffAuto.CasesLarge.C1111O5bSignMul.sgn_mul

end CliffAuto.CasesLarge.C1111O5bSignMul
