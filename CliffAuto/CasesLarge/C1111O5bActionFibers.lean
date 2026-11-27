import CliffAuto.CasesLarge.C1111O5bKernel

/-!
# Fibers of the oddball Clifford-unit action

The proof of `rem:not-invariant` (auto tex L7437–7438) quotes 1920
Clifford units of `𝒪_{5,!}`. The action on five Clifford-vector basis
elements is by signed permutations. The checked kernel theorem implies
that two units with the same action differ by a scalar sign. The size
of the action image remains to be established.
-/

namespace CliffAuto.CasesLarge.C1111O5bActionFibers

open CliffCases CliffAuto.CasesO5.NotInvariant

private abbrev U := CU O5b orders.2

private def action (u : U) (x : A) : A :=
  ((u : Aˣ) : A) * x * Cl.rev ((u : Aˣ) : A)

private theorem action_mul (u v : U) (x : A) :
    action (u * v) x = action u (action v x) := by
  simp only [action, Subgroup.coe_mul, Units.val_mul, rev_mul]
  noncomm_ring

private theorem action_one (x : A) : action (1 : U) x = x := by
  simp [action, rev_one]

/-- A signed-permutation action value has at most the two lifts differing by sign. -/
theorem same_action_eq_or_neg (u v : U)
    (h : ∀ k : Fin 5, action u (E k) = action v (E k)) :
    ((v : Aˣ) : A) = ((u : Aˣ) : A) ∨
      ((v : Aˣ) : A) = -((u : Aˣ) : A) := by
  have hfix : ∀ k : Fin 5, action (u⁻¹ * v) (E k) = E k := by
    intro k
    calc
      action (u⁻¹ * v) (E k) = action u⁻¹ (action v (E k)) := action_mul _ _ _
      _ = action u⁻¹ (action u (E k)) := by rw [h k]
      _ = action (u⁻¹ * u) (E k) := (action_mul _ _ _).symm
      _ = E k := by simp [action_one]
  have hinv : (u : Aˣ) * ((u⁻¹ : U) : Aˣ) = 1 := by
    exact congrArg (fun w : U => (w : Aˣ)) (mul_inv_cancel u)
  rcases CliffAuto.CasesLarge.C1111O5bKernel.action_kernel (u⁻¹ * v) hfix with hw | hw
  · left
    have hmul : ((u : Aˣ) : A) * (((u⁻¹ * v : U) : Aˣ) : A) = ((v : Aˣ) : A) := by
      simp only [Subgroup.coe_mul, Units.val_mul]
      rw [← mul_assoc, ← Units.val_mul, hinv, Units.val_one, one_mul]
    rw [hw, mul_one] at hmul
    exact hmul.symm
  · right
    have hmul : ((u : Aˣ) : A) * (((u⁻¹ * v : U) : Aˣ) : A) = ((v : Aˣ) : A) := by
      simp only [Subgroup.coe_mul, Units.val_mul]
      rw [← mul_assoc, ← Units.val_mul, hinv, Units.val_one, one_mul]
    rw [hw, mul_neg_one] at hmul
    exact hmul.symm

#print axioms CliffAuto.CasesLarge.C1111O5bActionFibers.same_action_eq_or_neg

end CliffAuto.CasesLarge.C1111O5bActionFibers
