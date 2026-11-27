import CliffAuto.CasesLarge.C1111O5bActionFibers

/-!
# Signed-permutation codes for oddball Clifford units

For the 1920 Clifford-unit count in the proof of `rem:not-invariant`
(auto tex L7437–7438), each unit has a permutation of the five vector
basis elements and five rational signs. Equal codes imply equal actions,
so the checked action-fiber theorem gives lifts differing by a scalar sign.
This does not count the image of the code.
-/

namespace CliffAuto.CasesLarge.C1111O5bActionCode

open CliffCases CliffAuto.CasesO5.NotInvariant

private abbrev U := CU O5b orders.2

/-- Permutation and sign data of the action on the five vector basis elements. -/
noncomputable def actionCode (u : U) : Equiv.Perm (Fin 5) × (Fin 5 → ℚ) :=
  (psi u, sgn u)

theorem actionCode_fibers (u v : U) (h : actionCode u = actionCode v) :
    ((v : Aˣ) : A) = ((u : Aˣ) : A) ∨
      ((v : Aˣ) : A) = -((u : Aˣ) : A) := by
  have hsig : ∀ k : Fin 5, sig u k = sig v k := by
    intro k
    have h' := congrArg (fun c : Equiv.Perm (Fin 5) × (Fin 5 → ℚ) => c.1 k) h
    simpa [actionCode, psi] using h'
  have hsgn : ∀ k : Fin 5, sgn u k = sgn v k := by
    intro k
    have h' := congrArg (fun c : Equiv.Perm (Fin 5) × (Fin 5 → ℚ) => c.2 k) h
    simpa [actionCode] using h'
  apply CliffAuto.CasesLarge.C1111O5bActionFibers.same_action_eq_or_neg u v
  intro k
  change ((u : Aˣ) : A) * E k * Cl.rev ((u : Aˣ) : A) =
    ((v : Aˣ) : A) * E k * Cl.rev ((v : Aˣ) : A)
  rw [(sgn_spec u k).2, (sgn_spec v k).2, hsig k, hsgn k]

#print axioms CliffAuto.CasesLarge.C1111O5bActionCode.actionCode_fibers

end CliffAuto.CasesLarge.C1111O5bActionCode
