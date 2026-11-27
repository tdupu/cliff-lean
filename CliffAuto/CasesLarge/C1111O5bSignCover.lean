import CliffAuto.CasesLarge.C1111O5bPermCover

/-!
# Sign-half certificate for oddball signed codes

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–L7438), the sixteen identity-permutation sign words and an
optional sign flip at index zero cover all 32 sign patterns. The
finite base certificate is checked here; transporting it through
an arbitrary known permutation is a separate step.
-/

namespace CliffAuto.CasesLarge.C1111O5bSignCover

open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawMul)
open CliffAuto.CasesLarge.C1111O5bImageLowerBound (pairCode)
open CliffAuto.CasesLarge.C1111O5bPermCover (swap01)
open CliffAuto.CasesLarge.C1111O5bWitnessTables (permCode signCode signCode_perm)

/-- One of four right-coset representatives. -/
def repCode (swapped flipped : Bool) : RawCode :=
  ((if swapped then swap01 else id),
   fun k => if flipped then decide (k ≠ (0 : Fin 5)) else true)

/-- The sign tuple of a known code followed by a chosen representative. -/
def signTarget (i : Fin 60) (j : Fin 16) (swapped flipped : Bool) : Fin 5 → Bool :=
  (rawMul (pairCode (i, j)) (repCode swapped flipped)).2

/-- The sixteen known sign words, with one optional sign flip, cover
all thirty-two sign tuples. -/
theorem base_sign_cover : ∀ s : Fin 5 → Bool,
    ∃ j : Fin 16, ∃ flipped : Bool, ∀ k : Fin 5,
      s k = if flipped = true ∧ k = 0 then !(signCode j).2 k else (signCode j).2 k := by
  decide +kernel

/-- The optional flip can be placed at any chosen coordinate. -/
theorem base_sign_cover_at (m : Fin 5) : ∀ s : Fin 5 → Bool,
    ∃ j : Fin 16, ∃ flipped : Bool, ∀ k : Fin 5,
      s k = if flipped = true ∧ k = m then !(signCode j).2 k else (signCode j).2 k := by
  fin_cases m <;> decide +kernel

private theorem signTarget_eq (i : Fin 60) (j : Fin 16)
    (swapped flipped : Bool) (k : Fin 5) :
    signTarget i j swapped flipped k =
      decide ((if flipped then decide (k ≠ 0) else true) =
        decide ((signCode j).2 ((if swapped then swap01 else id) k) =
          (permCode i).2 ((if swapped then swap01 else id) k))) := by
  simp [signTarget, repCode, pairCode, rawMul, signCode_perm]

private theorem flipBit (flipped : Bool) (k : Fin 5) :
    (if flipped then decide (k ≠ 0) else true) =
      (if flipped = true ∧ k = 0 then false else true) := by
  cases flipped <;> by_cases hk : k = 0 <;> simp [hk]

private theorem xnor_flip (s a b : Bool) (P : Prop) [Decidable P]
    (h : decide (s = a) = if P then !b else b) :
    s = decide ((if P then false else true) = decide (b = a)) := by
  by_cases hp : P <;> simp [hp] at h ⊢ <;>
    cases s <;> cases a <;> cases b <;> simp_all

/-- For each of the sixty known permutation words, with or without a
right swap, the sign words and one optional flip cover all signs. -/
theorem sign_cover (i : Fin 60) (swapped : Bool) (s : Fin 5 → Bool) :
    ∃ j : Fin 16, ∃ flipped : Bool,
      ∀ k : Fin 5, s k = signTarget i j swapped flipped k := by
  let q : Fin 5 → Fin 5 := if swapped then swap01 else id
  have q_inv : ∀ k : Fin 5, q (q k) = k := by
    cases swapped <;> decide +kernel
  have q_inj : Function.Injective q := by
    intro k l h
    have hh := congrArg q h
    simpa [q_inv] using hh
  let a : Fin 5 → Bool := (permCode i).2
  let t : Fin 5 → Bool := fun m => decide (s (q m) = a m)
  obtain ⟨j, flipped, ht⟩ := base_sign_cover_at (q 0) t
  refine ⟨j, flipped, ?_⟩
  intro k
  have ht' := ht (q k)
  change decide (s (q (q k)) = a (q k)) =
    (if flipped = true ∧ q k = q 0 then !(signCode j).2 (q k)
      else (signCode j).2 (q k)) at ht'
  rw [q_inv k] at ht'
  have hq : (q k = q 0) ↔ k = 0 := by
    constructor
    · intro h; exact q_inj h
    · intro hk; rw [hk]
  simp only [hq] at ht'
  rw [signTarget_eq, flipBit]
  change s k = decide ((if flipped = true ∧ k = 0 then false else true) =
    decide ((signCode j).2 (q k) = a (q k)))
  exact xnor_flip (s k) (a (q k)) ((signCode j).2 (q k))
    (flipped = true ∧ k = 0) ht'

#print axioms CliffAuto.CasesLarge.C1111O5bSignCover.base_sign_cover
#print axioms CliffAuto.CasesLarge.C1111O5bSignCover.base_sign_cover_at
#print axioms CliffAuto.CasesLarge.C1111O5bSignCover.sign_cover

end CliffAuto.CasesLarge.C1111O5bSignCover
