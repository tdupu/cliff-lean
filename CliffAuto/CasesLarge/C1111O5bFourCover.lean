import CliffAuto.CasesLarge.C1111O5bSignCover

/-!
# Four-class cover of signed permutation codes

The sixty permutation witnesses and sixteen sign witnesses cover every
signed permutation of five basis indices after multiplication by one
of four fixed representatives. This is a finite statement about raw
codes; it does not assert that all four classes are realized by units.
-/

namespace CliffAuto.CasesLarge.C1111O5bFourCover

open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawMul)
open CliffAuto.CasesLarge.C1111O5bImageLowerBound (pairCode)
open CliffAuto.CasesLarge.C1111O5bPermCover (swap01 permTarget perm_cover)
open CliffAuto.CasesLarge.C1111O5bSignCover (repCode signTarget sign_cover)
open CliffAuto.CasesLarge.C1111O5bWitnessTables (signCode_perm)

/-- The permutation part of a known code followed by a representative. -/
theorem class_perm (i : Fin 60) (j : Fin 16) (swapped flipped : Bool)
    (k : Fin 5) :
    (rawMul (pairCode (i, j)) (repCode swapped flipped)).1 k =
      permTarget i swapped k := by
  cases swapped <;> simp [rawMul, pairCode, repCode, permTarget, signCode_perm]

/-- Every raw signed permutation lies in one of the four classes. -/
theorem four_cover (p : Equiv.Perm (Fin 5)) (s : Fin 5 → Bool) :
    ∃ i : Fin 60, ∃ j : Fin 16, ∃ swapped flipped : Bool,
      ((p : Fin 5 → Fin 5), s) =
        rawMul (pairCode (i, j)) (repCode swapped flipped) := by
  obtain ⟨i, swapped, hp⟩ := perm_cover p
  obtain ⟨j, flipped, hs⟩ := sign_cover i swapped s
  refine ⟨i, j, swapped, flipped, ?_⟩
  apply Prod.ext
  · funext k
    exact (hp k).trans (class_perm i j swapped flipped k).symm
  · funext k
    exact hs k

#print axioms CliffAuto.CasesLarge.C1111O5bFourCover.class_perm
#print axioms CliffAuto.CasesLarge.C1111O5bFourCover.four_cover

end CliffAuto.CasesLarge.C1111O5bFourCover
