import CliffAuto.CasesLarge.C1111O5bImageLowerBound

/-!
# Permutation-half certificate for oddball signed codes

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–L7438), the sixty explicit word permutations should cover one
half of `S₅`; right composition with the transposition of basis
indices 0 and 1 covers the other half. This finite certificate is
checked here, independently of the five sign bits.
-/

namespace CliffAuto.CasesLarge.C1111O5bPermCover

open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode)
open CliffAuto.CasesLarge.C1111O5bWitnessTables (permCode)

/-- The transposition of the scalar and first imaginary basis indices. -/
def swap01 : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]

/-- One of two permutation cosets of the sixty explicit word codes. -/
def permTarget (i : Fin 60) (swapped : Bool) : Fin 5 → Fin 5 :=
  if swapped then fun k => (permCode i).1 (swap01 k) else (permCode i).1

/-- Every permutation of five indices occurs in one of the two cosets. -/
theorem perm_cover : ∀ p : Equiv.Perm (Fin 5),
    ∃ i : Fin 60, ∃ swapped : Bool, ∀ k : Fin 5, p k = permTarget i swapped k := by
  decide +kernel

#print axioms CliffAuto.CasesLarge.C1111O5bPermCover.perm_cover

end CliffAuto.CasesLarge.C1111O5bPermCover
