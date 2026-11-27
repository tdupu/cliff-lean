import CliffAuto.CasesLarge.C1111O5bWordCode

/-!
# Small witness tables for the oddball action image

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438), the signed-code image contains sixty different
permutations and sixteen different sign codes over the identity
permutation. These short words are source-level witness data;
the distinctness and identity-permutation assertions are checked below.
The image size 960 is not concluded in this file.
-/

namespace CliffAuto.CasesLarge.C1111O5bWitnessTables

open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode)
open CliffAuto.CasesLarge.C1111O5bWordCode (codeWord)

/-- Sixty short row-unit words with distinct permutation components. -/
def permWords : Fin 60 → List (Fin 16) := ![
  [],
  [1, 1],
  [1],
  [1, 8],
  [8, 8],
  [4, 4],
  [8],
  [2, 2],
  [1, 2],
  [4],
  [2],
  [2, 1],
  [2, 10],
  [8, 12],
  [4, 12],
  [12, 12],
  [0, 0, 0, 0],
  [0, 8, 9],
  [0, 0, 10],
  [10, 10],
  [0, 4, 5],
  [0, 12],
  [6, 6],
  [0, 0, 9],
  [12],
  [0, 1, 3],
  [0, 9],
  [1, 9],
  [9, 9],
  [5, 5],
  [8, 9],
  [0, 2, 3],
  [0, 0, 0],
  [4, 5],
  [0, 10],
  [0, 0, 5],
  [0, 3],
  [10],
  [0, 5],
  [9],
  [3, 3],
  [1, 3],
  [0, 0, 2],
  [9, 8],
  [0, 0, 4],
  [0, 0],
  [0, 6],
  [2, 3],
  [0],
  [6],
  [0, 1],
  [5],
  [3],
  [3, 1],
  [0, 8],
  [5, 4],
  [0, 1, 2],
  [0, 4],
  [0, 2],
  [3, 2]]

/-- Sixteen short row-unit words with identity permutation and distinct signs. -/
def signWords : Fin 16 → List (Fin 16) := ![
  [7],
  [11],
  [13],
  [14, 15],
  [14],
  [13, 15],
  [11, 15],
  [7, 15],
  [15],
  [13, 14],
  [11, 14],
  [7, 14],
  [11, 13],
  [7, 13],
  [7, 11],
  []]

def permCode (i : Fin 60) : RawCode := codeWord (permWords i)
def signCode (j : Fin 16) : RawCode := codeWord (signWords j)

/-- The sixty explicit words have pairwise distinct permutation parts. -/
theorem permCode_injective : Function.Injective (fun i : Fin 60 => (permCode i).1) := by
  decide +kernel

/-- Each of the sixteen sign words has identity permutation. -/
theorem signCode_perm : ∀ j : Fin 16, (signCode j).1 = id := by
  decide +kernel

/-- The sixteen identity-permutation words have pairwise distinct sign parts. -/
theorem signCode_injective : Function.Injective (fun j : Fin 16 => (signCode j).2) := by
  decide +kernel

#print axioms CliffAuto.CasesLarge.C1111O5bWitnessTables.permCode_injective
#print axioms CliffAuto.CasesLarge.C1111O5bWitnessTables.signCode_perm
#print axioms CliffAuto.CasesLarge.C1111O5bWitnessTables.signCode_injective

end CliffAuto.CasesLarge.C1111O5bWitnessTables
