import CliffAuto.CasesLarge.C1111O5bRawIdentity

/-!
# Codes of explicit words in oddball-order row units

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438), this module evaluates a finite word in the sixteen
checked row units using the computable signed-code multiplication.
It is a bridge for a small witness certificate; no image size is
claimed here.
-/

namespace CliffAuto.CasesLarge.C1111O5bWordCode

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bGenerators (generators)
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode rawMul rawRowCode rawCode_mul rawCode_generator)
open CliffAuto.CasesLarge.C1111O5bRawIdentity (rawId rawCode_one)

private abbrev U := CU O5b orders.2

/-- Evaluate a word as a Clifford unit, multiplying generators on the right. -/
def unitWord (w : List (Fin 16)) : U :=
  w.foldl (fun u i => u * generators i) 1

/-- Evaluate the same word in the computable raw signed-code representation. -/
def codeWord (w : List (Fin 16)) : RawCode :=
  w.foldl (fun c i => rawMul c (rawRowCode i)) rawId

private theorem foldl_code (w : List (Fin 16)) (u : U) (c : RawCode)
    (h : rawCode u = c) :
    rawCode (w.foldl (fun v i => v * generators i) u) =
      w.foldl (fun d i => rawMul d (rawRowCode i)) c := by
  induction w generalizing u c with
  | nil => simpa using h
  | cons i w ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [rawCode_mul, h, rawCode_generator]

/-- Every computable word code is realized by its Clifford-unit word. -/
theorem rawCode_unitWord (w : List (Fin 16)) : rawCode (unitWord w) = codeWord w := by
  exact foldl_code w 1 rawId rawCode_one

#print axioms CliffAuto.CasesLarge.C1111O5bWordCode.rawCode_unitWord

end CliffAuto.CasesLarge.C1111O5bWordCode
