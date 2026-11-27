import CliffAuto.CasesLarge.C1111O5bRepExclude
import CliffAuto.CasesLarge.C1111O5bCodeCancel

/-!
# Exhaustion of oddball Clifford-unit signed codes

Every realized signed code is one of the 960 explicit witness codes.
The four-class cover reduces this to the three excluded representatives.
-/

namespace CliffAuto.CasesLarge.C1111O5bImageUpperBound

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode rawMul)
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode)
open CliffAuto.CasesLarge.C1111O5bImageLowerBound (pairCode witnessUnit pairCode_realized)
open CliffAuto.CasesLarge.C1111O5bSignCover (repCode)
open CliffAuto.CasesLarge.C1111O5bFourCover (four_cover)
open CliffAuto.CasesLarge.C1111O5bCodeCancel (rawCode_div_left)
open CliffAuto.CasesLarge.C1111O5bRepExclude (no_outside_rep)

private abbrev U := CU O5b orders.2

private theorem rawMul_rep_identity (c : RawCode) :
    rawMul c (repCode false false) = c := by
  apply Prod.ext
  · funext k
    rfl
  · funext k
    cases h : c.2 k <;> simp [rawMul, repCode, h]

/-- The raw code of any Clifford unit occurs in the explicit 960-code table. -/
theorem all_codes_known (u : U) :
    ∃ ij : Fin 60 × Fin 16, rawCode u = pairCode ij := by
  obtain ⟨i, j, swapped, flipped, hc⟩ :=
    four_cover (psi u) (fun k => decide (sgn u k = 1))
  have hr : rawCode u = rawMul (pairCode (i, j)) (repCode swapped flipped) := by
    simpa [rawCode, bitCode] using hc
  have hd : rawCode ((witnessUnit (i, j))⁻¹ * u) = repCode swapped flipped := by
    apply rawCode_div_left (witnessUnit (i, j)) u
    simpa [pairCode_realized] using hr
  obtain ⟨rfl, rfl⟩ := no_outside_rep _ _ _ hd
  exact ⟨(i, j), by simpa [rawMul_rep_identity] using hr⟩

#print axioms CliffAuto.CasesLarge.C1111O5bImageUpperBound.all_codes_known

end CliffAuto.CasesLarge.C1111O5bImageUpperBound
