import CliffAuto.CasesLarge.C1111O5bFourCover
import CliffAuto.CasesLarge.C1111O5bSingleFlip
import CliffAuto.CasesLarge.C1111O5bTransposition
import CliffAuto.CasesLarge.C1111O5bSignedSwap

/-!
# Exclusion of the three outside signed-code representatives

The linear-action exclusions are expressed here in terms of the raw
code used by the four-class cover.
-/

namespace CliffAuto.CasesLarge.C1111O5bRepExclude

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bRawCode (rawCode RawCode)
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode)
open CliffAuto.CasesLarge.C1111O5bPermCover (swap01)
open CliffAuto.CasesLarge.C1111O5bSignCover (repCode)
open CliffAuto.CasesLarge.C1111O5bSingleFlip (no_single_flip)
open CliffAuto.CasesLarge.C1111O5bTransposition (no_unsigned_swap)
open CliffAuto.CasesLarge.C1111O5bSignedSwap (no_signed_swap)

private abbrev U := CU O5b orders.2

private theorem sign_pos (u : U) (k : Fin 5)
    (h : decide (sgn u k = 1) = true) : sgn u k = 1 := by
  simpa using h

private theorem sign_neg (u : U) (k : Fin 5)
    (h : decide (sgn u k = 1) = false) : sgn u k = -1 := by
  rcases (sgn_spec u k).1 with hp | hn
  · simp [hp] at h
  · exact hn

/-- Only the identity representative can be the code of a Clifford unit. -/
theorem no_outside_rep (u : U) (swapped flipped : Bool)
    (h : rawCode u = repCode swapped flipped) :
    swapped = false ∧ flipped = false := by
  have hp (k : Fin 5) : sig u k =
      (if swapped then swap01 else id) k := by
    have hk := congrArg (fun c : RawCode => c.1 k) h
    simpa [rawCode, bitCode, repCode, psi] using hk
  have hs (k : Fin 5) : decide (sgn u k = 1) =
      (if flipped then decide (k ≠ 0) else true) := by
    have hk := congrArg (fun c : RawCode => c.2 k) h
    simpa [rawCode, bitCode, repCode] using hk
  cases swapped <;> cases flipped
  · exact ⟨rfl, rfl⟩
  · exfalso
    apply no_single_flip u
    · intro k; simpa using hp k
    · apply sign_neg; simpa using hs 0
    · intro k; apply sign_pos; simpa using hs k.succ
  · exfalso
    apply no_unsigned_swap u
    · intro k
      change sig u k = ![1, 0, 2, 3, 4] k
      simpa [swap01] using hp k
    · intro k; apply sign_pos; simpa using hs k
  · exfalso
    apply no_signed_swap u
    · intro k
      change sig u k = ![1, 0, 2, 3, 4] k
      simpa [swap01] using hp k
    · apply sign_neg; simpa using hs 0
    · intro k hk; apply sign_pos; simpa [hk] using hs k

#print axioms CliffAuto.CasesLarge.C1111O5bRepExclude.no_outside_rep

end CliffAuto.CasesLarge.C1111O5bRepExclude
