import CliffAuto.CasesLarge.C1111O5bImageLowerBound
import CliffAuto.CasesLarge.C1111O5bSetCard

/-!
# A lower bound for oddball Clifford units

The proof of `rem:not-invariant` (auto tex L7437–7438) quotes 1920
Clifford units for `𝒪_{5,!}`. The 960 explicit realized signed codes,
each with two scalar-sign lifts, prove that there are at least 1920
such units. The matching upper bound remains open.
-/

namespace CliffAuto.CasesLarge.C1111O5bUnitLowerBound

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bBitCode (SignedCode bitCode)
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode)
open CliffAuto.CasesLarge.C1111O5bImageLowerBound (image_ncard_ge_960)
open CliffAuto.CasesLarge.C1111O5bSetCard (cliffordUnits_ncard_eq_twice_image)

private abbrev U := CU O5b orders.2

private def forgetPerm (c : SignedCode) : RawCode := (c.1, c.2)

private theorem rawCode_eq_forgetPerm (u : U) : rawCode u = forgetPerm (bitCode u) := rfl

/-- At least 960 codes occur in the original signed-permutation representation. -/
theorem signed_image_card_ge_960 :
    960 ≤ (Finset.univ.image bitCode).card := by
  classical
  have hfin : (Set.range rawCode).Finite := Set.toFinite _
  have hraw : 960 ≤ (Finset.univ.image rawCode).card := by
    simpa only [Set.ncard_eq_toFinset_card _ hfin,
      hfin.toFinset_range rawCode] using image_ncard_ge_960
  have hmap : Finset.univ.image rawCode =
      (Finset.univ.image bitCode).image forgetPerm := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨bitCode u, ⟨u, rfl⟩, rawCode_eq_forgetPerm u⟩
    · rintro ⟨b, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rawCode_eq_forgetPerm u⟩
  rw [hmap] at hraw
  exact hraw.trans Finset.card_image_le

/-- The concrete oddball order has at least 1920 Clifford units. -/
theorem cliffordUnits_ncard_ge_1920 :
    1920 ≤ (cliffordUnits O5b).ncard := by
  rw [cliffordUnits_ncard_eq_twice_image]
  have h := signed_image_card_ge_960
  omega

#print axioms CliffAuto.CasesLarge.C1111O5bUnitLowerBound.signed_image_card_ge_960
#print axioms CliffAuto.CasesLarge.C1111O5bUnitLowerBound.cliffordUnits_ncard_ge_1920

end CliffAuto.CasesLarge.C1111O5bUnitLowerBound
