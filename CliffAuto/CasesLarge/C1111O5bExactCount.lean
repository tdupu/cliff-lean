import CliffAuto.CasesLarge.C1111O5bImageUpperBound
import CliffAuto.CasesLarge.C1111O5bSetCard
import CliffAuto.CasesLarge.C1111O50Card

/-!
# Exact Clifford-unit count for the oddball order

The realized signed-code image is exactly the 960 explicit witness
codes. Each realized code has two Clifford-unit lifts, giving 1920.
-/

namespace CliffAuto.CasesLarge.C1111O5bExactCount

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode)
open CliffAuto.CasesLarge.C1111O5bBitCode (SignedCode bitCode)
open CliffAuto.CasesLarge.C1111O5bImageLowerBound
  (pairCode pairCode_injective witnessUnit pairCode_realized)
open CliffAuto.CasesLarge.C1111O5bImageUpperBound (all_codes_known)
open CliffAuto.CasesLarge.C1111O5bSetCard (cliffordUnits_ncard_eq_twice_image)

private abbrev U := CU O5b orders.2

private theorem rawCode_eq_of_bitCode_eq {u v : U}
    (h : bitCode u = bitCode v) : rawCode u = rawCode v := by
  simpa [rawCode] using
    congrArg (fun c : SignedCode => ((c.1 : Fin 5 → Fin 5), c.2)) h

private theorem bitCode_eq_of_rawCode_eq {u v : U}
    (h : rawCode u = rawCode v) : bitCode u = bitCode v := by
  apply Prod.ext
  · apply Equiv.ext
    intro k
    simpa [rawCode] using congrArg (fun c : RawCode => c.1 k) h
  · funext k
    simpa [rawCode] using congrArg (fun c : RawCode => c.2 k) h

private theorem witness_bitCode_injective :
    Function.Injective (fun ij : Fin 60 × Fin 16 => bitCode (witnessUnit ij)) := by
  intro x y h
  apply pairCode_injective
  calc
    pairCode x = rawCode (witnessUnit x) := (pairCode_realized x).symm
    _ = rawCode (witnessUnit y) := rawCode_eq_of_bitCode_eq h
    _ = pairCode y := pairCode_realized y

/-- Exactly 960 signed codes occur among the oddball Clifford units. -/
theorem bitCode_image_card : (Finset.univ.image bitCode).card = 960 := by
  have himage : (Finset.univ.image bitCode) =
      Finset.univ.image (fun ij : Fin 60 × Fin 16 => bitCode (witnessUnit ij)) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨ij, h⟩ := all_codes_known u
      exact ⟨ij, (bitCode_eq_of_rawCode_eq (h.trans (pairCode_realized ij).symm)).symm⟩
    · rintro ⟨ij, rfl⟩
      exact ⟨witnessUnit ij, rfl⟩
  rw [himage, Finset.card_image_of_injective _ witness_bitCode_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The concrete oddball order has exactly 1920 Clifford units. -/
theorem cliffordUnits_O5b_ncard : (cliffordUnits O5b).ncard = 1920 := by
  rw [cliffordUnits_ncard_eq_twice_image, bitCode_image_card]

/-- Sorry-free replacement of both conjuncts of `C1111.units_card`. -/
theorem C1111_units_card_replacement :
    (cliffordUnits CliffCases.C1111.O50).ncard = 1152 ∧
    (cliffordUnits CliffCases.C1111.O5b).ncard = 1920 := by
  constructor
  · exact CliffAuto.CasesLarge.C1111O50Card.C1111_units_O50_card
  · rw [CliffAuto.CasesLarge.C1111Fixed.O5b_eq]
    exact cliffordUnits_O5b_ncard

#print axioms CliffAuto.CasesLarge.C1111O5bExactCount.bitCode_image_card
#print axioms CliffAuto.CasesLarge.C1111O5bExactCount.cliffordUnits_O5b_ncard
#print axioms CliffAuto.CasesLarge.C1111O5bExactCount.C1111_units_card_replacement

end CliffAuto.CasesLarge.C1111O5bExactCount
