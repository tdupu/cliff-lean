import CliffAuto.CasesLarge.C1111O5bImageReduction

/-!
# The oddball order's Clifford-unit set and signed-code image

For `rem:not-invariant` (auto tex L7437–7438), the manuscript's
`𝒪_{5,!}` Clifford-unit set has twice the cardinality of the realized
signed-permutation code image. The unproved image size 960 is the
remaining input needed for the quoted 1920 count.
-/

namespace CliffAuto.CasesLarge.C1111O5bSetCard

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode)
open CliffAuto.CasesLarge.C1111O5bImageReduction (card_eq_twice_image)

private abbrev U := CU O5b orders.2

private def unitValue (u : U) : A := ((u : Aˣ) : A)

private theorem unitValue_injective : Function.Injective unitValue := by
  intro u v h
  apply Subtype.ext
  exact Units.ext h

private theorem unit_set_eq_image :
    cliffordUnits O5b = unitValue '' (Set.univ : Set U) := by
  ext x
  rw [coe_CU_iff O5b orders.2 x]
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, u.2, rfl⟩

/-- The exact oddball Clifford-unit count is twice its finite action-image size. -/
theorem cliffordUnits_ncard_eq_twice_image :
    (cliffordUnits O5b).ncard = 2 * (Finset.univ.image bitCode).card := by
  rw [unit_set_eq_image, Set.ncard_image_of_injective _ unitValue_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, card_eq_twice_image]

#print axioms CliffAuto.CasesLarge.C1111O5bSetCard.cliffordUnits_ncard_eq_twice_image

end CliffAuto.CasesLarge.C1111O5bSetCard
