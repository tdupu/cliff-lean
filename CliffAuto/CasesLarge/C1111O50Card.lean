import CliffAuto.CasesLarge.C1111O50Disjoint
import CliffAuto.CasesLarge.C111Units
import CliffAuto.CasesLarge.C1111Fixed

/-!
# The 1152 Clifford units of `𝒪_{5,0}`

The proof of `rem:not-invariant` at auto tex L7437–7438 states that the
Clifford-unit group of `𝒪_{5,0}` has order 1152. The prior modules show that
it is a disjoint union of the even image of the 576 Clifford units of `𝒪₄`
and its translate by `conj(i₁)`. This file performs the cardinality step.
The companion count 1920 for `𝒪_{5,!}` remains open.
-/

namespace CliffAuto.CasesLarge.C1111O50Card

open CliffCases CliffAuto.CasesO5.FdInfOddball CliffAuto.CasesO5.O50FdInf

private abbrev e1 : A := Cl.blade 1
private abbrev U4 : Set A4 := cliffordUnits CliffCases.C111.O4
private abbrev evenClass : Set A := phi '' U4
private abbrev oddClass : Set A := (fun v : A4 => Cl.conj e1 * phi v) '' U4

private theorem conj_e1_CU : Cl.conj e1 ∈ cliffordUnits O50 := by
  let E : Aˣ := ⟨e1, Cl.conj e1, e1_conj, conj_e1_mul⟩
  have hE : E ∈ CliffAuto.CasesO5.NotInvariant.CU
      CliffAuto.CasesO5.NotInvariant.O50 CliffAuto.CasesO5.NotInvariant.orders.1 := by
    obtain ⟨v, hv, hval⟩ :=
      (CliffAuto.CasesO5.NotInvariant.coe_CU_iff
        CliffAuto.CasesO5.NotInvariant.O50 CliffAuto.CasesO5.NotInvariant.orders.1 e1).1 e1_CU
    have hve : v = E := Units.ext (by simpa [E] using hval)
    exact hve ▸ hv
  apply (CliffAuto.CasesO5.NotInvariant.coe_CU_iff
    CliffAuto.CasesO5.NotInvariant.O50 CliffAuto.CasesO5.NotInvariant.orders.1 _).2
  exact ⟨E⁻¹, (CliffAuto.CasesO5.NotInvariant.CU _ _).inv_mem hE, rfl⟩

private theorem CU_eq_union : cliffordUnits O50 = evenClass ∪ oddClass := by
  ext u
  constructor
  · intro hu
    rcases CliffAuto.CasesLarge.C1111O50Classes.unit_normal_form hu with
      ⟨v, hv, huv⟩ | ⟨v, hv, huv⟩
    · exact Or.inl ⟨v, hv, huv.symm⟩
    · exact Or.inr ⟨v, hv, huv.symm⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact (phi_CU hv).1
    · exact mul_mem_CU50 conj_e1_CU (phi_CU hv).1

private theorem U4_card : U4.ncard = 576 := by
  change (cliffordUnits CliffCases.C111.O4).ncard = 576
  rw [← CliffAuto.CasesLarge.C111Units.units_eq_cliffordUnits]
  exact CliffAuto.CasesLarge.C111Units.units_O4_card'

private theorem odd_injective :
    Function.Injective (fun v : A4 => Cl.conj e1 * phi v) := by
  intro v w h
  apply phi_injective
  calc phi v = e1 * (Cl.conj e1 * phi v) := by rw [mul_assoc', e1_conj, Cl.one_mul]
    _ = e1 * (Cl.conj e1 * phi w) := congrArg (fun z : A => e1 * z) h
    _ = phi w := by rw [mul_assoc', e1_conj, Cl.one_mul]

private theorem classes_disjoint : Disjoint evenClass oddClass := by
  rw [Set.disjoint_left]
  intro u huE huO
  obtain ⟨v, hv, rfl⟩ := huE
  obtain ⟨w, _, hw⟩ := huO
  exact CliffAuto.CasesLarge.C1111O50Disjoint.classes_disjoint hv hw.symm

/-- The Clifford-unit group of `𝒪_{5,0}` has 1152 elements. -/
theorem units_O50_card : (cliffordUnits O50).ncard = 1152 := by
  have hfin : U4.Finite := Set.finite_of_ncard_ne_zero (by rw [U4_card]; norm_num)
  have heven : evenClass.ncard = 576 := by
    change (phi '' U4).ncard = 576
    rw [Set.ncard_image_of_injective _ phi_injective, U4_card]
  have hodd : oddClass.ncard = 576 := by
    change ((fun v : A4 => Cl.conj e1 * phi v) '' U4).ncard = 576
    rw [Set.ncard_image_of_injective _ odd_injective, U4_card]
  rw [CU_eq_union, Set.ncard_union_eq classes_disjoint (hfin.image _) (hfin.image _),
    heven, hodd]

/-- The first conjunct of the ported `C1111.units_card`, for its exact order. -/
theorem C1111_units_O50_card :
    (cliffordUnits CliffCases.C1111.O50).ncard = 1152 := by
  rw [CliffAuto.CasesLarge.C1111Fixed.O50_eq]
  exact units_O50_card

#print axioms CliffAuto.CasesLarge.C1111O50Card.units_O50_card
#print axioms CliffAuto.CasesLarge.C1111O50Card.C1111_units_O50_card

end CliffAuto.CasesLarge.C1111O50Card
