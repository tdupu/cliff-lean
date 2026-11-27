import CliffAuto.CasesLarge.C1111O5bWitnessTables

/-!
# A 960-element lower bound for the oddball signed-code image

The 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438) reduces to a signed-code image. Sixty explicit words have
distinct permutation parts, and sixteen other words have identity
permutation and distinct signs. Their pairwise products give 960
different realized codes. This establishes a lower bound only; the
upper bound for all Clifford units remains open.
-/

namespace CliffAuto.CasesLarge.C1111O5bImageLowerBound

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawCode rawMul rawCode_mul)
open CliffAuto.CasesLarge.C1111O5bWordCode (unitWord rawCode_unitWord)
open CliffAuto.CasesLarge.C1111O5bWitnessTables

private abbrev U := CU O5b orders.2

private theorem decide_eq_right_injective (x y z : Bool)
    (h : decide (x = z) = decide (y = z)) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- A pair of permutation and sign witnesses gives a raw signed code. -/
def pairCode (ij : Fin 60 × Fin 16) : RawCode :=
  rawMul (permCode ij.1) (signCode ij.2)

/-- Distinct witness pairs give distinct signed codes. -/
theorem pairCode_injective : Function.Injective pairCode := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hp : (permCode i).1 = (permCode i').1 := by
    simpa [pairCode, rawMul, signCode_perm] using
      congrArg (fun c : RawCode => c.1) h
  have hi : i = i' := permCode_injective hp
  subst i'
  have hs : (signCode j).2 = (signCode j').2 := by
    funext k
    have hk : decide ((signCode j).2 k = (permCode i).2 k) =
        decide ((signCode j').2 k = (permCode i).2 k) := by
      simpa [pairCode, rawMul, signCode_perm] using
        congrArg (fun c : RawCode => c.2 k) h
    exact decide_eq_right_injective _ _ _ hk
  have hj : j = j' := signCode_injective hs
  subst j'
  rfl

/-- The product of the two explicit unit words realizes the pair code. -/
def witnessUnit (ij : Fin 60 × Fin 16) : U :=
  unitWord (permWords ij.1) * unitWord (signWords ij.2)

theorem pairCode_realized (ij : Fin 60 × Fin 16) :
    rawCode (witnessUnit ij) = pairCode ij := by
  rw [witnessUnit, rawCode_mul, rawCode_unitWord, rawCode_unitWord]
  rfl

/-- At least 960 different signed codes occur among the oddball Clifford units. -/
theorem image_ncard_ge_960 : 960 ≤ (Set.range rawCode).ncard := by
  have hsubset : Set.range pairCode ⊆ Set.range rawCode := by
    rintro c ⟨ij, rfl⟩
    exact ⟨witnessUnit ij, pairCode_realized ij⟩
  have hle := Set.ncard_le_ncard hsubset
  rw [Set.ncard_range_of_injective pairCode_injective] at hle
  simpa [Nat.card_prod] using hle

#print axioms CliffAuto.CasesLarge.C1111O5bImageLowerBound.pairCode_injective
#print axioms CliffAuto.CasesLarge.C1111O5bImageLowerBound.pairCode_realized
#print axioms CliffAuto.CasesLarge.C1111O5bImageLowerBound.image_ncard_ge_960

end CliffAuto.CasesLarge.C1111O5bImageLowerBound
