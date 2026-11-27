import CliffAuto.CasesLarge.C1111O5bTwoLifts
import CliffAuto.CasesLarge.C1111O5bFinite

/-!
# Reduction of the oddball Clifford-unit count to a finite action image

For `rem:not-invariant` (auto tex L7437–7438), the exact Clifford-unit count
for `𝒪_{5,!}` is twice the number of signed-permutation codes that occur.
The image cardinality 960 remains to be checked separately.
-/

namespace CliffAuto.CasesLarge.C1111O5bImageReduction

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bBitCode (bitCode SignedCode)
open CliffAuto.CasesLarge.C1111O5bNegLift (negOne negOne_mul_ne)
open CliffAuto.CasesLarge.C1111O5bTwoLifts (bitCode_eq_iff)

private abbrev U := CU O5b orders.2

private noncomputable instance : Fintype U := by
  haveI : Finite {x : A // x ∈ cliffordUnits O5b} :=
    CliffAuto.CasesLarge.C1111O5bFinite.units_finite.to_subtype
  haveI : Finite U := Finite.of_injective
    (fun u : U => (⟨((u : Aˣ) : A), (coe_CU_iff O5b orders.2 _).2
      ⟨(u : Aˣ), u.2, rfl⟩⟩ : {x : A // x ∈ cliffordUnits O5b}))
    (by
      intro u v h
      apply Subtype.ext
      apply Units.ext
      exact congrArg Subtype.val h)
  exact Fintype.ofFinite U

/-- The exact cardinality is twice the number of realized finite action codes. -/
theorem card_eq_twice_image :
    Fintype.card U = 2 * (Finset.univ.image bitCode).card := by
  classical
  have hf (b : SignedCode) (hb : b ∈ Finset.univ.image bitCode) :
      (Finset.univ.filter (fun u : U => bitCode u = b)).card = 2 := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
    have heq : Finset.univ.filter (fun v : U => bitCode v = bitCode u) =
        {u, negOne * u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact bitCode_eq_iff u v
    rw [heq]
    simp [(negOne_mul_ne u).symm]
  calc
    Fintype.card U = ∑ b ∈ Finset.univ.image bitCode,
        (Finset.univ.filter (fun u : U => bitCode u = b)).card := by
          simpa only [Fintype.card] using
            Finset.card_eq_sum_card_image bitCode (Finset.univ : Finset U)
    _ = 2 * (Finset.univ.image bitCode).card := by
      have hsum : (∑ b ∈ Finset.univ.image bitCode,
          (Finset.univ.filter (fun u : U => bitCode u = b)).card) =
          ∑ _b ∈ Finset.univ.image bitCode, 2 := by
        apply Finset.sum_congr rfl
        intro b hb
        exact hf b hb
      rw [hsum]
      simp [mul_comm]

#print axioms CliffAuto.CasesLarge.C1111O5bImageReduction.card_eq_twice_image

end CliffAuto.CasesLarge.C1111O5bImageReduction
