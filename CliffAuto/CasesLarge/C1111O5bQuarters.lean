import CliffAuto.CasesLarge.C1111O5bKernel

/-!
# Quarter-integral coordinates in the oddball order

The order `𝒪_{5,!}` in the proof of `rem:not-invariant` (auto tex
L7437–7438) is given by the explicit lattice basis `O5bB`. Every blade
coordinate of a lattice element is a multiple of `1/4`. Combined with the
checked positive scalar norm, this gives finite coordinate bounds for the
remaining 1920-unit enumeration.
-/

namespace CliffAuto.CasesLarge.C1111O5bQuarters

open CliffCases CliffAuto.CasesO5.NotInvariant Matrix

/-- Four times the displayed rational basis matrix, as an integer matrix. -/
def B4 (i j : Fin 16) : ℤ := (4 * O5bB i j).num

theorem B4_eq : ∀ i j : Fin 16, (B4 i j : ℚ) = 4 * O5bB i j := by
  decide +kernel

/-- Each blade coordinate of an oddball-order element is quarter-integral. -/
theorem coords_quarters (x : A) (hx : x ∈ O5b) (j : Fin 16) :
    ∃ z : ℤ, 4 * x j = z := by
  obtain ⟨c, rfl⟩ := (mem_lat_iff_exists O5bB x).1 hx
  refine ⟨∑ i : Fin 16, c i * B4 i j, ?_⟩
  change (4 : ℚ) * (∑ i : Fin 16, (c i : ℚ) * O5bB i j) =
    ((∑ i : Fin 16, c i * B4 i j : ℤ) : ℚ)
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [B4_eq]; ring

#print axioms CliffAuto.CasesLarge.C1111O5bQuarters.coords_quarters

end CliffAuto.CasesLarge.C1111O5bQuarters
