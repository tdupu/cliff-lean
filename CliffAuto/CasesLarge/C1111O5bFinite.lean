import CliffAuto.CasesLarge.C1111O5bBounds

/-!
# Finiteness of the oddball Clifford-unit set

For the 1920-unit count in the proof of `rem:not-invariant` (auto tex
L7437–7438), the coordinate bounds put every Clifford unit of `𝒪_{5,!}`
inside a finite product of nine rational coordinate values. This proves
finiteness, not the cardinality asserted in the manuscript.
-/

namespace CliffAuto.CasesLarge.C1111O5bFinite

open CliffCases CliffAuto.CasesO5.NotInvariant

private def coordinateValues : Set ℚ :=
  (fun z : ℤ => (z : ℚ) / 4) '' Set.Icc (-4 : ℤ) 4

private theorem coordinateValues_finite : coordinateValues.Finite :=
  (Set.finite_Icc (-4 : ℤ) 4).image _

/-- The Clifford-unit set of the displayed oddball order is finite. -/
theorem units_finite : (cliffordUnits O5b).Finite := by
  have hprod : (Set.univ.pi fun _ : Fin 16 => coordinateValues).Finite :=
    Set.Finite.pi fun _ => coordinateValues_finite
  apply hprod.subset
  intro x hx j _
  obtain ⟨z, hz, hlow, hhigh⟩ :=
    CliffAuto.CasesLarge.C1111O5bBounds.unit_coord_bound hx j
  refine ⟨z, ⟨hlow, hhigh⟩, ?_⟩
  dsimp
  rw [← hz]
  ring

#print axioms CliffAuto.CasesLarge.C1111O5bFinite.units_finite

end CliffAuto.CasesLarge.C1111O5bFinite
