import CliffAuto.CasesLarge.C1111O5bQuarters

/-!
# Finite coordinate bounds for oddball Clifford units

For the 1920-unit count quoted in the proof of `rem:not-invariant`
(auto tex L7437–7438), each blade coordinate of a Clifford unit of
`𝒪_{5,!}` is an integer multiple of `1/4` between `-1` and `1`.
This is a finite-search reduction, not the cardinality result.
-/

namespace CliffAuto.CasesLarge.C1111O5bBounds

open CliffCases CliffAuto.CasesO5.NotInvariant

/-- Four times any coordinate of an oddball Clifford unit lies in `[-4,4] ∩ ℤ`. -/
theorem unit_coord_bound {x : A} (hx : x ∈ cliffordUnits O5b) (j : Fin 16) :
    ∃ z : ℤ, 4 * x j = z ∧ -4 ≤ z ∧ z ≤ 4 := by
  obtain ⟨z, hz⟩ := CliffAuto.CasesLarge.C1111O5bQuarters.coords_quarters x hx.1.1 j
  have hsphere : (∑ a : Fin 16, x a * x a) = 1 := by
    rw [← CliffAuto.CasesLarge.C1111NormCount.scalar_coord,
      CliffAuto.CasesLarge.C1111UnitNorm.unit_norm5b hx]
    rfl
  have hj : x j * x j ≤ 1 := by
    calc x j * x j ≤ ∑ a : Fin 16, x a * x a := by
          exact Finset.single_le_sum (f := fun a => x a * x a)
            (fun a _ => mul_self_nonneg _) (Finset.mem_univ j)
      _ = 1 := hsphere
  refine ⟨z, hz, ?_, ?_⟩
  · have h : (-4 : ℚ) ≤ z := by rw [← hz]; nlinarith
    exact_mod_cast h
  · have h : (z : ℚ) ≤ 4 := by rw [← hz]; nlinarith
    exact_mod_cast h

#print axioms CliffAuto.CasesLarge.C1111O5bBounds.unit_coord_bound

end CliffAuto.CasesLarge.C1111O5bBounds
