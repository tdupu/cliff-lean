import CliffAuto.CasesLarge.C1111O50Parity

/-!
# Normal form for `𝒪_{5,0}` Clifford units

The number 1152 in the proof of `rem:not-invariant` (auto tex L7437–7438)
can be reduced to two classes of units of `𝒪₄`. The checked parity split
places each unit either in the even part or in its translate by `i₁`;
`O50FdInf.even_CU` identifies the even part with the image of `φ`.
This file proves the covering normal form. Disjointness and cardinality remain.
-/

namespace CliffAuto.CasesLarge.C1111O50Classes

open CliffCases CliffAuto.CasesO5.FdInfOddball CliffAuto.CasesO5.O50FdInf

private abbrev e1 : A := Cl.blade 1

/-- Every `𝒪_{5,0}` Clifford unit lies in one of the two `𝒪₄` classes. -/
theorem unit_normal_form {u : A} (hu : u ∈ cliffordUnits O50) :
    (∃ v : A4, v ∈ cliffordUnits CliffCases.C111.O4 ∧ u = phi v) ∨
    (∃ v : A4, v ∈ cliffordUnits CliffCases.C111.O4 ∧
      u = Cl.conj e1 * phi v) := by
  rcases CliffAuto.CasesLarge.C1111O50Parity.unit_even_or_e1_even hu with heven | heven
  · obtain ⟨hv, hphi⟩ := even_CU hu heven
    exact Or.inl ⟨phinv u, hv, hphi.symm⟩
  · have hw : e1 * u ∈ cliffordUnits O50 := mul_mem_CU50 e1_CU hu
    obtain ⟨hv, hphi⟩ := even_CU hw heven
    refine Or.inr ⟨phinv (e1 * u), hv, ?_⟩
    calc u = (Cl.conj e1 * e1) * u := by rw [conj_e1_mul, one_mul]
      _ = Cl.conj e1 * (e1 * u) := by rw [mul_assoc']
      _ = Cl.conj e1 * phi (phinv (e1 * u)) := by rw [hphi]

#print axioms CliffAuto.CasesLarge.C1111O50Classes.unit_normal_form

end CliffAuto.CasesLarge.C1111O50Classes
