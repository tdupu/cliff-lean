import CliffAuto.CasesO5.O50FdInf

/-!
# The two parity classes of Clifford units of `𝒪_{5,0}`

The proof of `rem:not-invariant` records the order 1152 of the Clifford-unit
group of `𝒪_{5,0}` (auto tex L7437–7438). This file proves a structural step
toward that count: every such unit is even, or becomes even after left
multiplication by `i₁`. The checked `O50FdInf.even_CU` identifies the even
class with Clifford units of `𝒪₄`; their order 576 is proved in
`CasesLarge/C111Units.lean`. No cardinality is asserted here.
-/

namespace CliffAuto.CasesLarge.C1111O50Parity

open CliffCases CliffAuto.CasesO5.FdInfOddball CliffAuto.CasesO5.O50FdInf

private abbrev e1 : A := Cl.blade 1

theorem piM_e1_mul00 {u : A} (hu : VPres u) :
    piM (e1 * u) 0 0 = -piM u 0 0 := by
  rw [piM_mul e1_vpres hu, Matrix.mul_apply]
  simp [piM_e1, e1, sgn1, Fin.sum_univ_five]

/-- Each Clifford unit is even, or its product with `i₁` is even. -/
theorem unit_even_or_e1_even {u : A} (hu : u ∈ cliffordUnits O50) :
    Cl.par u = u ∨ Cl.par (e1 * u) = e1 * u := by
  obtain ⟨h00, hcol, _⟩ := piM_split hu
  rcases h00 with h00 | h00
  · exact Or.inl (even_of_fix hu h00 hcol)
  · right
    have hw : e1 * u ∈ cliffordUnits O50 := mul_mem_CU50 e1_CU hu
    obtain ⟨_, hcolw, _⟩ := piM_split hw
    apply even_of_fix hw _ hcolw
    rw [piM_e1_mul00 hu.2.2, h00]
    ring

#print axioms CliffAuto.CasesLarge.C1111O50Parity.unit_even_or_e1_even

end CliffAuto.CasesLarge.C1111O50Parity
