import CliffAuto.CasesLarge.C1111O50Classes

/-!
# Disjointness of the two `𝒪_{5,0}` Clifford-unit classes

For the 1152 count cited in the proof of `rem:not-invariant` (auto tex
L7437–7438), `C1111O50Classes.unit_normal_form` covers the units by two
translates of the `𝒪₄` unit group. They are disjoint because `φ(v)` is even,
whereas `conj(i₁) * φ(w)` is odd. The cardinality step remains separate.
-/

namespace CliffAuto.CasesLarge.C1111O50Disjoint

open CliffCases CliffAuto.CasesO5.FdInfOddball CliffAuto.CasesO5.O50FdInf

private abbrev e1 : A := Cl.blade 1

private theorem par_conj_e1 : Cl.par (Cl.conj e1) = -Cl.conj e1 := by
  decide +kernel

theorem par_odd (w : A4) :
    Cl.par (Cl.conj e1 * phi w) = -(Cl.conj e1 * phi w) := by
  rw [par_mul, par_conj_e1, par_phi, neg_mul]

private theorem phi_unit_ne_zero {v : A4}
    (hv : v ∈ cliffordUnits CliffCases.C111.O4) : phi v ≠ 0 := by
  intro hz
  obtain ⟨_, y, _, hxy, _⟩ := (phi_CU hv).1.1
  rw [hz, Cl.zero_mul] at hxy
  have h := congrFun hxy (0 : Fin 16)
  change (0 : ℚ) = 1 at h
  norm_num at h

/-- The even and odd images of `𝒪₄` units do not meet. -/
theorem classes_disjoint {v w : A4}
    (hv : v ∈ cliffordUnits CliffCases.C111.O4) :
    phi v ≠ Cl.conj e1 * phi w := by
  intro heq
  have hneg : phi v = -phi v := by
    calc phi v = Cl.par (phi v) := (par_phi v).symm
      _ = Cl.par (Cl.conj e1 * phi w) := congrArg Cl.par heq
      _ = -(Cl.conj e1 * phi w) := par_odd w
      _ = -phi v := by rw [heq]
  apply phi_unit_ne_zero hv
  funext i
  have h := congrFun hneg i
  change (phi v) i = -(phi v) i at h
  change (phi v) i = (0 : ℚ)
  linarith

#print axioms CliffAuto.CasesLarge.C1111O50Disjoint.classes_disjoint

end CliffAuto.CasesLarge.C1111O50Disjoint
