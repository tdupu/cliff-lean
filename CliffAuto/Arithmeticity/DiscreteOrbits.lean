import CliffAuto.Arithmeticity.ProperDiscontinuityQuotient
import Mathlib.Topology.DiscreteSubset

/-!
# Discrete orbits from a properly discontinuous action

For the orbit-discreteness clause of `thm:arithmeticity-main` (auto-tex
L795–L799), a properly discontinuous action on a locally compact
Hausdorff space has discrete orbits. Applied to the right-coset space
`H/K`, the properly discontinuous action comes from the external
Borel–Harish-Chandra discreteness input through
`arithmetic_quotient_properlyDiscontinuous`.

This does not identify `H/K` with the manuscript's hyperbolic space or
establish finite volume of its arithmetic quotient.
-/

open Topology

namespace CliffAuto.Arithmeticity.DiscreteOrbits

/-- Each orbit of a properly discontinuous group action on a locally
compact Hausdorff space is discrete in the subspace topology. -/
theorem orbit_isDiscrete {G X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    (x : X) : IsDiscrete (MulAction.orbit G x) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  have hOrbit : MulAction.orbit G y = MulAction.orbit G x :=
    MulAction.orbit_eq_iff.mpr hy
  obtain ⟨U, hU, hdisj⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_disjoint_image G y
  obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hVo, Set.ext fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨hzV, hzOrbit⟩ := hz
    rw [← hOrbit] at hzOrbit
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hzOrbit
    by_contra hne
    have hMem : g • y ∈ (g • ·) '' U ∩ U :=
      ⟨⟨y, hVU hyV, rfl⟩, hVU hzV⟩
    exact (hdisj g hne).le_bot hMem
  · intro hz
    have hzy : z = y := by simpa using hz
    subst z
    exact ⟨hyV, hy⟩

/-- The orbit-discreteness consequence on `H/K`, conditional on the
discreteness output of Borel–Harish-Chandra. In a semisimple Lie group
with compact `K`, the quotient has the stated separation and local
compactness properties. -/
theorem arithmetic_quotient_orbit_isDiscrete
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (Γ K : Subgroup H)
    [T2Space (H ⧸ K)] [LocallyCompactSpace (H ⧸ K)]
    (hBHC_discrete : IsArithmetic H Γ → IsDiscrete (Γ : Set H))
    (hArithmetic : IsArithmetic H Γ) (hK : IsCompact (K : Set H))
    (x : H ⧸ K) : IsDiscrete (MulAction.orbit Γ x) := by
  letI : ProperlyDiscontinuousSMul Γ (H ⧸ K) :=
    ProperDiscontinuityQuotient.arithmetic_quotient_properlyDiscontinuous
      Γ K hBHC_discrete hArithmetic hK
  exact orbit_isDiscrete x

#print axioms CliffAuto.Arithmeticity.DiscreteOrbits.orbit_isDiscrete
#print axioms CliffAuto.Arithmeticity.DiscreteOrbits.arithmetic_quotient_orbit_isDiscrete

end CliffAuto.Arithmeticity.DiscreteOrbits
