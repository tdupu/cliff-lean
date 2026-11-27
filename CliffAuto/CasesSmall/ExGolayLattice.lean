import CliffAuto.CasesSmall.ExGolayConcrete
import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Golay.Basic

/-!
# A root of the concrete Golay Construction A lattice

For `ex:golay-order` (auto-tex lines 3322–3331), Tau Ceti's bundled
Construction A lattice uses the dot product divided by two, corresponding
to scaling the manuscript's unscaled lattice by `1 / √2`. This file proves
that it contains a vector of norm two. The Leech lattice is not defined here,
so no formal nonisomorphism with it is asserted.
-/

namespace CliffAuto.CasesSmall.ExGolayLattice

open TauCeti.BinaryGolay TauCeti.ConstructionA
open Matrix

/-- The coordinate vector `2e₀` is a root of the Golay Construction A
integral lattice under its halved dot product. -/
theorem golay_constructionA_has_root :
    ∃ x : Fin 24 → ℚ,
      x ∈ constructionALattice.carrier ∧ constructionALattice.norm x = 2 := by
  refine ⟨Pi.single 0 (2 : ℚ), ?_, ?_⟩
  · simp only [constructionALattice_eq_integralLattice, integralLattice_carrier]
    exact single_mem_lattice 2 code.toAddSubgroup 0
  · change (form (ι := Fin 24) 2) (Pi.single 0 (2 : ℚ)) (Pi.single 0 (2 : ℚ)) = 2
    simp [form_apply, dotProduct, Pi.single_apply]

#print axioms golay_constructionA_has_root

end CliffAuto.CasesSmall.ExGolayLattice
