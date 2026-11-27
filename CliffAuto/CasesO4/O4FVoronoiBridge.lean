import CliffAuto.CasesO4.O4FCor

/-!
# The four-dimensional fundamental domain lies in the lattice Voronoi cell

This is a supporting bridge for the `L7786-proposition` and `L7795-proposition`
at auto-tex lines 7596–7615. It supplies the four-dimensional part of the
still-open inclusion `D∞ ⊆ voronoi0` for the `𝒪_{5,0}` model.
-/

namespace CliffAuto.CasesO4.O4FVoronoiBridge

open CliffAuto.CasesO4.O4F
open CliffAuto.CasesO4.O4FCor

theorem F_subset_C24 : O4FCor.F ⊆ O4F.C24 := by
  intro x hx
  obtain ⟨r, z, hz, rfl⟩ := O4FCor.mem_F.1 hx
  exact (O4FCor.Rr_aut r).C24 (O4F.Lset_subset_C24 hz)

theorem F_subset_Vor : O4FCor.F ⊆ {x | O4F.Vor x} := by
  intro x hx
  exact O4F.vor_of_C24 (F_subset_C24 hx)

#print axioms F_subset_C24
#print axioms F_subset_Vor

end CliffAuto.CasesO4.O4FVoronoiBridge
