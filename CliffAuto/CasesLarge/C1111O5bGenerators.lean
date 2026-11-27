import CliffAuto.CasesLarge.C1111O5bKernel

/-!
# Sixteen explicit Clifford units of `𝒪_{5,!}`

The proof of `rem:not-invariant` (auto tex L7437–7438) quotes 1920 Clifford
units of `𝒪_{5,!}`. Each row of the explicit lattice basis in
`CasesO5/NotInvariant.lean` is itself a Clifford unit. This file checks those
sixteen generator candidates in the Lean kernel; their generated subgroup's
order is a separate obligation.
-/

namespace CliffAuto.CasesLarge.C1111O5bGenerators

open CliffCases CliffAuto.CasesO5.NotInvariant

/-- The `i`th row of the explicit basis of `𝒪_{5,!}`. -/
def row (i : Fin 16) : A := Cl.mk (O5bB i)

theorem row_norm : ∀ i : Fin 16,
    row i * Cl.conj (row i) = 1 ∧ Cl.conj (row i) * row i = 1 := by
  decide +kernel

def rowUnit (i : Fin 16) : Aˣ :=
  ⟨row i, Cl.conj (row i), (row_norm i).1, (row_norm i).2⟩

private theorem row_check : ∀ i : Fin 16, latCheck O5bD (row i) = true := by
  decide +kernel

private theorem conj_row_check : ∀ i : Fin 16,
    latCheck O5bD (Cl.conj (row i)) = true := by
  decide +kernel

private theorem row_vpres_basis : ∀ i : Fin 16, ∀ k : Fin 5,
    Cl.IsVec (row i * E k * Cl.rev (row i)) := by
  decide +kernel

/-- All basis rows belong to the Clifford-unit group of `𝒪_{5,!}`. -/
theorem row_mem (i : Fin 16) : rowUnit i ∈ CU O5b orders.2 := by
  refine ⟨?_, ?_, ⟨1, ?_⟩, isVec_of_basis _ (row_vpres_basis i)⟩
  · exact (latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2 _).1 (row_check i)
  · exact (latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2 _).1 (conj_row_check i)
  · change row i * Cl.conj (row i) = 1 • (1 : A)
    rw [(row_norm i).1, one_smul]

/-- The explicit basis rows, as elements of the Clifford-unit subgroup. -/
def generators (i : Fin 16) : CU O5b orders.2 := ⟨rowUnit i, row_mem i⟩

#print axioms CliffAuto.CasesLarge.C1111O5bGenerators.row_mem

end CliffAuto.CasesLarge.C1111O5bGenerators
