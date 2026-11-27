import CliffAuto.Arithmeticity.Arithmeticity
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# The left-translation part of the arithmetic proper-discontinuity corollary

Target: `thm:borel-harish-chandra` and the following unlabelled corollary,
auto-tex L4382–4396. Borel–Harish-Chandra is an external mathematical input:
its discreteness conclusion is supplied as a hypothesis here, not declared as
a Lean axiom. The finite-covolume conclusion and the action on `H/K` remain
separate. For the left-translation assertion only, Mathlib's general topological
group lemmas close the argument from discreteness.

Divergence: the Lean statement works for a T1 topological group and packages
the source's arithmetic, semisimple-Lie, and Borel–Harish-Chandra premises in
`hBHC_discrete`. It does not claim the source's full corollary.
-/

open Topology Filter

namespace CliffAuto.Arithmeticity.ProperDiscontinuity

variable {H : Type} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T1Space H]

/-- A discrete subgroup acts properly discontinuously on its ambient group
by left multiplication. This is the first conclusion of the unlabelled
corollary after `thm:borel-harish-chandra` (auto-tex L4391–4393),
given the theorem's discreteness output. -/
theorem left_properlyDiscontinuous_of_discrete (Γ : Subgroup H)
    (hΓ : IsDiscrete (Γ : Set H)) : ProperlyDiscontinuousSMul Γ H := by
  exact Γ.properlyDiscontinuousSMul_of_tendsto_cofinite
    (Γ.tendsto_coe_cofinite_of_isDiscrete hΓ)

/-- The arithmetic form of the left-translation clause. `hBHC_discrete`
is the discreteness consequence of the externally supplied
Borel–Harish-Chandra theorem, specialized to `Γ < H`. -/
theorem arithmetic_left_properlyDiscontinuous (Γ : Subgroup H)
    (hBHC_discrete : IsArithmetic H Γ → IsDiscrete (Γ : Set H))
    (hArithmetic : IsArithmetic H Γ) : ProperlyDiscontinuousSMul Γ H := by
  exact left_properlyDiscontinuous_of_discrete Γ (hBHC_discrete hArithmetic)

#print axioms CliffAuto.Arithmeticity.ProperDiscontinuity.left_properlyDiscontinuous_of_discrete
#print axioms CliffAuto.Arithmeticity.ProperDiscontinuity.arithmetic_left_properlyDiscontinuous

end CliffAuto.Arithmeticity.ProperDiscontinuity
