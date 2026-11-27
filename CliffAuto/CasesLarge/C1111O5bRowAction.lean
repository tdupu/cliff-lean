import CliffAuto.CasesLarge.C1111O5bCodeMul
import CliffAuto.CasesLarge.C1111O5bGenerators

/-!
# Exact signed actions of the sixteen oddball-order basis rows

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438), each lattice-basis row of `𝒪_{5,!}` is already a proved
Clifford unit. This file supplies a finite table of their signed actions
on the five Clifford-vector basis elements and checks the table in Lean.
The table does not yet certify that these units generate all 960 codes.
-/

namespace CliffAuto.CasesLarge.C1111O5bRowAction

open CliffCases CliffAuto.CasesO5.NotInvariant
open CliffAuto.CasesLarge.C1111O5bGenerators (row)

/-- Image basis index for each of the sixteen row units. -/
def rowTarget : Fin 16 → Fin 5 → Fin 5 := ![
  ![4, 0, 1, 2, 3],
  ![0, 1, 4, 2, 3],
  ![0, 4, 2, 1, 3],
  ![4, 1, 2, 0, 3],
  ![0, 4, 1, 3, 2],
  ![4, 1, 0, 3, 2],
  ![4, 0, 2, 3, 1],
  ![0, 1, 2, 3, 4],
  ![0, 3, 1, 2, 4],
  ![3, 1, 0, 2, 4],
  ![3, 0, 2, 1, 4],
  ![0, 1, 2, 3, 4],
  ![2, 0, 1, 3, 4],
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 3, 4]]

/-- Positive-sign bits for each row action. -/
def rowPositive : Fin 16 → Fin 5 → Bool := ![
  ![true, false, false, false, false],
  ![false, false, true, false, false],
  ![false, false, false, true, false],
  ![true, false, false, false, false],
  ![false, false, false, false, true],
  ![true, false, true, false, true],
  ![true, false, false, false, false],
  ![false, false, false, false, true],
  ![false, true, false, false, false],
  ![false, false, true, false, false],
  ![false, false, false, true, false],
  ![false, false, false, true, false],
  ![true, false, false, false, false],
  ![false, false, true, false, false],
  ![false, true, false, false, false],
  ![true, false, false, false, false]]

/-- The eighty row-basis action equations, checked by exact rational
Clifford-algebra computation. -/
theorem row_action : ∀ i : Fin 16, ∀ k : Fin 5,
    row i * E k * Cl.rev (row i) =
      (if rowPositive i k then (1 : ℚ) else -1) • E (rowTarget i k) := by
  decide +kernel

#print axioms CliffAuto.CasesLarge.C1111O5bRowAction.row_action

end CliffAuto.CasesLarge.C1111O5bRowAction
