import CliffAuto.Domains.QaEquivariant
import CliffAuto.Domains.L4673
import CliffAuto.Orders.ClosedUnderConj

/-!
# The three Clifford-adjoint encodings

The fixed auto-tex defines the Clifford adjoint as conjugate transpose at
L2890–2893 and repeats the same definition at L4459–4460. The Lean modules
for the closure lemma, Hermitian-form equivariance, and the Hermitian action
introduced three local names for this operation. The identities below make
their agreement explicit. `Clifford.cliffordAdj` is the two-by-two adjugate,
a different operation, and is not identified with the adjoint here.
-/

namespace CliffAuto.Domains.CliffordAdjointBridge

open CliffAuto.Clifford

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- The adjoint in `lem:qa-is-g-equivariant` is the conjugate transpose of
the manuscript's definition at auto-tex L2891–2892 and L4459–4460. -/
theorem qa_eq_closed {m n : Type*} (A : Matrix m n (Clf q)) :
    CliffAuto.Domains.QaEquivariant.cliffordAdjoint q A =
      CliffAuto.Orders.ClosedUnderConj.cliffordAdjoint q A := by
  ext i j
  rfl

/-- The adjoint used for the Hermitian action is the same conjugate
transpose, specialized to two-by-two matrices (auto-tex L4459–4460). -/
theorem l4673_eq_closed (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    CliffAuto.Domains.L4673.dagger q A =
      CliffAuto.Orders.ClosedUnderConj.cliffordAdjoint q A := by
  ext i j
  rfl

#print axioms qa_eq_closed
#print axioms l4673_eq_closed

end CliffAuto.Domains.CliffordAdjointBridge
