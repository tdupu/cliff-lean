import CliffAuto.Representability.SpinMuTwoFiniteFreeModel
import CliffAuto.Representability.SpinPerpStandard

/-!
# Spin membership for a finite-free integral form and its matrix model

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a chosen basis
identifies an arbitrary finite-free integral form with a matrix form. The
Clifford-algebra equivalence preserves the intrinsic `glgSpin` predicate.
This compares Spin elements over `ℤ`; it is not yet a natural comparison over
all commutative `ℤ`-algebras or a comparison of the quotient group schemes.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeSpin

open CliffAuto.Clifford Module

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

/-- After choosing a basis, Spin membership on a finite-free form agrees
with Spin membership on a corresponding integral matrix form. -/
theorem exists_matrix_spin_membership (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    ∃ M : Matrix (Fin m) (Fin m) ℤ,
      ∃ e : (-q).IsometryEquiv (-(qR M ℤ)),
        ∀ a : CliffordAlgebra (-q),
          a ∈ glgSpin (-q) ↔
            CliffordAlgebra.equivOfIsometry e a ∈ glgSpin (-(qR M ℤ)) := by
  obtain ⟨M, ⟨e⟩⟩ := SpinMuTwoFiniteFreeModel.exists_matrix_isometry b q
  let eNeg : (-q).IsometryEquiv (-(qR M ℤ)) :=
    { e.toLinearEquiv with
      map_app' := fun x => by
        simp only [neg_apply]
        exact congrArg Neg.neg (e.map_app x) }
  refine ⟨M, eNeg, ?_⟩
  intro a
  exact (SpinTransport.mem_glgSpin_equiv_iff eNeg a).symm

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpin.exists_matrix_spin_membership

end CliffAuto.Representability.SpinMuTwoFiniteFreeSpin
