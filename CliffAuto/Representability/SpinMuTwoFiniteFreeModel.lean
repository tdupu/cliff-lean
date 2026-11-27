import CliffAuto.Representability.GroupSchemes

/-!
# A finite-free integral form has a matrix-form Clifford model

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the source allows an
arbitrary quadratic form on a finite-rank free `ℤ`-module. The generic scalar
quotient modules use the coordinate form `qR M` on `Fin m → ℤ`. A chosen basis
identifies the source form with one such coordinate form, and hence identifies
their Clifford algebras in the manuscript's convention `v² = -q(v)`.

This is a model bridge, not yet a transport of the Spin group scheme or its
scalar quotient along the isometry.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeModel

open CliffAuto.Clifford Module

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

/-- A basis identifies every finite-free integral quadratic form with a
matrix form in the coordinates used by the generic quotient construction. -/
theorem exists_matrix_isometry (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    ∃ M : Matrix (Fin m) (Fin m) ℤ,
      Nonempty (q.IsometryEquiv (qR M ℤ)) := by
  let q' : QuadraticForm ℤ (Fin m → ℤ) :=
    q.comp b.equivFun.symm.toLinearMap
  obtain ⟨M, hM⟩ := exists_matrix_qR q'
  refine ⟨M, ⟨{ toLinearEquiv := b.equivFun, map_app' := ?_ }⟩⟩
  intro x
  rw [hM]
  change q (b.equivFun.symm (b.equivFun x)) = q x
  rw [LinearEquiv.symm_apply_apply]

/-- In the manuscript's sign convention, the Clifford algebra of an arbitrary
finite-free integral form is isomorphic to that of its matrix model. -/
theorem exists_matrix_clifford_equiv (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) :
    ∃ M : Matrix (Fin m) (Fin m) ℤ,
      Nonempty (CliffordAlgebra (-q) ≃ₐ[ℤ] CliffordAlgebra (-(qR M ℤ))) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_matrix_isometry b q
  have eNeg : (-q).IsometryEquiv (-(qR M ℤ)) :=
    { e.toLinearEquiv with
      map_app' := fun x => by
        simp only [neg_apply]
        exact congrArg Neg.neg (e.map_app x) }
  exact ⟨M, ⟨CliffordAlgebra.equivOfIsometry eNeg⟩⟩

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeModel.exists_matrix_isometry
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeModel.exists_matrix_clifford_equiv

end CliffAuto.Representability.SpinMuTwoFiniteFreeModel
