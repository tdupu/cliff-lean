import CliffAuto.Representability.SpinMuTwoFiniteFreeNaturality

/-!
# The Clifford family of an arbitrary finite-free integral form

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a quadratic form
`q` on a finite-rank free integral module `W` has a natural family of
base changes `R ⊗[ℤ] W`. A chosen basis and an integral matrix describing
`q` give the basis, forms, and semilinear maps required by `CliffFamily`.
The resulting family uses the manuscript's sign convention: its Clifford
algebra is `CliffordAlgebra (-(q_R))`.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeFamily

open CliffAuto.Clifford Module TensorProduct
open SpinMuTwoFiniteFreeBaseChange SpinMuTwoFiniteFreeNaturality

universe u

variable {m : ℕ} {W : Type u} [AddCommGroup W] [Module ℤ W]

/-- A finite-free integral quadratic form, with a chosen basis and matrix
presentation, forms a `CliffFamily` over all commutative rings. -/
@[reducible] noncomputable def finiteFreeFamily (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) : CliffFamily.{u} where
  n := m
  V R _ := R ⊗[ℤ] W
  instACG R _ := inferInstance
  instMod R _ := inferInstance
  Q R _ := -(baseChangedForm b q R)
  b R _ := b.baseChange R
  g f := baseChangedMap b f
  hg f v := by
    simpa only [neg_apply, map_neg] using
      congrArg Neg.neg (baseChangedMap_form b q M hM f v)
  hb f i := baseChangedMap_basis b f i

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeFamily.finiteFreeFamily

end CliffAuto.Representability.SpinMuTwoFiniteFreeFamily
