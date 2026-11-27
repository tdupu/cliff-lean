import CliffAuto.Orders.Clifford
import CliffAuto.Clifford.NormsOverQ

/-!
# Identifying two rational weighted Clifford-algebra models

The manuscript's sign convention is `v² = -q(v)` (`defn:CliffordAlgebra`,
auto-tex L1036–1045). `Orders.Clifford.Clf d` uses Mathlib's Clifford
algebra for the quadratic form with weights `-d`; `Clifford.Clf
(wSumSq d)` uses Mathlib's Clifford algebra for `-(wSumSq d)`. The two
forms are equal, so their Clifford algebras have a canonical algebra
equivalence. This bridge does not yet identify the associated Clifford
vector, monoid, group, or order-unit predicates.
-/

namespace CliffAuto.Orders.CliffordModelBridge

open CliffAuto.Clifford

variable {n : ℕ} (d : Fin n → ℚ)

/-- The two quadratic forms encoding `(-d₁, …, -dₙ / ℚ)` agree.
The sign follows `defn:CliffordAlgebra` (auto-tex L1036–1045). -/
theorem mathlibForm_eq_neg_wSumSq :
    CliffAuto.Orders.Clifford.mathlibForm d = -(wSumSq d) := by
  ext v
  simp [CliffAuto.Orders.Clifford.mathlibForm, wSumSq,
    QuadraticMap.weightedSumSquares_apply, Finset.sum_neg_distrib]

private def algEquivOfFormEq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {Q Q' : QuadraticForm ℚ V} (h : Q = Q') :
    CliffordAlgebra Q ≃ₐ[ℚ] CliffordAlgebra Q' := by
  cases h
  exact AlgEquiv.refl

private theorem algEquivOfFormEq_ι {V : Type*} [AddCommGroup V] [Module ℚ V]
    {Q Q' : QuadraticForm ℚ V} (h : Q = Q') (v : V) :
    algEquivOfFormEq h (CliffordAlgebra.ι Q v) = CliffordAlgebra.ι Q' v := by
  cases h
  rfl

/-- Canonical algebra equivalence of the two presentations of the
manuscript's rational weighted Clifford algebra (`defn:CliffordAlgebra`,
auto-tex L1036–1045). -/
noncomputable def clfEquiv :
    CliffAuto.Orders.Clifford.Clf d ≃ₐ[ℚ] Clf (wSumSq d) := by
  exact algEquivOfFormEq (mathlibForm_eq_neg_wSumSq d)

/-- The form-equality equivalence fixes the generating vectors, as required by
`defn:CliffordAlgebra` (auto-tex L1036–1045). -/
theorem clfEquiv_ι (v : Fin n → ℚ) :
    clfEquiv d (CliffordAlgebra.ι _ v) = CliffordAlgebra.ι _ v :=
  algEquivOfFormEq_ι (mathlibForm_eq_neg_wSumSq d) v

#print axioms mathlibForm_eq_neg_wSumSq
#print axioms clfEquiv
#print axioms clfEquiv_ι

end CliffAuto.Orders.CliffordModelBridge
