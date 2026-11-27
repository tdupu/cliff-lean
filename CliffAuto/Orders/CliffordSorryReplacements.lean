import CliffAuto.Orders.Units
import CliffAuto.Orders.MaxAlgo
import CliffAuto.Orders.OrderToCode
import CliffAuto.Orders.CoveringRadius

/-!
# Sorry-free replacements for ported order claims

These declarations reassemble the separately checked proofs that supersede five
of the six remaining `sorry` declarations in `Orders.Clifford`.  The old file
is retained as a historical port and is not counted as proved.  The sixth
declaration, on covering radius, is represented by the source-aligned theorem
`CoveringRadius.small_covering_radius_euclidean`; its original rational-point
statement has a different hypothesis and is not silently identified with it.
-/

namespace CliffAuto.Orders.CliffordSorryReplacements

open CliffAuto.Orders.Clifford

variable {k : ℕ}

/-- `lem:units-norm-1` (auto-tex L2785–2794). Divergences inherited from
`Units.cliffordUnits_norm_eq_one'`: `d_j > 0` is explicit, the weights are
rational, `O^×` is the intersection of order units with the Clifford group,
and the conclusion states reduced norm one. -/
theorem cliffordUnits_norm_eq_one {d : Fin k → ℚ} (hd : ∀ j, 0 < d j)
    {O : Subring (Clf d)} (hO : IsOrder O) {x : Clf d}
    (hx : x ∈ cliffordUnits O) : x * bar x = 1 :=
  Units.cliffordUnits_norm_eq_one' hd hO hx

/-- `prop:units-finite` (auto-tex L2805–2818). The positive integer weights
of the manuscript are broadened to positive rational weights. -/
theorem cliffordUnits_finite {d : Fin k → ℚ} (hd : ∀ j, 0 < d j)
    {O : Subring (Clf d)} (hO : IsOrder O) : (cliffordUnits O).Finite :=
  Units.cliffordUnits_finite' hd hO

/-- The integral Clifford order appearing before `thm:maximal-orders-algo`
(auto-tex L2555–2557) is an order. The nonzero-weight hypothesis is unused
for this half of the algorithmic claim. -/
theorem cliffordOrder_isOrder (d : Fin k → ℤ) (hd : ∀ j, d j ≠ 0) :
    IsOrder (cliffordOrder (fun j => (d j : ℚ))) :=
  MaxAlgo.cliffordOrder_isOrder d hd

/-- The Clifford order's trace discriminant is nonzero under the nonzero-weight
hypothesis used for `thm:maximal-orders-algo` (auto-tex L2555–2557). -/
theorem cliffordOrder_disc_ne_zero (d : Fin k → ℤ) (hd : ∀ j, d j ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (b : Module.Basis κ ℤ (cliffordOrder (fun j => (d j : ℚ)))),
      disc (fun i => (b i : Clf (fun j => (d j : ℚ)))) ≠ 0 :=
  MaxAlgo.cliffordOrder_disc_ne_zero d hd

/-- The mathematical finiteness core of `thm:maximal-orders-algo`
(auto-tex L2555–2565): the Clifford order is an order, is contained in a
maximal order, and has finitely many maximal overorders. Divergence: the
manuscript asserts an executable algorithm, which this proposition does not
formalize. The ported proof depends on two sorry-backed auxiliary facts;
this replacement uses their independently checked proofs above. -/
theorem maximal_orders_algo (d : Fin k → ℤ) (hd : ∀ j, d j ≠ 0) :
    IsOrder (cliffordOrder (fun j => (d j : ℚ))) ∧
      (∃ M, IsMaximalOrder M ∧ cliffordOrder (fun j => (d j : ℚ)) ≤ M) ∧
      {M | IsMaximalOrder M ∧ cliffordOrder (fun j => (d j : ℚ)) ≤ M}.Finite := by
  obtain ⟨κ, _, _, b, hb⟩ := cliffordOrder_disc_ne_zero d hd
  have hO := cliffordOrder_isOrder d hd
  exact ⟨hO, exists_maximal_and_finite hO b hb _ hO⟩

/-- The code-existence and vector-lattice equality clause of
`lem:order-to-code` (auto-tex L3251–3262). The stronger source theorem also
records a half-integral coordinate expression and a closure description. -/
theorem order_to_code {O : Subring (Clf (fun _ : Fin k => (1 : ℚ)))}
    (hO : IsOrder O) (hgen : ∀ j, gen _ j ∈ O) :
    ∃ C : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2),
      (∀ c ∈ C, 4 ∣ weight c) ∧
      vecO O = {v | ∃ c : Fin (k + 1) → ℤ,
        (fun j => (c j : ZMod 2)) ∈ C ∧
        v = (1 / 2 : ℚ) • ∑ j, (c j : ℚ) • basisVec _ j} := by
  obtain ⟨C, hC, hvec, -, -⟩ := OrderToCode.order_to_code_full hO hgen
  exact ⟨C, hC, hvec⟩

#print axioms cliffordUnits_norm_eq_one
#print axioms cliffordUnits_finite
#print axioms cliffordOrder_isOrder
#print axioms cliffordOrder_disc_ne_zero
#print axioms maximal_orders_algo
#print axioms order_to_code

end CliffAuto.Orders.CliffordSorryReplacements
