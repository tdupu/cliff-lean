import CliffAuto.Orders.Units

/-!
# The two Clifford-unit predicates

At auto-tex L1315 (`defn:CliffordGroup`), the Clifford units of an order are
`S^× = U(S) ∩ Clf(W,q)^×`. `Units.units` records order units with scalar norm,
whereas `Units.cliffordUnits` additionally requires Clifford-group membership.
The equality below records the exact relationship in the rational weighted
sum-of-squares model. The Clifford-group condition is essential: scalar norm
alone does not supply preservation of `Vec`.
-/

namespace CliffAuto.Orders.UnitsBridge

open CliffAuto.Clifford CliffAuto.Orders.Units

variable {n : ℕ} (d : Fin n → ℚ)

/-- The paper's Clifford units (`defn:CliffordGroup`, auto-tex L1315) are
precisely the abstract scalar-norm order units that also lie in the
Clifford group. -/
theorem cliffordUnits_eq_units_inter_group
    (O : Subring (Clf (wSumSq d))) :
    cliffordUnits d O =
      units (bar (wSumSq d)) O ∩
        (cliffordGroup (wSumSq d) : Set (Clf (wSumSq d))) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxO, hxUnit, hxGroup⟩
    exact ⟨mem_units_of_cliffordUnits d ⟨hxO, hxUnit, hxGroup⟩, hxGroup⟩
  · rintro ⟨⟨hxO, hxUnit, _⟩, hxGroup⟩
    exact ⟨hxO, hxUnit, hxGroup⟩

#print axioms cliffordUnits_eq_units_inter_group

end CliffAuto.Orders.UnitsBridge
