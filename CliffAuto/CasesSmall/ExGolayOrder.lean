import CliffAuto.Orders.EuclideanOrders

/-!
# A root in every Construction A lattice of length 24

The target is `ex:golay-order` at auto-tex lines 3322–3331. This file addresses
only the elementary reason its Construction A lattice cannot be the rootless
Leech lattice: the inverse image of *any* binary code contains `2ℤ²⁴`, and
therefore contains the vectors `±2eᵢ` of squared norm `4`. After scaling by
`1/√2`, these have squared norm `2`.

This does not define the extended Golay code, prove its `[24,12,8]` parameters,
identify a Niemeier lattice, or settle whether the generated ring is an order.
-/

namespace CliffAuto.CasesSmall.ExGolayOrder

open CliffAuto.Orders.EuclideanOrders (LambdaC)

/-- The vector `2eᵢ ∈ ℤ²⁴`. -/
def coordinateRoot (i : Fin 24) : Fin 24 → ℤ :=
  fun j => if j = i then 2 else 0

/-- `2eᵢ` belongs to `Λ_C` for every binary code `C` of length `24`. -/
theorem coordinateRoot_mem (C : Submodule (ZMod 2) (Fin 24 → ZMod 2))
    (i : Fin 24) : coordinateRoot i ∈ LambdaC C := by
  change (fun j => ((coordinateRoot i j : ℤ) : ZMod 2)) ∈ C
  have hz : (fun j => ((coordinateRoot i j : ℤ) : ZMod 2)) = 0 := by
    funext j
    by_cases h : j = i <;> simp [coordinateRoot, h] <;> decide
  rw [hz]
  exact C.zero_mem

/-- The integer squared norm of `2eᵢ` is `4`. -/
theorem coordinateRoot_sqnorm (i : Fin 24) :
    (∑ j : Fin 24, (coordinateRoot i j) ^ 2) = 4 := by
  simp [coordinateRoot]

/-- Every length-24 Construction A lattice contains a vector of squared norm `4`.
For the Golay code this supplies the root used to rule out the Leech lattice,
once the latter's rootlessness and the scaling convention are represented. -/
theorem exists_norm_four (C : Submodule (ZMod 2) (Fin 24 → ZMod 2)) :
    ∃ c ∈ LambdaC C, (∑ j : Fin 24, (c j) ^ 2) = 4 := by
  exact ⟨coordinateRoot 0, coordinateRoot_mem C 0, coordinateRoot_sqnorm 0⟩

end CliffAuto.CasesSmall.ExGolayOrder
