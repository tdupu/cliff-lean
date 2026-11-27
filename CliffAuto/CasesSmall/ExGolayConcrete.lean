import CliffAuto.CasesSmall.ExGolayOrder
import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

/-!
# Concrete extended Golay code facts for `ex:golay-order`

The manuscript's example at auto-tex lines 3322–3331 uses the extended binary
Golay code of parameters `[24,12,8]`, its double evenness, and maximality among
doubly even codes. The code is the explicit systematic code from Tau Ceti's
`InformationTheory/Coding/Binary/Golay/Basic.lean`.

This module does not identify the associated lattice with the `24A₁` Niemeier
lattice, define the Leech lattice, or settle whether the generated Clifford
ring is an order. Those parts of the example remain outside these theorems.
-/

namespace CliffAuto.CasesSmall.ExGolayConcrete

open TauCeti.BinaryGolay
open CliffAuto.Orders.EuclideanOrders (LambdaC)

/-- The concrete code has dimension 12, minimum distance 8, and weights
divisible by 4; its length 24 is encoded by `Fin 24`. -/
theorem golay_parameters :
    Module.finrank (ZMod 2) code = 12 ∧
    Set.hammingMinDist (code : Set (Fin 24 → ZMod 2)) = 8 ∧
    TauCeti.BinaryCode.IsDoublyEven code := by
  exact ⟨finrank_code, hammingMinDist_code, isDoublyEven_code⟩

/-- The extended Golay code is maximal among doubly even length-24 binary
linear codes: a doubly even code containing it must equal it. -/
theorem golay_maximal_doubly_even
    (C : Submodule (ZMod 2) (Fin 24 → ZMod 2))
    (hC : TauCeti.BinaryCode.IsDoublyEven C) (h : code ≤ C) : C = code := by
  have horth : C ≤ C.euclideanDual :=
    (Submodule.isSelfOrthogonal_iff_le).mp hC.isSelfOrthogonal
  have hback : C.euclideanDual ≤ code.euclideanDual :=
    Submodule.euclideanDual_antitone h
  apply le_antisymm
  · simpa only [euclideanDual_code] using horth.trans hback
  · exact h

/-- The unscaled Construction A lattice of this concrete Golay code contains
a vector of squared norm four. This is the coordinate root used in the
manuscript's distinction from the rootless Leech lattice. -/
theorem golay_lattice_has_norm_four :
    ∃ c ∈ LambdaC code, (∑ j : Fin 24, (c j) ^ 2) = 4 :=
  ExGolayOrder.exists_norm_four code

#print axioms golay_parameters
#print axioms golay_maximal_doubly_even
#print axioms golay_lattice_has_norm_four

end CliffAuto.CasesSmall.ExGolayConcrete
