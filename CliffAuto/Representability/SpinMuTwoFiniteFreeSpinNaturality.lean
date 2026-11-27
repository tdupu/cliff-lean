import CliffAuto.Representability.SpinMuTwoFiniteFreeSpinEquiv

/-!
# Naturality of the finite-free Spin comparison

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen-basis
Clifford isomorphisms commute with every map of commutative base rings.
Consequently the pointwise Spin group isomorphisms form a natural
comparison. This is still an affine point-functor statement; the
represented quotient and big fppf site remain separate obligations.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeSpinNaturality

open CliffAuto.Clifford CliffordAlgebra Module
open SpinMuTwoFiniteFreeBaseChange SpinMuTwoFiniteFreeBaseChangeSpin
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinEquiv
open SpinMuTwoFiniteFreeNaturality

universe u

variable {m : ℕ} {W : Type u} [AddCommGroup W] [Module ℤ W]

/-- The chosen-basis Clifford isomorphism commutes with change of
commutative base ring. -/
theorem baseChangedCliffordIso_natural
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : CliffordAlgebra (-(baseChangedForm b q R))) :
    baseChangedCliffordIso b q M hM S
        ((finiteFreeFamily b q M hM).Fm f x) =
      (CFq M).Fm f (baseChangedCliffordIso b q M hM R x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [(finiteFreeFamily b q M hM).Fm_algebraMap f r,
        baseChangedCliffordIso_scalar, baseChangedCliffordIso_scalar,
        (CFq M).Fm_algebraMap]
  | ι v =>
      rw [(finiteFreeFamily b q M hM).Fm_ι f v,
        baseChangedCliffordIso_ι, baseChangedCliffordIso_ι,
        (CFq M).Fm_ι]
      exact congrArg (ι (-(qR M S))) (baseChangedMap_coords b f v)
  | mul a c ha hc =>
      simp only [map_mul, ha, hc]
  | add a c ha hc =>
      simp only [map_add, ha, hc]

/-- The finite-free Spin equivalence commutes with every ring map. -/
theorem spinEquiv_natural
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : (finiteFreeFamily b q M hM).spinSub R) :
    spinEquiv b q M hM S ((finiteFreeFamily b q M hM).spinMap f x) =
      (CFq M).spinMap f (spinEquiv b q M hM R x) := by
  apply Subtype.ext
  exact baseChangedCliffordIso_natural b q M hM f x

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinNaturality.baseChangedCliffordIso_natural
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinNaturality.spinEquiv_natural

end CliffAuto.Representability.SpinMuTwoFiniteFreeSpinNaturality
