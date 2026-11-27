import CliffAuto.Representability.SpinMuTwoFiniteFreeFamily
import CliffAuto.Representability.SpinSequence

/-!
# Spin and scalar group points for the finite-free model

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen-basis
Clifford-algebra isomorphism identifies the Spin group of an arbitrary
finite-free integral form with the Spin group of its matrix model over
every commutative ring. The group isomorphism fixes the scalar `μ₂`
points. Naturality of these group isomorphisms and the represented
quotient group-scheme comparison remain to be checked.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeSpinEquiv

open CliffAuto.Clifford Module
open SpinMuTwoFiniteFreeBaseChangeSpin SpinMuTwoFiniteFreeFamily

universe u

variable {m : ℕ} {W : Type u} [AddCommGroup W] [Module ℤ W]

/-- The Spin groups of a finite-free form and its chosen matrix model
are isomorphic over each commutative ring. -/
@[reducible] noncomputable def spinEquiv (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type u) [CommRing R] :
    (finiteFreeFamily b q M hM).spinSub R ≃* (CFq M).spinSub R := by
  let e := baseChangedCliffordIso b q M hM R
  exact {
    toFun := fun x => ⟨e x,
      (baseChangedSpin_mem_iff b q M hM R x).1 x.property⟩
    invFun := fun y => ⟨e.symm y, by
      apply (baseChangedSpin_mem_iff b q M hM R (e.symm y)).2
      have hy : e (e.symm (y : CliffordAlgebra (-(qR M R)))) ∈
          glgSpin (-(qR M R)) := by
        rw [e.apply_symm_apply]
        exact y.property
      exact hy⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
    map_mul' := fun x y => by
      apply Subtype.ext
      change e ((x : CliffordAlgebra (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R))) * y) =
        e (x : CliffordAlgebra (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R))) * e y
      exact map_mul e _ _ }

/-- The Spin comparison sends each scalar root of unity to the same
scalar root in the matrix-form Spin group. -/
theorem spinEquiv_muTwo (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type u) [CommRing R] (ζ : rootsOfUnity 2 R) :
    spinEquiv b q M hM R ((finiteFreeFamily b q M hM).muTwo R ζ) =
      (CFq M).muTwo R ζ := by
  apply Subtype.ext
  change baseChangedCliffordIso b q M hM R
      (algebraMap R _ ((ζ : Rˣ) : R)) =
    algebraMap R _ ((ζ : Rˣ) : R)
  exact baseChangedCliffordIso_scalar b q M hM R _

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinEquiv.spinEquiv
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinEquiv.spinEquiv_muTwo

end CliffAuto.Representability.SpinMuTwoFiniteFreeSpinEquiv
