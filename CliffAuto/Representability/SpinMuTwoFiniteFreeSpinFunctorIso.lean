import CliffAuto.Representability.SpinMuTwoFiniteFreeSpinNaturality

/-!
# Natural Spin group comparison for a finite-free form

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a chosen basis
identifies the Spin group functor of a finite-free integral form with
the already represented integral matrix-form Spin group functor.
The isomorphism preserves the scalar μ₂ inclusion on each ring.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeSpinFunctorIso

open CategoryTheory CliffAuto.Clifford Module
open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeSpinEquiv
open SpinMuTwoFiniteFreeSpinNaturality

universe u

variable {m : ℕ} {W : Type u} [AddCommGroup W] [Module ℤ W]

/-- The chosen-basis Spin comparisons form an isomorphism of group
functors on commutative rings. -/
noncomputable def spinFunctorIso (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap) :
    (finiteFreeFamily b q M hM).spinFunctor ≅ (CFq M).spinFunctor :=
  NatIso.ofComponents (fun R => (spinEquiv b q M hM R).toGrpIso) (by
    intro R S f
    apply GrpCat.hom_ext
    ext x : 1
    exact spinEquiv_natural b q M hM f.hom x)

/-- The functor isomorphism carries every scalar μ₂ point to the
corresponding scalar point of the matrix-model Spin group. -/
theorem spinFunctorIso_muTwo (b : Basis (Fin m) ℤ W)
    (q : QuadraticForm ℤ W) (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type u) [CommRing R] (ζ : rootsOfUnity 2 R) :
    ((spinFunctorIso b q M hM).hom.app (CommRingCat.of R))
        ((finiteFreeFamily b q M hM).muTwo R ζ) =
      (CFq M).muTwo R ζ := by
  exact spinEquiv_muTwo b q M hM R ζ

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinFunctorIso.spinFunctorIso
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeSpinFunctorIso.spinFunctorIso_muTwo

end CliffAuto.Representability.SpinMuTwoFiniteFreeSpinFunctorIso
