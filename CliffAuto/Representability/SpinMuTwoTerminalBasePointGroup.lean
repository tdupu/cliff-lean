import CliffAuto.Representability.SpinMuTwoGeneralHopfGroupPresheaf
import CliffAuto.Representability.SpinMuTwoGeneralChosenGroupIso

/-!
# Group points after forgetting the terminal base

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a group scheme
over the terminal scheme `Spec ℤ` has the same group-valued points
before and after forgetting the base. This pointwise multiplicative
equivalence is the bridge between relative Hopf-spectrum points and
absolute matrix-form Spin points.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoTerminalBasePointGroup

private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- Forgetting the terminal base induces a multiplicative equivalence
on the points of any relative group scheme. -/
noncomputable def terminalBasePointMulEquiv
    (G : Grp (Over (Spec (CommRingCat.of ℤ))))
    (T : Over (Spec (CommRingCat.of ℤ))) :
    (T ⟶ G.X) ≃* (E.functor.obj T ⟶ (E.functor.mapGrp.obj G).X) := by
  letI : (Over.forget (Spec (CommRingCat.of ℤ))).IsEquivalence :=
    E.isEquivalence_functor
  let e := E.fullyFaithfulFunctor.homEquiv (X := T) (Y := G.X)
  exact
    { e with
      map_mul' := by
        intro x y
        exact Functor.map_mul E.functor x y }

#print axioms CliffAuto.Representability.SpinMuTwoTerminalBasePointGroup.terminalBasePointMulEquiv

end CliffAuto.Representability.SpinMuTwoTerminalBasePointGroup
