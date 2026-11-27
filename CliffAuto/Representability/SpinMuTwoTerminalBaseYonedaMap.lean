import CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaGroup

/-!
# Naturality in a relative group scheme after forgetting the terminal base

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
group-valued terminal-base Yoneda comparison respects a morphism of
relative group schemes. This is used for the scalar subgroup map.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaMap

open SpinMuTwoTerminalBaseYonedaGroup

private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- The group-valued Yoneda comparison through the terminal-base
equivalence is natural in the relative group scheme. -/
theorem terminalBaseYonedaGroupIso_natural
    {G H : Grp (Over (Spec (CommRingCat.of ℤ))) } (f : G ⟶ H) :
    (yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).map f ≫
        (terminalBaseYonedaGroupIso H).hom =
      (terminalBaseYonedaGroupIso G).hom ≫
        Functor.whiskerLeft E.functor.op
          ((yonedaGrp (C := Scheme)).map (E.functor.mapGrp.map f)) := by
  ext T x
  exact Functor.map_comp E.functor x f.hom.hom

#print axioms CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaMap.terminalBaseYonedaGroupIso_natural

end CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaMap
