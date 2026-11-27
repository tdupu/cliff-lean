import CliffAuto.Representability.SpinMuTwoTerminalBasePointGroup

/-!
# Group-valued Yoneda points after forgetting the terminal base

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the group-valued
Yoneda presheaf of a group scheme over `Spec ℤ` agrees naturally with
that of its underlying absolute group scheme on the same test objects.
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaGroup

open SpinMuTwoTerminalBasePointGroup

private noncomputable abbrev E :=
  Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal

/-- The equivalence between the over category of the terminal base and
absolute schemes induces a natural isomorphism of group-valued Yoneda
presheaves. -/
noncomputable def terminalBaseYonedaGroupIso
    (G : Grp (Over (Spec (CommRingCat.of ℤ)))) :
    (yonedaGrp (C := Over (Spec (CommRingCat.of ℤ)))).obj G ≅
      E.functor.op ⋙ (yonedaGrp (C := Scheme)).obj (E.functor.mapGrp.obj G) :=
  NatIso.ofComponents
    (fun T => (terminalBasePointMulEquiv G T.unop).toGrpIso)
    (by
      intro T U f
      apply GrpCat.hom_ext
      ext x
      exact Functor.map_comp E.functor f.unop x)

#print axioms CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaGroup.terminalBaseYonedaGroupIso

end CliffAuto.Representability.SpinMuTwoTerminalBaseYonedaGroup
