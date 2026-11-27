import CliffAuto.Representability.SpinMuTwoPointCompare

/-!
# The unlifted μ₂ group scheme

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the checked natural
point equivalence gives a group-object structure on the spectrum of the
unlifted μ₂ coordinate ring. Identifying the scalar coordinate map as a
group-object morphism is the next obligation.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpinMuTwoGroupScheme

open SpinMuTwoCoord SpinMuTwoPointNat SpinMuTwoPointIso

/-- The natural isomorphism from μ₂ coordinate points to roots of unity. -/
noncomputable def rootPointIso :
    coyoneda.obj (op (CommRingCat.of MuTwoCoord)) ≅
      SpinMuTwoFunctor.rootsFunctor ⋙ forget GrpCat := by
  letI : IsIso rootPointNat := rootPointNat_isIso
  exact (asIso rootPointNat).symm

/-- The group-object structure on the unlifted μ₂ spectrum represented by
its roots-of-unity functor. -/
@[instance_reducible]
noncomputable def muTwoGroupScheme : GrpObj (Spec (CommRingCat.of MuTwoCoord)) :=
  specGrpObj _ _ rootPointIso

#print axioms CliffAuto.Representability.SpinMuTwoGroupScheme.rootPointIso
#print axioms CliffAuto.Representability.SpinMuTwoGroupScheme.muTwoGroupScheme

end CliffAuto.Representability.SpinMuTwoGroupScheme
