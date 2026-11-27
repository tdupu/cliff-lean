import CliffAuto.Representability.GroupSchemes

/-!
# Evaluating an affine representability equivalence

Supporting bridge for `thm:short-exact-sequence` (auto-tex L3594–L3614).
The representing point of `f : X → Spec A` is the ring map obtained from
global sections, followed by the chosen co-Yoneda equivalence.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace CliffAuto.Representability.SpecRepresentableByEval

/-- Evaluate `specRepresentableBy` through the global-sections map of a
scheme morphism into an affine scheme. -/
theorem specRepresentableBy_homEquiv_apply
    (A : CommRingCat) (G : CommRingCat ⥤ Type)
    (e : coyoneda.obj (op A) ≅ G)
    (X : Scheme) (f : X ⟶ Spec A) :
    (specRepresentableBy A G e).homEquiv f =
      e.hom.app (Scheme.Γ.obj (op X))
        ((Scheme.ΓSpecIso A).inv ≫ f.appTop) := by
  rfl

#print axioms CliffAuto.Representability.SpecRepresentableByEval.specRepresentableBy_homEquiv_apply

end CliffAuto.Representability.SpecRepresentableByEval
