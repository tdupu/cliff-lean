import CliffAuto.Representability.SpinMuTwoGroupMap

/-! Pointwise Yoneda bridges for the scalar μ₂ group-scheme morphism in
`thm:short-exact-sequence` (auto-tex L3594–L3614). These establish the
represented map's value on each scheme point; equality with the chosen
coordinate-ring map remains separate. -/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGroupMapPoint

/-- Evaluation of group-object Yoneda's inverse on a scheme point. -/
theorem yonedaGrp_preimage_point
    (G H : Grp Scheme)
    (α : (yonedaGrp (C := Scheme)).obj G ⟶ (yonedaGrp (C := Scheme)).obj H)
    (X : Scheme) (g : X ⟶ G.X) :
    g ≫ ((yonedaGrpFullyFaithful (C := Scheme)).preimage α).hom.hom =
      (α.app (op X)).hom g := by
  have h := congrArg
    (fun β : (yonedaGrp (C := Scheme)).obj G ⟶
        (yonedaGrp (C := Scheme)).obj H => (β.app (op X)).hom g)
    ((yonedaGrpFullyFaithful (C := Scheme)).map_preimage α)
  exact h

open SpinMuTwoGroupMap SpinMuTwoFunctor SpinMuTwoGroupScheme

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar group-scheme morphism evaluates on a scheme point through
the natural scalar map after both representing isomorphisms. -/
theorem scalarGrpHom_point (X : Scheme)
    (ζ : X ⟶ Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord)) :
    (specRepresentableBy _ _ (CFQ M).spinIso).homEquiv
      (ζ ≫ (scalarGrpHom M).hom.hom) =
    ((scalarNat M).app (Scheme.Γ.obj (op X))).hom
      ((specRepresentableBy _ _ rootPointIso).homEquiv ζ) := by
  letI := muTwoGroupScheme
  letI := SpinFppfSheaf.spinQGroupScheme M
  let α : (yonedaGrp (C := Scheme)).obj muTwoGrp ⟶
      (yonedaGrp (C := Scheme)).obj (spinGrp M) :=
    (yonedaGrpObjIsoOfRepresentableBy
      (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
      (Scheme.Γ ⋙ rootsFunctor)
      (specRepresentableBy _ _ rootPointIso)).hom ≫
      Functor.whiskerLeft Scheme.Γ (scalarNat M) ≫
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
        (Scheme.Γ ⋙ (CFQ M).spinFunctor)
        (specRepresentableBy _ _ (CFQ M).spinIso)).inv
  have hmap : ζ ≫ (scalarGrpHom M).hom.hom = (α.app (op X)).hom ζ := by
    exact yonedaGrp_preimage_point muTwoGrp (spinGrp M) α X ζ
  have h1 := congrArg
    (fun f : X ⟶ Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)) =>
      (specRepresentableBy _ _ (CFQ M).spinIso).homEquiv f) hmap
  refine h1.trans ?_
  let eS := yonedaGrpObjIsoOfRepresentableBy
    (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFQ M).spinFunctor)
    (specRepresentableBy _ _ (CFQ M).spinIso)
  let eM := yonedaGrpObjIsoOfRepresentableBy
    (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
    (Scheme.Γ ⋙ rootsFunctor)
    (specRepresentableBy _ _ rootPointIso)
  change (eS.hom.app (op X)).hom
      ((eS.inv.app (op X)).hom
        (((scalarNat M).app (Scheme.Γ.obj (op X))).hom
          ((eM.hom.app (op X)).hom ζ))) =
    ((scalarNat M).app (Scheme.Γ.obj (op X))).hom
      ((eM.hom.app (op X)).hom ζ)
  exact (eS.app (op X)).inv_hom_id_apply _

#print axioms CliffAuto.Representability.SpinMuTwoGroupMapPoint.yonedaGrp_preimage_point
#print axioms CliffAuto.Representability.SpinMuTwoGroupMapPoint.scalarGrpHom_point

end CliffAuto.Representability.SpinMuTwoGroupMapPoint
