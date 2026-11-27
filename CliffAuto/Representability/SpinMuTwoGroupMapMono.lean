import CliffAuto.Representability.SpinMuTwoGroupMap
import CliffAuto.Representability.SpinMuTwoNatMono
import Mathlib.CategoryTheory.Functor.EpiMono

set_option maxHeartbeats 800000

/-! The represented scalar μ₂ map is monic as a morphism of group objects. -/

open CategoryTheory AlgebraicGeometry CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoGroupMapMono

open SpinMuTwoGroupMap SpinMuTwoNatMono

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar μ₂ inclusion is monic among the represented group schemes.
This does not identify its underlying scheme map with `Spec.map scalarCoordHom`. -/
theorem scalarGrpHom_mono : Mono (scalarGrpHom M) := by
  letI := SpinMuTwoGroupScheme.muTwoGroupScheme
  letI := SpinFppfSheaf.spinQGroupScheme M
  let α : (yonedaGrp (C := Scheme)).obj muTwoGrp ⟶
      (yonedaGrp (C := Scheme)).obj (spinGrp M) :=
    (yonedaGrpObjIsoOfRepresentableBy
      (Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord))
      (Scheme.Γ ⋙ SpinMuTwoFunctor.rootsFunctor)
      (specRepresentableBy _ _ SpinMuTwoGroupScheme.rootPointIso)).hom ≫
      Functor.whiskerLeft Scheme.Γ (SpinMuTwoFunctor.scalarNat M) ≫
      (yonedaGrpObjIsoOfRepresentableBy
        (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)))
        (Scheme.Γ ⋙ (CFQ M).spinFunctor)
        (specRepresentableBy _ _ (CFQ M).spinIso)).inv
  have hw : Mono (Functor.whiskerLeft Scheme.Γ (SpinMuTwoFunctor.scalarNat M)) := by
    have hpoint : ∀ X : Schemeᵒᵖ,
        Mono ((Functor.whiskerLeft Scheme.Γ (SpinMuTwoFunctor.scalarNat M)).app X) := by
      intro X
      change Mono ((SpinMuTwoFunctor.scalarNat M).app (Scheme.Γ.obj X))
      letI : Mono (SpinMuTwoFunctor.scalarNat M) := scalarNat_mono M
      infer_instance
    letI : ∀ X : Schemeᵒᵖ,
        Mono ((Functor.whiskerLeft Scheme.Γ (SpinMuTwoFunctor.scalarNat M)).app X) := hpoint
    exact NatTrans.mono_of_mono_app _
  have hα : Mono α := by
    dsimp [α]
    have iso_hom_mono {X Y : Schemeᵒᵖ ⥤ GrpCat} (e : X ≅ Y) : Mono e.hom := by
      refine ⟨?_⟩
      intro Z f g h
      have h' := congrArg (fun k => k ≫ e.inv) h
      simpa only [Category.assoc, e.hom_inv_id, Category.comp_id] using h'
    have iso_inv_mono {X Y : Schemeᵒᵖ ⥤ GrpCat} (e : X ≅ Y) : Mono e.inv := by
      exact iso_hom_mono e.symm
    exact mono_comp' (iso_hom_mono _) (mono_comp' hw (iso_inv_mono _))
  apply (yonedaGrp (C := Scheme)).mono_of_mono_map
  change Mono ((yonedaGrp (C := Scheme)).map
    ((yonedaGrpFullyFaithful (C := Scheme)).preimage α))
  rw [(yonedaGrpFullyFaithful (C := Scheme)).map_preimage]
  exact hα

#print axioms CliffAuto.Representability.SpinMuTwoGroupMapMono.scalarGrpHom_mono

end CliffAuto.Representability.SpinMuTwoGroupMapMono
