import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentral
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Basic

/-!
# Central and normal scalar Hopf ideal

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this checks
centrality and normality of the classified scalar ideal for every integral
matrix form `CFq M`. The chosen Hopf coordinates are abstract;
the quotient and basis-free transfer are still open.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints

open SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal SpinMuTwoGeneralHopfIdealPoints
open SpinMuTwoGeneralHopfIdealCentral SpinMuTwoGeneralRelative SpinMuTwoGeneralRelativeCentral
open SpinMuTwoHopfPresentation

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The scalar Hopf map lands in the centre on every affine test algebra. -/
theorem scalarHopfQ_point_commutes (A : CommAlgCat.{0} ℤ)
    (ζ : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A)
    (x : TauCeti.HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A) :
    Commute (((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)).app A) ζ) x := by
  let T := (Spec (CommRingCat.of (A : Type))).asOver (Spec (CommRingCat.of ℤ))
  let eS : TauCeti.HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A ≃*
      (T ⟶ (F.obj (spinHopfObjQ M)).X) := AlgebraicGeometry.Spec.mapMulEquiv
  let eM : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A ≃*
      (T ⟶ (F.obj muTwoHopfObj).X) := AlgebraicGeometry.Spec.mapMulEquiv
  let ψ := TauCeti.GroupScheme.pointMap (spinHopfIsoQ M).hom T
  let y : TauCeti.HopfAlgebra.points (R := ℤ) (H := (spinHopfObjQ M).unop) A :=
    ((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)).app A) ζ
  have hmap : ψ (eS y) =
      (eM ζ ≫ muTwoHopfIso.hom.hom.hom) ≫ (scalarRelativeQ M).hom.hom := by
    change (eS y) ≫ (spinHopfIsoQ M).hom.hom.hom = _
    rw [show eS y = eM ζ ≫ (F.map (scalarHopfQ M).op).hom.hom from
      scalarHopfQ_point_map M A ζ]
    rw [scalarHopfQ_hopfSpec_map]
    have hcancel := congrArg
      (fun f : spinRelativeQ M ⟶ spinRelativeQ M => f.hom.hom)
      (Iso.inv_hom_id (spinHopfIsoQ M))
    simp only [Grp.comp_hom_hom, Grp.id_hom_hom] at hcancel
    simp only [Grp.comp_hom_hom, Category.assoc, hcancel, Category.comp_id]
  have hrel := scalarRelativeQ_central M T
    (eM ζ ≫ muTwoHopfIso.hom.hom.hom) (ψ (eS x))
  have hcomm : Commute (ψ (eS y)) (ψ (eS x)) := by
    rw [hmap]
    exact hrel
  have hinj : Function.Injective ψ :=
    TauCeti.GroupScheme.pointMap_injective_of_mono (spinHopfIsoQ M).hom T
  change Commute y x
  rw [commute_iff_eq] at hcomm ⊢
  apply eS.injective
  apply hinj
  simpa only [map_mul] using hcomm

/-- Every point in the image of the scalar Hopf map remains central after
arbitrary extension of its value algebra. -/
theorem scalarHopfQ_isCentralPoint (A : CommAlgCat.{0} ℤ)
    (ζ : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A) :
    TauCeti.HopfAlgebra.IsCentralPoint
      (((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopfQ M)).app A) ζ) := by
  change TauCeti.HopfAlgebra.IsCentralPoint
    (TauCeti.AlgHom.mapDomain (scalarHopfQ M).hom ζ)
  rw [TauCeti.HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  have hc := scalarHopfQ_point_commutes M (CommAlgCat.of ℤ B)
    (AlgHom.mapValue φ ζ) h
  change Commute
    (TauCeti.AlgHom.mapDomain (scalarHopfQ M).hom
      (AlgHom.mapValue φ ζ)) h at hc
  have hnat := DFunLike.congr_fun
    (TauCeti.AlgHom.mapValue_mapDomain (scalarHopfQ M).hom φ) ζ
  have hnat' : TauCeti.AlgHom.mapDomain (scalarHopfQ M).hom
      (AlgHom.mapValue φ ζ) =
      AlgHom.mapValue φ (TauCeti.AlgHom.mapDomain (scalarHopfQ M).hom ζ) := by
    simpa only [MonoidHom.comp_apply] using hnat
  rw [← hnat']
  exact hc

/-- The classified scalar Hopf ideal is central for the matrix-form Spin
group scheme over `Spec ℤ`. This is a partial prerequisite for
`thm:short-exact-sequence` (auto-tex L3594–L3614). -/
theorem scalarIdealQ_isCentral : (scalarIdealQ M).IsCentral := by
  rw [TauCeti.CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
  intro A g hg
  rw [scalarIdealQ_points_eq_range] at hg
  obtain ⟨ζ, rfl⟩ := hg
  exact scalarHopfQ_isCentralPoint M A ζ

/-- Centrality implies normality of the classified scalar Hopf ideal. -/
theorem scalarIdealQ_isNormal : (scalarIdealQ M).IsNormal :=
  (scalarIdealQ_isCentral M).isNormal

#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints.scalarHopfQ_point_commutes
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints.scalarHopfQ_isCentralPoint
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints.scalarIdealQ_isCentral
#print axioms CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints.scalarIdealQ_isNormal

end CliffAuto.Representability.SpinMuTwoGeneralHopfIdealCentralPoints
