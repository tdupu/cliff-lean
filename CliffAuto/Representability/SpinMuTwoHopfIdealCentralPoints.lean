import CliffAuto.Representability.SpinMuTwoHopfIdealCentral
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Basic

/-!
# Central and normal scalar Hopf ideal

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this checks
centrality and normality of the classified scalar ideal for the manuscript's
matrix-form `Q` special case. The chosen Hopf coordinates are abstract;
the quotient and general finite-free quadratic form are still open.
-/

open CategoryTheory AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal SpinMuTwoHopfIdealPoints
open SpinMuTwoHopfIdealCentral SpinMuTwoRelative SpinMuTwoRelativeCentral

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev F := AlgebraicGeometry.hopfSpec (CommRingCat.of ℤ)

/-- The scalar Hopf map lands in the centre on every affine test algebra. -/
theorem scalarHopf_point_commutes (A : CommAlgCat.{0} ℤ)
    (ζ : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A)
    (x : TauCeti.HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A) :
    Commute (((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopf M)).app A) ζ) x := by
  let T := (Spec (CommRingCat.of (A : Type))).asOver (Spec (CommRingCat.of ℤ))
  let eS : TauCeti.HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A ≃*
      (T ⟶ (F.obj (spinHopfObj M)).X) := AlgebraicGeometry.Spec.mapMulEquiv
  let eM : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A ≃*
      (T ⟶ (F.obj muTwoHopfObj).X) := AlgebraicGeometry.Spec.mapMulEquiv
  let ψ := TauCeti.GroupScheme.pointMap (spinHopfIso M).hom T
  let y : TauCeti.HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A :=
    ((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopf M)).app A) ζ
  have hmap : ψ (eS y) =
      (eM ζ ≫ muTwoHopfIso.hom.hom.hom) ≫ (scalarRelative M).hom.hom := by
    change (eS y) ≫ (spinHopfIso M).hom.hom.hom = _
    rw [show eS y = eM ζ ≫ (F.map (scalarHopf M).op).hom.hom from
      scalarHopf_point_map M A ζ]
    rw [scalarHopf_hopfSpec_map]
    have hcancel := congrArg
      (fun f : spinRelative M ⟶ spinRelative M => f.hom.hom)
      (Iso.inv_hom_id (spinHopfIso M))
    simp only [Grp.comp_hom_hom, Grp.id_hom_hom] at hcancel
    simp only [Grp.comp_hom_hom, Category.assoc, hcancel, Category.comp_id]
  have hrel := scalarRelative_central M T
    (eM ζ ≫ muTwoHopfIso.hom.hom.hom) (ψ (eS x))
  have hcomm : Commute (ψ (eS y)) (ψ (eS x)) := by
    rw [hmap]
    exact hrel
  have hinj : Function.Injective ψ :=
    TauCeti.GroupScheme.pointMap_injective_of_mono (spinHopfIso M).hom T
  change Commute y x
  rw [commute_iff_eq] at hcomm ⊢
  apply eS.injective
  apply hinj
  simpa only [map_mul] using hcomm

/-- Every point in the image of the scalar Hopf map remains central after
arbitrary extension of its value algebra. -/
theorem scalarHopf_isCentralPoint (A : CommAlgCat.{0} ℤ)
    (ζ : TauCeti.HopfAlgebra.points (R := ℤ) (H := muTwoHopfObj.unop) A) :
    TauCeti.HopfAlgebra.IsCentralPoint
      (((CommHopfAlgCat.Hom.mapPointsFunctor (scalarHopf M)).app A) ζ) := by
  change TauCeti.HopfAlgebra.IsCentralPoint
    (TauCeti.AlgHom.mapDomain (scalarHopf M).hom ζ)
  rw [TauCeti.HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  have hc := scalarHopf_point_commutes M (CommAlgCat.of ℤ B)
    (AlgHom.mapValue φ ζ) h
  change Commute
    (TauCeti.AlgHom.mapDomain (scalarHopf M).hom
      (AlgHom.mapValue φ ζ)) h at hc
  have hnat := DFunLike.congr_fun
    (TauCeti.AlgHom.mapValue_mapDomain (scalarHopf M).hom φ) ζ
  have hnat' : TauCeti.AlgHom.mapDomain (scalarHopf M).hom
      (AlgHom.mapValue φ ζ) =
      AlgHom.mapValue φ (TauCeti.AlgHom.mapDomain (scalarHopf M).hom ζ) := by
    simpa only [MonoidHom.comp_apply] using hnat
  rw [← hnat']
  exact hc

/-- The classified scalar Hopf ideal is central for the matrix-form Spin
group scheme over `Spec ℤ`. This is a partial prerequisite for
`thm:short-exact-sequence` (auto-tex L3594–L3614). -/
theorem scalarIdeal_isCentral : (scalarIdeal M).IsCentral := by
  rw [TauCeti.CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
  intro A g hg
  rw [scalarIdeal_points_eq_range] at hg
  obtain ⟨ζ, rfl⟩ := hg
  exact scalarHopf_isCentralPoint M A ζ

/-- Centrality implies normality of the classified scalar Hopf ideal. -/
theorem scalarIdeal_isNormal : (scalarIdeal M).IsNormal :=
  (scalarIdeal_isCentral M).isNormal

#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints.scalarHopf_point_commutes
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints.scalarHopf_isCentralPoint
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints.scalarIdeal_isCentral
#print axioms CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints.scalarIdeal_isNormal

end CliffAuto.Representability.SpinMuTwoHopfIdealCentralPoints
