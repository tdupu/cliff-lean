import CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPointFibers

/-!
# Scalar coinvariant fibers and pointwise quotient classes

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), compare equality of the scalar coinvariant
candidate's affine points with equality in the pointwise scalar quotient.
This does not identify the fppf quotient sheaf or prove the full theorem.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralPointwiseQuotientFibers

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralCoinvariantPointFibers

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants

/-- Equality on coinvariants is exactly equality of pointwise scalar
quotient classes. This is still an affine-point statement, before
sheafification. -/
theorem eq_coinvariants_iff_eq_quotient (A : CommAlgCat.{0} ℤ)
    (g h : HopfAlgebra.points (R := ℤ) (H := SpinCoord M) A) :
    g.ofConv.toRingHom.comp (algebraMap (Coinvariants M) (SpinCoord M)) =
      h.ofConv.toRingHom.comp (algebraMap (Coinvariants M) (SpinCoord M)) ↔
    TauCeti.CommHopfAlgCat.pointwiseQuotientMk
        (spinHopfObjQ M).unop (scalarIdealQ M)
        (SpinMuTwoGeneralHopfIdealCentralPoints.scalarIdealQ_isNormal M) A g =
      TauCeti.CommHopfAlgCat.pointwiseQuotientMk
        (spinHopfObjQ M).unop (scalarIdealQ M)
        (SpinMuTwoGeneralHopfIdealCentralPoints.scalarIdealQ_isNormal M) A h := by
  letI : (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (spinHopfObjQ M).unop (scalarIdealQ M) A).Normal :=
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup_normal
      (spinHopfObjQ M).unop (scalarIdealQ M)
      (SpinMuTwoGeneralHopfIdealCentralPoints.scalarIdealQ_isNormal M) A
  rw [eq_coinvariants_iff_exists_scalar]
  constructor
  · rintro ⟨n, rfl⟩
    change QuotientGroup.mk' (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A) g =
      QuotientGroup.mk' (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A)
        (g * TauCeti.CommHopfAlgCat.quotientPointsHom
          (spinHopfObjQ M).unop (scalarIdealQ M) A n)
    apply QuotientGroup.eq.mpr
    simpa only [inv_mul_cancel_left] using
      (TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A n)
  · intro hq
    change QuotientGroup.mk' (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A) g =
      QuotientGroup.mk' (TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A) h at hq
    have hm : g⁻¹ * h ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A := QuotientGroup.eq.mp hq
    obtain ⟨n, hn⟩ := hm
    refine ⟨n, ?_⟩
    calc
      h = g * (g⁻¹ * h) := by simp
      _ = g * TauCeti.CommHopfAlgCat.quotientPointsHom
          (spinHopfObjQ M).unop (scalarIdealQ M) A n := by rw [hn]

#print axioms CliffAuto.Representability.SpinMuTwoGeneralPointwiseQuotientFibers.eq_coinvariants_iff_eq_quotient

end CliffAuto.Representability.SpinMuTwoGeneralPointwiseQuotientFibers
