import CliffAuto.Representability.SpinMuTwoGeneralActionPointKernel
import CliffAuto.Representability.SpinMuTwoGeneralActionPointGraph
import CliffAuto.Representability.SpinMuTwoGeneralFppfQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic

/-!
# Fibers of the scalar coinvariant candidate on affine points

For every integral matrix form `CFq M` in `thm:short-exact-sequence`
(auto-tex L3594–L3614), two Spin points over a commutative algebra
have the same coinvariant image exactly when they differ by a point of
the classified scalar subgroup. This is the pointwise kernel relation
needed to compare the candidate with the fppf quotient sheaf; it does
not itself identify those sheaves or prove the full manuscript theorem.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPointFibers

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralActionRelation SpinMuTwoGeneralActionPoints SpinMuTwoGeneralActionPointGraph

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev SpinCoord := (spinHopfObjQ M).unop
private noncomputable abbrev Coinvariants := (scalarIdealQ M).coinvariants

/-- Equality of coinvariant images is exactly the scalar orbit relation
on affine Spin points. -/
theorem eq_coinvariants_iff_exists_scalar (A : CommAlgCat.{0} ℤ)
    (g h : HopfAlgebra.points (R := ℤ) (H := SpinCoord M) A) :
    g.ofConv.toRingHom.comp (algebraMap (Coinvariants M) (SpinCoord M)) =
      h.ofConv.toRingHom.comp (algebraMap (Coinvariants M) (SpinCoord M)) ↔
    ∃ n : HopfAlgebra.points (R := ℤ)
        (H := TauCeti.CommHopfAlgCat.quotient
          (spinHopfObjQ M).unop (scalarIdealQ M)) A,
      h = g * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n := by
  constructor
  · intro hgh
    obtain ⟨r, hrg, hrh⟩ :=
      SpinMuTwoGeneralActionPointKernel.exists_actionPoint_of_eq_coinvariants
        M ((forget₂ (CommAlgCat ℤ) CommRingCat).obj A)
          g.ofConv.toRingHom h.ofConv.toRingHom hgh
    obtain ⟨g', n, rfl⟩ :=
      SpinMuTwoGeneralActionPointSurj.actionOfPointsQ_surjective M A r
    have hg' : g' = g := by
      apply WithConv.ofConv_injective
      ext z
      have hz := congrArg (fun f : SpinCoord M →+* A => f z) hrg
      simpa [actionOfPointsQ_source_hom] using hz
    have hh' : g' * TauCeti.CommHopfAlgCat.quotientPointsHom
        (spinHopfObjQ M).unop (scalarIdealQ M) A n = h := by
      apply WithConv.ofConv_injective
      ext z
      have hz := congrArg (fun f : SpinCoord M →+* A => f z) hrh
      simpa [actionOfPointsQ_target_hom] using hz
    exact ⟨n, by simpa [hg'] using hh'.symm⟩
  · rintro ⟨n, rfl⟩
    apply RingHom.ext
    intro z
    exact (TauCeti.HopfIdeal.ofConv_mul_apply_of_mem_coinvariants
      z.property g
      (TauCeti.CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup
        (spinHopfObjQ M).unop (scalarIdealQ M) A n)).symm

#print axioms CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPointFibers.eq_coinvariants_iff_exists_scalar

end CliffAuto.Representability.SpinMuTwoGeneralCoinvariantPointFibers
