import CliffAuto.Representability.SpinMuTwoGeneralHopfIdealQuotientIso
import CliffAuto.Representability.SpinMuTwoGeneralOriginalHopfProjection
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic

/-!
# Scalar μ₂ restricts coinvariant functions to constants

For `thm:short-exact-sequence` (auto-tex L3594–L3614), a function on
matrix-form Spin invariant under the scalar μ₂ subgroup restricts to
that subgroup as its value at the identity. This is the coordinate
calculation needed to show the represented scalar inclusion composes
trivially with the quotient projection. The group-sheaf kernel
universal property remains separate.
-/

open CategoryTheory Opposite

namespace CliffAuto.Representability.SpinMuTwoGeneralScalarCoinvariantTrivial

open TauCeti SpinMuTwoGeneralHopfPresentation SpinMuTwoGeneralHopfIdeal
open SpinMuTwoGeneralHopfIdealQuotientIso SpinMuTwoHopfPresentation
open SpinMuTwoGeneralOriginalHopfProjection SpinMuTwoGeneralCandidateHopf

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObjQ M).unop
private noncomputable abbrev B := candidateHopfObj M

/-- On every coinvariant coordinate, the chosen scalar μ₂ map equals
the counit followed by the scalar algebra map. -/
theorem scalarHopfQ_on_coinvariant
    (b : (scalarIdealQ M).coinvariants.toSubring) :
    (scalarHopfQ M).hom (b : H M) =
      algebraMap ℤ muTwoHopfObj.unop
        (Coalgebra.counit (R := ℤ) (b : H M)) := by
  have hq := HopfIdeal.mk_eq_algebraMap_counit_of_mem_coinvariants
    (I := scalarIdealQ M) b.property
  have hcomp := congrArg
    (fun f : H M ⟶ muTwoHopfObj.unop => f.hom (b : H M))
    (mkQuotient_comp_scalarIdealQQuotientIso_hom M)
  change (scalarIdealQQuotientIso M).hom.hom
      (Ideal.Quotient.mk (scalarIdealQ M).toIdeal (b : H M)) =
        (scalarHopfQ M).hom (b : H M) at hcomp
  rw [hq] at hcomp
  exact hcomp.symm.trans
    ((scalarIdealQQuotientIso M).hom.hom.toAlgHom.commutes _)

/-- The Hopf-coordinate scalar map is trivial on every coordinate
pulled back from the represented scalar-coinvariant candidate. -/
theorem scalarHopfQ_on_candidate (b : B M) :
    (scalarHopfQ M).hom ((candidateHopfToSpin M).hom b) =
      algebraMap ℤ muTwoHopfObj.unop
        (Coalgebra.counit (R := ℤ) b) := by
  calc
    (scalarHopfQ M).hom ((candidateHopfToSpin M).hom b) =
        algebraMap ℤ muTwoHopfObj.unop
          (Coalgebra.counit (R := ℤ) ((candidateHopfToSpin M).hom b)) := by
      change (scalarHopfQ M).hom
          (((candidateHopfAlgEquiv M b : (scalarIdealQ M).coinvariants.toSubring) : H M)) =
        algebraMap ℤ muTwoHopfObj.unop
          (Coalgebra.counit (R := ℤ)
            (((candidateHopfAlgEquiv M b : (scalarIdealQ M).coinvariants.toSubring) : H M)))
      exact scalarHopfQ_on_coinvariant M (candidateHopfAlgEquiv M b)
    _ = algebraMap ℤ muTwoHopfObj.unop
          (Coalgebra.counit (R := ℤ) b) := by
      have h := congrArg (fun f : B M →ₐ[ℤ] ℤ => f b)
        (BialgHomClass.counitAlgHom_comp (candidateHopfToSpin M).hom)
      exact congrArg (algebraMap ℤ muTwoHopfObj.unop) h

/-- The composite from quotient coordinates to scalar μ₂ coordinates
is the trivial Hopf morphism, given by the quotient counit and scalar unit. -/
theorem candidateHopfToSpin_comp_scalarHopfQ :
    candidateHopfToSpin M ≫ scalarHopfQ M =
      CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom ℤ muTwoHopfObj.unop).comp
          (Bialgebra.counitBialgHom ℤ (B M))) := by
  ext b
  exact scalarHopfQ_on_candidate M b

#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarCoinvariantTrivial.scalarHopfQ_on_coinvariant
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarCoinvariantTrivial.scalarHopfQ_on_candidate
#print axioms CliffAuto.Representability.SpinMuTwoGeneralScalarCoinvariantTrivial.candidateHopfToSpin_comp_scalarHopfQ

end CliffAuto.Representability.SpinMuTwoGeneralScalarCoinvariantTrivial
