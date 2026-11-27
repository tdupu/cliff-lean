import CliffAuto.Representability.SpinMuTwoFppfQuotient
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel

/-!
# An explicit representability criterion for the scalar fppf quotient

The manuscript's `thm:short-exact-sequence` (auto-tex L3594–L3614)
asserts that the quotient by scalar `μ₂` is affine over `ℤ`. For the
matrix-form `Q`, the quotient is already constructed as an abstract
fppf sheaf. This lemma isolates the remaining coordinate-algebra input:
a faithfully flat finitely presented Hopf map with the classified scalar
ideal as scheme-theoretic kernel.

This is a conditional criterion, not a proof that the needed Hopf map
exists. The generic fppf first isomorphism theorem comes from Tau Ceti.
-/

open CategoryTheory

namespace CliffAuto.Representability.SpinMuTwoFppfRepresentabilityCriterion

open SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoHopfIdealCentralPoints SpinMuTwoFppfQuotient

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- An affine Hopf quotient map with the checked scalar kernel represents
the abstract fppf sheaf quotient of matrix-form `Spin_Q`. -/
noncomputable def scalarFppfRepresentedBy
    (Q : CommHopfAlgCat ℤ) (p : Q ⟶ (spinHopfObj M).unop)
    (hker : TauCeti.CommHopfAlgCat.kernelHopfIdeal p = scalarIdeal M)
    (hflat : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hfp : p.hom.toAlgHom.toRingHom.FinitePresentation) :
    scalarFppfQuotient M ≅ TauCeti.CommHopfAlgCat.pointsFppfGroupObject Q := by
  have transport (I J : TauCeti.HopfIdeal ℤ (spinHopfObj M).unop)
      (h : I = J) (hI : I.IsNormal) (hJ : J.IsNormal) :
      TauCeti.CommHopfAlgCat.fppfQuotientSheaf (spinHopfObj M).unop I hI =
        TauCeti.CommHopfAlgCat.fppfQuotientSheaf (spinHopfObj M).unop J hJ := by
    cases h
    rfl
  have e : scalarFppfQuotient M =
      TauCeti.CommHopfAlgCat.fppfQuotientSheaf (spinHopfObj M).unop
        (TauCeti.CommHopfAlgCat.kernelHopfIdeal p)
        (TauCeti.CommHopfAlgCat.isNormal_kernelHopfIdeal p) :=
    transport _ _ hker.symm (scalarIdeal_isNormal M)
      (TauCeti.CommHopfAlgCat.isNormal_kernelHopfIdeal p)
  exact eqToIso e ≪≫ TauCeti.CommHopfAlgCat.kernelFppfQuotientIso p hflat hfp

#print axioms CliffAuto.Representability.SpinMuTwoFppfRepresentabilityCriterion.scalarFppfRepresentedBy

end CliffAuto.Representability.SpinMuTwoFppfRepresentabilityCriterion
