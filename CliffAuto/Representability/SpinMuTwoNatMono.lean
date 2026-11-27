import CliffAuto.Representability.SpinMuTwoFunctor
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# The scalar natural transformation is pointwise injective

For `thm:short-exact-sequence` (auto-tex L3594–L3614), this lifts the
pointwise injectivity of the scalar inclusion to a monomorphism of
group-valued functors on commutative rings. The comparison with the
affine group-scheme morphism is a separate obligation.
-/

open CategoryTheory CliffAuto.Clifford

namespace CliffAuto.Representability.SpinMuTwoNatMono

open SpinMuTwoFunctor

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The scalar inclusion is a monomorphism of group-valued functors. -/
theorem scalarNat_mono : Mono (scalarNat M) := by
  have h : ∀ R : CommRingCat.{0}, Mono ((scalarNat M).app R) := by
    intro R
    apply (GrpCat.mono_iff_injective _).2
    exact (CFQ M).muTwo_injective
  letI : ∀ R : CommRingCat.{0}, Mono ((scalarNat M).app R) := h
  exact NatTrans.mono_of_mono_app (scalarNat M)

#print axioms CliffAuto.Representability.SpinMuTwoNatMono.scalarNat_mono

end CliffAuto.Representability.SpinMuTwoNatMono
