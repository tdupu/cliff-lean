import CliffAuto.Representability.GroupSchemes
import TauCeti.Algebra.Category.CommAlgCat.Fppf
import Mathlib.CategoryTheory.Whiskering

/-!
# The represented Spin functor is an affine fppf sheaf

The proof of `thm:short-exact-sequence` in the auto-revised manuscript
(label at L3594) uses the big fppf site of `Spec ℤ`. For the matrix form
`Q = x² - yz + q_M`, the already checked coordinate representation
`spinQIso` identifies the Spin point functor with a representable functor.
The global affine fppf topology on opposite commutative rings is
subcanonical, so this functor is a sheaf on affine schemes over `Spec ℤ`.
This global affine site is the integral-base counterpart of Tau Ceti's
`CommAlgCat.fppfTopology ℤ`.

This is a prerequisite for the source theorem. It does not construct
the quotient `Spin/μ₂`, prove its representability, or establish the
exact sequence. The source allows every finite free integral quadratic
form, while this module uses its explicit matrix presentation.

Next obligations after this module builds: identify the coordinate Hopf
ideal of the central `μ₂` inclusion; instantiate Tau Ceti's fppf quotient
kernel and projection results; then prove representability over `ℤ`.
The pinned Tau Ceti `RingTheory/Invariant/EquivalenceRelation` file proves
an integrality step for finite locally free relations, but does not by
itself supply the full affine quotient theorem used by the manuscript
(Stacks Tag 03BM). The pointwise `Pic(R)=0` clause remains separate.
-/

open CategoryTheory AlgebraicGeometry Opposite

/-- The fppf topology induced on affine schemes from all schemes. -/
noncomputable def affineFppfTopology : GrothendieckTopology CommRingCatᵒᵖ :=
  Scheme.Spec.inducedTopology Scheme.fppfTopology

noncomputable instance affineFppfTopology_subcanonical :
    affineFppfTopology.Subcanonical := by
  let _ : Scheme.Spec.Full := AlgebraicGeometry.Spec.fullyFaithful.full
  let _ : Scheme.Spec.Faithful := AlgebraicGeometry.Spec.fullyFaithful.faithful
  letI : Scheme.Spec.IsContinuous affineFppfTopology Scheme.fppfTopology := by
    change Scheme.Spec.IsContinuous
      (Scheme.Spec.inducedTopology Scheme.fppfTopology) Scheme.fppfTopology
    infer_instance
  exact GrothendieckTopology.subcanonical_of_full_of_faithful
    Scheme.Spec affineFppfTopology Scheme.fppfTopology

namespace CliffAuto.Representability.SpinFppfSheaf

open CliffAuto.Representability

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The affine group scheme representing the big form `Q = x² - yz + q_M`.
This packages the existing `CFQ.spinIso` as a group object on its spectrum. -/
@[instance_reducible]
noncomputable def spinQGroupScheme :
    GrpObj (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem))) :=
  specGrpObj _ _ (CFQ M).spinIso

/-- The represented `Spin_Q` point functor is a sheaf on the affine
fppf site of `Spec ℤ`. -/
theorem spinFunctor_isSheaf :
    Presheaf.IsSheaf affineFppfTopology
      (unopUnop CommRingCat ⋙
        (CliffAuto.Clifford.spinFunctor M ⋙ forget MonCat)) := by
  apply (Presheaf.isSheaf_of_iso_iff
    (Functor.isoWhiskerLeft (unopUnop CommRingCat) (spinQIso M))).1
  let e : yoneda.obj (op (coordRing ((CFQ M).spinPolys (CFQ M).idElem))) ≅
      unopUnop CommRingCat ⋙
        coyoneda.obj (op (coordRing ((CFQ M).spinPolys (CFQ M).idElem))) :=
    NatIso.ofComponents fun _ => (opEquiv _ _).toIso
  exact (Presheaf.isSheaf_of_iso_iff e).1 <|
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

#print axioms CliffAuto.Representability.SpinFppfSheaf.spinFunctor_isSheaf
#print axioms affineFppfTopology_subcanonical
#print axioms CliffAuto.Representability.SpinFppfSheaf.spinQGroupScheme

end CliffAuto.Representability.SpinFppfSheaf
