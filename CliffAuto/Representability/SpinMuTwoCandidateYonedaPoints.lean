import CliffAuto.Representability.SpinMuTwoCandidateProjectionPoints
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# Yoneda form of the chosen Spin point presheaf

For the matrix-form case of `thm:short-exact-sequence` (auto-tex
L3594–L3614), identify the convolution-point presheaf of the chosen
Spin Hopf algebra with the affine Yoneda presheaf of its coordinate
algebra. This is an intermediate comparison for identifying the
coinvariant quotient's coordinate Hopf map.
-/

open CategoryTheory Opposite WithConv

namespace CliffAuto.Representability.SpinMuTwoCandidateYonedaPoints

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal
open SpinMuTwoCandidateSheaf SpinMuTwoCandidateAffineGroup

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

private noncomputable abbrev H := (spinHopfObj M).unop
private noncomputable abbrev J := CommAlgCat.fppfTopology ℤ
private noncomputable abbrev Coinvariants :=
  (scalarIdeal M).coinvariants.toSubring

private noncomputable def inclusion : Coinvariants M →ₐ[ℤ] H M :=
  { toRingHom := algebraMap (Coinvariants M) (H M)
    commutes' := by intro r; simp }

private noncomputable def affineProjection :
    op (CommAlgCat.of ℤ (H M)) ⟶ candidateAffineObject M :=
  (CommAlgCat.ofHom (inclusion M)).op

/-- Convolution points and the affine Yoneda points of chosen Spin
are naturally the same, with the underlying coordinate algebra map
made explicit. -/
noncomputable def spinPointsYonedaIso :
    HopfAlgebra.pointsPresheaf (H M) ⋙ uliftFunctor.{1, 0} ≅
      ((J.uliftYoneda.{1}).obj
        (op (CommAlgCat.of ℤ (H M)))).obj :=
  NatIso.ofComponents (fun A =>
    (Equiv.ofBijective
      (fun x : ULift (WithConv (H M →ₐ[ℤ] A.unop.unop)) =>
        ULift.up (CommAlgCat.ofHom x.down.ofConv).op)
      (by
        constructor
        · intro x y h
          cases x with | up x =>
          cases y with | up y =>
          cases x with | toConv x =>
          cases y with | toConv y =>
          have hxy : x = y := congrArg (fun z => z.down.unop.hom) h
          cases hxy
          rfl
        · intro y
          refine ⟨ULift.up (toConv y.down.unop.hom), ?_⟩
          cases y with | up y =>
          rfl)).toIso) (by
    intro A B f
    ext x
    rfl)

/-- The pointwise coinvariant projection is exactly the affine Yoneda
map induced by the coordinate inclusion. -/
theorem candidateProjection_eq_yoneda :
    (spinPointsYonedaIso M).hom ≫
      ((J.uliftYoneda.{1}).map (affineProjection M)).hom =
        candidateProjection M := by
  ext A x
  rfl

#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaPoints.spinPointsYonedaIso
#print axioms CliffAuto.Representability.SpinMuTwoCandidateYonedaPoints.candidateProjection_eq_yoneda

end CliffAuto.Representability.SpinMuTwoCandidateYonedaPoints
