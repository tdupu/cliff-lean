import CliffAuto.Representability.SpinFppfSheaf

/-!
# Arbitrary integral matrix-form Spin is an affine fppf sheaf

The generic `CFq M` Spin functor is represented by its coordinate
algebra. Subcanonicity of the affine fppf topology makes its underlying
point functor a sheaf. This does not establish the quotient's affine
representability or the manuscript's big-site exact sequence.
-/

open CategoryTheory AlgebraicGeometry Opposite CliffAuto.Clifford

namespace CliffAuto.Representability.SpinGeneralFppfSheaf

open CliffAuto.Representability

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The represented `CFq M` Spin point functor is a sheaf on the
affine fppf site of `Spec ℤ`. -/
theorem spinFunctorQ_isSheaf :
    Presheaf.IsSheaf affineFppfTopology
      (unopUnop CommRingCat ⋙
        ((CFq.{0} M).spinFunctor ⋙ forget GrpCat)) := by
  apply (Presheaf.isSheaf_of_iso_iff
    (Functor.isoWhiskerLeft (unopUnop CommRingCat) (CFq.{0} M).spinIso)).1
  let e : yoneda.obj (op (coordRing ((CFq M).spinPolys (CFq M).idElem))) ≅
      unopUnop CommRingCat ⋙
        coyoneda.obj (op (coordRing ((CFq M).spinPolys (CFq M).idElem))) :=
    NatIso.ofComponents fun _ => (opEquiv _ _).toIso
  exact (Presheaf.isSheaf_of_iso_iff e).1 <|
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

#print axioms CliffAuto.Representability.SpinGeneralFppfSheaf.spinFunctorQ_isSheaf

end CliffAuto.Representability.SpinGeneralFppfSheaf
