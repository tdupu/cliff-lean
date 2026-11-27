import CliffAuto.Representability.SpinFppfSheaf
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits

/-!
# Integral Hopf coordinates for the big-form Spin scheme

This develops a prerequisite for `thm:short-exact-sequence` at auto-tex
L3594–L3614. The already represented group scheme `Spin_Q` must be regarded
as a group scheme over `Spec ℤ` before its coordinate Hopf algebra can be
compared to the coordinate Hopf algebra of `μ₂`. This module does not prove
the quotient theorem or the Picard clause.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

namespace CliffAuto.Representability.SpinHopf

/-- An affine group scheme over the terminal scheme `Spec ℤ` has the
corresponding relative group-object structure. -/
@[instance_reducible]
noncomputable def groupOverSpecZ (A : CommRingCat.{0})
    [GrpObj (Spec A)] : GrpObj ((Spec A).asOver (Spec (CommRingCat.of ℤ))) := by
  let E := Over.equivalenceOfIsTerminal AlgebraicGeometry.specZIsTerminal
  letI : GrpObj (E.functor.obj (E.inverse.obj (Spec A))) :=
    (show GrpObj (Spec A) from inferInstance)
  letI : GrpObj (E.inverse.obj (Spec A)) := E.fullyFaithfulFunctor.grpObj _
  let e : E.inverse.obj (Spec A) ≅ (Spec A).asOver (Spec (CommRingCat.of ℤ)) := by
    change Over.mk (AlgebraicGeometry.specZIsTerminal.from (Spec A)) ≅
      (Spec A).asOver (Spec (CommRingCat.of ℤ))
    exact Over.isoMk (Iso.refl (Spec A))
      (AlgebraicGeometry.specZIsTerminal.hom_ext _ _)
  exact GrpObj.ofIso e

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The big-form Spin group scheme as a group object over `Spec ℤ`. -/
@[instance_reducible]
noncomputable def spinQOverSpecZ :
    GrpObj ((Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem))).asOver
      (Spec (CommRingCat.of ℤ))) := by
  letI : GrpObj (Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem))) :=
    SpinFppfSheaf.spinQGroupScheme M
  exact groupOverSpecZ _

/-- The integral Hopf algebra induced by the represented big-form Spin group. -/
@[instance_reducible]
noncomputable def spinQHopf :
    HopfAlgebra ℤ Γ(Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem)), ⊤) := by
  let G := Spec (coordRing ((CFQ.{0} M).spinPolys (CFQ.{0} M).idElem))
  let R := (CommRingCat.of ℤ)
  letI : GrpObj (G.asOver (Spec R)) := spinQOverSpecZ M
  letI : IsAffine G := inferInstance
  letI : G.isoSpec.hom.IsOver (Spec R) :=
    ⟨AlgebraicGeometry.specZIsTerminal.hom_ext _ _⟩
  have : GrpObj ((algSpec R).obj <| .op ↧Γ(G, ⊤)) :=
    .ofIso <| G.isoSpec.asOver (Spec R)
  have : GrpObj (op <| CommAlgCat.of R Γ(G, ⊤)) := algSpec.fullyFaithful.grpObj _
  exact ((commHopfAlgCatEquivCogrpCommAlgCat R).inverse.obj <|
    .op <| .mk <| .op <| .of R Γ(G, ⊤)).hopfAlgebra

#print axioms CliffAuto.Representability.SpinHopf.groupOverSpecZ
#print axioms CliffAuto.Representability.SpinHopf.spinQOverSpecZ
#print axioms CliffAuto.Representability.SpinHopf.spinQHopf

end CliffAuto.Representability.SpinHopf
