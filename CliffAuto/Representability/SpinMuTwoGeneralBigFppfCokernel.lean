import CliffAuto.Representability.SpinMuTwoGeneralBigFppfKernelPair
import TauCeti.CategoryTheory.Monoidal.Grp.Cokernel
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The big-fppf scalar group quotient

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the
represented matrix-form coinvariant projection has the universal
property of the quotient by the chosen scalar μ₂ subgroup in big-fppf
group sheaves. The proof uses its verified kernel pair and effective
epimorphism. Intrinsic basis independence and the other clauses of the
source theorem are separate obligations.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace CliffAuto.Representability.SpinMuTwoGeneralBigFppfCokernel

open SpinMuTwoGeneralCandidateBigFppfGroup
open SpinMuTwoGeneralBigFppfScalar
open SpinMuTwoGeneralBigFppfGroupEffectiveEpi
open SpinMuTwoGeneralBigFppfKernelPair

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- A left-translation variant of the torsor cokernel criterion. -/
private noncomputable def isColimitCokernelCoforkOfLeftTorsor
    {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {N G Q : Grp C} (i : N ⟶ G) (q : G ⟶ Q) (w : i ≫ q = 0)
    (h : IsPullback
      ((fst N.X G.X ≫ i.hom.hom) * snd N.X G.X)
      (snd N.X G.X) q.hom.hom q.hom.hom)
    [EffectiveEpi q.hom.hom] [Epi (q.hom.hom ⊗ₘ q.hom.hom)] :
    IsColimit (CokernelCofork.ofπ q w) := by
  letI : Epi q := ⟨fun f g hfg ↦ Grp.hom_ext _ _
    ((cancel_epi q.hom.hom).mp (congrArg (fun a ↦ a.hom.hom) hfg))⟩
  apply CokernelCofork.IsColimit.ofπ' q w
  intro T f hf
  have hf' : i.hom.hom ≫ f.hom.hom = 1 := by
    simpa [Hom.one_def] using congrArg (fun a ↦ a.hom.hom) hf
  have heq : ((fst N.X G.X ≫ i.hom.hom) * snd N.X G.X) ≫ f.hom.hom =
      snd N.X G.X ≫ f.hom.hom := by
    simp [MonObj.mul_comp, Category.assoc, hf']
  let lift := Cofork.IsColimit.desc'
    (isColimitCoforkOfEffectiveEpi q.hom.hom _ h.isLimit) f.hom.hom heq
  let d : Q.X ⟶ T.X := lift.1
  have hd' : q.hom.hom ≫ d = f.hom.hom := lift.2
  letI : IsMonHom d := {
    one_hom := by
      rw [← IsMonHom.one_hom q.hom.hom, Category.assoc, hd', IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_epi (q.hom.hom ⊗ₘ q.hom.hom)).mp
      simp only [← Category.assoc, ← IsMonHom.mul_hom q.hom.hom]
      simp only [Category.assoc, hd', IsMonHom.mul_hom f.hom.hom]
      rw [← Category.assoc, tensorHom_comp_tensorHom, hd'] }
  exact ⟨Grp.homMk d, Grp.hom_ext _ _ hd'⟩

/-- The represented coinvariant projection is the categorical
cokernel of scalar μ₂ on the big fppf site. This is the chosen
matrix-form group-sheaf quotient universal property. -/
noncomputable def chosenScalarBigFppf_isCokernel :
    IsColimit (CokernelCofork.ofπ (candidateBigFppfProjection M)
      (chosenScalarBigFppfMap_comp_projection M)) := by
  letI : MonoidalClosed (Schemeᵒᵖ ⥤ Type 1) :=
    FunctorToTypes.monoidalClosed.{0, 0, 1}
  let q := (candidateBigFppfProjection M).hom.hom
  letI : EffectiveEpi q := candidateBigFppfProjection_underlying_effectiveEpi M
  letI : Epi (q ⊗ₘ q) := by
    rw [MonoidalCategory.tensorHom_def]
    have : Epi (q ▷ (spinBigFppfGroup M).X) := (tensorRight _).map_epi q
    have : Epi ((candidateBigFppfGroup M).X ◁ q) := (tensorLeft _).map_epi q
    infer_instance
  exact isColimitCokernelCoforkOfLeftTorsor
    (chosenScalarBigFppfMap M) (candidateBigFppfProjection M)
    (chosenScalarBigFppfMap_comp_projection M)
    (chosenScalarBigFppf_kernelPair M)

#print axioms CliffAuto.Representability.SpinMuTwoGeneralBigFppfCokernel.chosenScalarBigFppf_isCokernel

end CliffAuto.Representability.SpinMuTwoGeneralBigFppfCokernel
