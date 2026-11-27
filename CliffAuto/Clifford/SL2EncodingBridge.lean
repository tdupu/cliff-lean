import CliffAuto.Clifford.InMonBridge
import CliffAuto.Clifford.JustNeedTwo

/-!
# A comparison of the two `SL₂(𝒪)` encodings

The manuscript defines `SL₂(𝒪)` as `SL₂(C) ∩ M₂(𝒪)` at auto-tex L462
(`def:clifford-bianchi-groups`), using the algebraic conditions of
`eqn:clifford-algebraic` at L407–411. The simplified conditions of
`eqn:simple-defn` at L1691 give another encoding. This file checks the
forward translation under the same generation hypotheses as `InMonBridge`.
The converse below needs strong anisotropy to make every nonzero monoid
element a unit. It also uses finite dimension and nondegeneracy for the
vector-generation theorem.
-/

namespace CliffAuto.Clifford.SL2EncodingBridge

open CliffordAlgebra CliffAuto.Clifford
open CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Clifford.InMonBridge

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- The generator-based `SL₂(𝒪)` conditions imply the simplified monoid-based
conditions. The bottom vector product is reversed using the transpose. -/
theorem isSL2O_implies_inSL2 (h2 : (2 : K) ≠ 0) [FiniteDimensional K W]
    (hq : q.Nondegenerate) {O : Subring (Clf q)}
    {g : Matrix (Fin 2) (Fin 2) (Clf q)} (hg : IsSL2O q O g) :
    InSL2 q O g := by
  refine ⟨hg.2, ?_, hg.1.det, hg.1.vec_top, ?_⟩
  · intro i j
    exact inMon_mem_cliffordMonoid q h2 hq (hg.1.mon i j)
  · have h := transpose_mem_Vec q hg.1.vec_bot
    rwa [transpose_mul, transpose_transpose] at h

/-- Under the hypotheses of the manuscript's `thm:gl2-short` (auto-tex L1688)
and the vector-generation lemma (L1410), the simplified `SL₂(𝒪)` conditions
imply the generator-based conditions of `eqn:clifford-algebraic` (L408).

The explicit retraction `ρ` and finite-dimensional/nondegenerate hypotheses
are the Lean form of the strong-anisotropy and generation assumptions.
-/
theorem inSL2_implies_isSL2O (h2 : (2 : K) ≠ 0) [FiniteDimensional K W]
    [Module.Finite K (Clf q)] (hq : q.Nondegenerate)
    (ρ : Clf q →ₗ[K] K) (hρ : ρ 1 = 1)
    (hstrong : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
    {O : Subring (Clf q)} {g : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hg : InSL2 q O g) : IsSL2O q O g := by
  rcases hg with ⟨hO, hmon, hdet, htop, hbot⟩
  refine ⟨⟨?_, hdet, htop, ?_⟩, hO⟩
  · intro i j
    apply (inMon_iff_zero_or_cliffordGroup q h2 hq (g i j)).2
    by_cases hz : g i j = 0
    · exact Or.inl hz
    · exact Or.inr ⟨hmon i j,
        isUnit_of_mem_cliffordMonoid q ρ hρ hstrong (hmon i j) hz⟩
  · have h := transpose_mem_Vec q hbot
    rwa [transpose_mul, transpose_transpose] at h

/-- The two `SL₂(𝒪)` encodings agree under the strong-anisotropy and
generation hypotheses of `thm:gl2-short` (auto-tex L1688) and
`lem:generated-by-clifford-vectors` (L1410). -/
theorem isSL2O_iff_inSL2 (h2 : (2 : K) ≠ 0) [FiniteDimensional K W]
    [Module.Finite K (Clf q)] (hq : q.Nondegenerate)
    (ρ : Clf q →ₗ[K] K) (hρ : ρ 1 = 1)
    (hstrong : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
    {O : Subring (Clf q)} {g : Matrix (Fin 2) (Fin 2) (Clf q)} :
    IsSL2O q O g ↔ InSL2 q O g :=
  ⟨isSL2O_implies_inSL2 q h2 hq,
    inSL2_implies_isSL2O q h2 hq ρ hρ hstrong⟩

#print axioms isSL2O_implies_inSL2
#print axioms inSL2_implies_isSL2O
#print axioms isSL2O_iff_inSL2

end CliffAuto.Clifford.SL2EncodingBridge
