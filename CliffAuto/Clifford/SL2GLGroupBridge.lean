import CliffAuto.Clifford.SL2EncodingBridge
import CliffAuto.Clifford.GL2Short

/-!
# Comparing the short and long Clifford SL₂ encodings

The manuscript defines the long `GL₂(C)` conditions at auto-tex `def:gl2`
(L1636), proves their equivalence with `eqn:simple-defn` in `thm:gl2-short`
(L1688–1691), and defines `SL₂(𝒪)` by intersection at
`def:clifford-bianchi-groups` (L462). This module transports the existing
`thm_gl2_short` equivalence at determinant one and then composes it with
`SL2EncodingBridge.isSL2O_iff_inSL2`.

The comparison assumes a field, finite free `W`, characteristic other than
two, an explicit scalar retraction, strong anisotropy, and nondegeneracy.
The nondegeneracy hypothesis belongs to the vector-generation bridge.
-/

namespace CliffAuto.Clifford.SL2GLGroupBridge

open CliffordAlgebra CliffAuto.Clifford
open CliffAuto.Clifford.SL2EncodingBridge

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- `InSL2` is the determinant-one specialization of the short description
of `GL₂(C)` (`thm:gl2-short`, auto-tex L1688), intersected with matrices over
`𝒪` (`def:clifford-bianchi-groups`, L462). -/
theorem inSL2_iff_glgSL2 (h2 : (2 : K) ≠ 0)
    [Module.Free K W] [Module.Finite K W]
    (ρ : Clf q →ₗ[K] K) (hρ : ρ 1 = 1)
    (hstrong : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
    {O : Subring (Clf q)} {g : Matrix (Fin 2) (Fin 2) (Clf q)} :
    InSL2 q O g ↔ g ∈ glgSL2 q ∧ ∀ i j, g i j ∈ O := by
  constructor
  · rintro ⟨hO, hmon, hdet, htop, hbot⟩
    have hshort : g ∈ gl2sShort q := by
      refine ⟨⟨hmon 0 0, hmon 0 1, hmon 1 0, hmon 1 1⟩, ?_, htop, hbot⟩
      exact ⟨1, by simp [hdet]⟩
    have hgl : g ∈ glgGL2 q := by
      rw [(thm_gl2_short q h2 ρ hρ hstrong).1]
      exact hshort
    exact ⟨⟨hgl, hdet⟩, hO⟩
  · rintro ⟨⟨hgl, hdet⟩, hO⟩
    have hshort : g ∈ gl2sShort q := by
      rw [← (thm_gl2_short q h2 ρ hρ hstrong).1]
      exact hgl
    rcases hshort with ⟨⟨ha, hb, hc, hd⟩, _, htop, hbot⟩
    refine ⟨hO, ?_, hdet, htop, hbot⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd

/-- The generator-based `SL₂(𝒪)` encoding of
`eqn:clifford-algebraic` (auto-tex L408) agrees with the long
`def:gl2` encoding (L1636) under strong anisotropy and the
vector-generation hypotheses of `lem:generated-by-clifford-vectors` (L1410). -/
theorem isSL2O_iff_glgSL2 (h2 : (2 : K) ≠ 0)
    [FiniteDimensional K W] [Module.Free K W]
    [Module.Finite K (Clf q)] (hq : q.Nondegenerate)
    (ρ : Clf q →ₗ[K] K) (hρ : ρ 1 = 1)
    (hstrong : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
    {O : Subring (Clf q)} {g : Matrix (Fin 2) (Fin 2) (Clf q)} :
    CliffAuto.Orders.ClosedUnderConj.IsSL2O q O g ↔
      g ∈ glgSL2 q ∧ ∀ i j, g i j ∈ O := by
  exact (isSL2O_iff_inSL2 q h2 hq ρ hρ hstrong).trans
    (inSL2_iff_glgSL2 q h2 ρ hρ hstrong)

#print axioms inSL2_iff_glgSL2
#print axioms isSL2O_iff_glgSL2

end CliffAuto.Clifford.SL2GLGroupBridge
