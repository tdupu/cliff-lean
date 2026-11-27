import Mathlib

/-!
# Black box: the classification of real Clifford algebras of even rank (`Cl_{p,q}`)

NIGHT-QUEUE item 92. This is the smaller black box that replaces
`CliffAuto.BlackBox.ReinerLocal.CliffordRealPlaceRamification`: the latter is derived from this
one in `CliffAuto.Orders.CliffordRealPlace`. Same discipline as the other black boxes: a
`def … : Prop`, never an `axiom`, assumed only as an explicit hypothesis.

The manuscript (auto tex L2678-2682) uses "the classification of real Clifford algebras" without a
source. The statement below is the even-rank half of the standard eight-fold table, in Mathlib's
sign convention (`ι v ^ 2 = Q v`): for `Cl_{p,q}` (`p` generators squaring to `+1`, `q` to `-1`,
`p + q` even) the algebra is a full matrix algebra over `ℝ` exactly when `p - q ≡ 0, 2 (mod 8)`,
and a matrix algebra over `ℍ` when `p - q ≡ 4, 6 (mod 8)`. Only the first alternative is stated;
"not a matrix algebra over `ℝ`" is how `IsRamifiedRealPlace` is defined. The table is standard (for
instance in Chapter I of Lawson and Michelsohn, *Spin Geometry*, 1989); no local copy is
available, so no pinpoint is given. Books using the convention `v² = -q(v)` swap `p` and `q`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, in Claude Code) on
2026-11-17, working for Taylor Dupuy. The statement is an AI translation of the textbook table; it
has not been checked against the book or reviewed by a human.
-/

namespace CliffAuto.BlackBox.RealClifford

open QuadraticMap

/-- **Black box: real Clifford algebras of even rank** (classification of `Cl_{p,q}`; pinpoint
NOT verified). For `n` even and signs `ε : Fin n → SignType`, all nonzero, the real Clifford
algebra of `Σ ε_i x_i²` (Mathlib convention `ι v ^ 2 = Q v`) is isomorphic to `M_k(ℝ)` for some
`k` iff `p - q ≡ 0` or `2 (mod 8)`, where `p = #{i | ε_i = 1}` and `q = #{i | ε_i = -1}`. -/
def RealCliffordTable : Prop :=
  ∀ (n : ℕ) (ε : Fin n → SignType), Even n → (∀ i, ε i ≠ 0) →
    ((∃ k : ℕ, Nonempty (CliffordAlgebra (weightedSumSquares ℝ fun i => (ε i : ℝ)) ≃ₐ[ℝ]
        Matrix (Fin k) (Fin k) ℝ)) ↔
      ((((Finset.univ.filter fun i => ε i = 1).card : ℤ) -
          (Finset.univ.filter fun i => ε i = -1).card) % 8 = 0 ∨
        (((Finset.univ.filter fun i => ε i = 1).card : ℤ) -
          (Finset.univ.filter fun i => ε i = -1).card) % 8 = 2))

end CliffAuto.BlackBox.RealClifford
