import Mathlib

/-!
# The cases `ℚ`, `ℚ(i)` and `ℚ(√-19)` (`cliff-revised.tex` §`sec:classical`, l. 5899–6032)

## AI statement

Written by an AI agent (Claude, Anthropic) working for Taylor Dupuy, in an
automated formalization workflow. Not reviewed by a human. The kernel checks
the proofs; the fidelity of the statements to the manuscript has to be
checked by a human.

## Conventions

These are the commutative cases `n = 1, 2`. Mathlib's Clifford algebras
satisfy `ι(m)^2 = +Q(m)`; the manuscript's `Clf(W,q)` (`v^2 = -q(v)`) is
Mathlib's `CliffordAlgebra (-q)`. For `n = 1` the algebra is `ℚ` (or `ℝ`), and
for `n = 2` it is `ℚ(i)` (`CliffordAlgebraComplex.equiv` over `ℝ`). In both
the transpose involution `*` is the identity (Mathlib
`CliffordAlgebraComplex.reverse_apply`), every element is a Clifford vector,
and the conditions of eqn:clifford-algebraic reduce to `det = 1`. We therefore
work with ordinary matrices over `ℤ` and over `GaussianInt = ℤ[i]`, and
encode equality in `PSL₂` as `A = B ∨ A = -B`. All relations are closed by
`decide` (kernel evaluation).
-/

namespace CasesSmall.Classical

open Matrix

/-! ### `PSL₂(ℤ)` (manuscript §`sec:psl-2-z`, l. 5919–5940) -/

namespace PSL2Z

/-- `τ_1` (manuscript l. 5928). -/
def τ1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
/-- `S` (manuscript l. 5929). -/
def S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
/-- `τ_{-1}` (manuscript l. 5930). -/
def τm1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

/-- The generators lie in `SL₂(ℤ)`. -/
theorem det_generators : τ1.det = 1 ∧ S.det = 1 ∧ τm1.det = 1 := by
  simp [τ1, S, τm1, Matrix.det_fin_two]

/-- Manuscript l. 5933–5938: the switch relations `τ_1 τ_{-1} = τ_{-1} τ_1 = S² = e`
and the vertex relation `(τ_1 S)³ = e`, in `PSL₂(ℤ)`. -/
theorem relations :
    τ1 * τm1 = 1 ∧ τm1 * τ1 = 1 ∧ (S ^ 2 = 1 ∨ S ^ 2 = -1) ∧
      ((τ1 * S) ^ 3 = 1 ∨ (τ1 * S) ^ 3 = -1) := by
  decide

end PSL2Z

/-! ### `PSL₂(ℤ[i])` (manuscript §`ex:psl-2-z-i`, l. 5944–5986) -/

namespace GaussianCase

/-- `i ∈ ℤ[i]`. -/
def gi : GaussianInt := ⟨0, 1⟩

/-- `τ_1` (manuscript l. 5969). -/
def τ1 : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 0, 1]
/-- `τ_{-1}` (manuscript l. 5970). -/
def τm1 : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, -1; 0, 1]
/-- `γ_3 = [[i,-1],[0,-i]]` as printed in the manuscript (l. 5971). (Referee
S10-02: it is not the facet pairing of `{x₁ = 1/2}`; only the relations below
are claimed for it.) -/
def γ3 : Matrix (Fin 2) (Fin 2) GaussianInt := !![gi, -1; 0, -gi]
/-- `π_i = diag(i, -i)` (manuscript l. 5972). -/
def πi : Matrix (Fin 2) (Fin 2) GaussianInt := !![gi, 0; 0, -gi]
/-- `S` (manuscript l. 5973). -/
def S : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, 1; -1, 0]

/-- The five matrices lie in `SL₂(ℤ[i])`. -/
theorem det_generators :
    τ1.det = 1 ∧ τm1.det = 1 ∧ γ3.det = 1 ∧ πi.det = 1 ∧ S.det = 1 := by
  decide

/-- Manuscript l. 5979–5983: the switch relations
`τ_1 τ_{-1} = γ_3² = π_i² = S² = e` and the edge relations
`(τ_1 γ_3)² = (τ_1 π_i)² = (τ_1 S)³ = (γ_3 S)³ = (π_i S)² = e`, in `PSL₂(ℤ[i])`.
(Referee S10-02/S10-03: the chain is read as "each word is `e`".) -/
theorem relations :
    τ1 * τm1 = 1 ∧
    (γ3 ^ 2 = 1 ∨ γ3 ^ 2 = -1) ∧ (πi ^ 2 = 1 ∨ πi ^ 2 = -1) ∧ (S ^ 2 = 1 ∨ S ^ 2 = -1) ∧
    ((τ1 * γ3) ^ 2 = 1 ∨ (τ1 * γ3) ^ 2 = -1) ∧ ((τ1 * πi) ^ 2 = 1 ∨ (τ1 * πi) ^ 2 = -1) ∧
    ((τ1 * S) ^ 3 = 1 ∨ (τ1 * S) ^ 3 = -1) ∧ ((γ3 * S) ^ 3 = 1 ∨ (γ3 * S) ^ 3 = -1) ∧
    ((πi * S) ^ 2 = 1 ∨ (πi * S) ^ 2 = -1) := by
  decide

/-- Manuscript l. 5984–5987: with `a = τ_1 S`, `b = S`, `c = S γ_3`, `d = S π_i`,
Şengün's relators `a³, b², c³, d², (ac)², (ad)², (bc)², (bd)²` hold in
`PSL₂(ℤ[i])`. (Only the relators are checked, not that the two presentations
define the same group.) -/
theorem sengun_relators :
    let a := τ1 * S; let b := S; let c := S * γ3; let d := S * πi
    (a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ (b ^ 2 = 1 ∨ b ^ 2 = -1) ∧ (c ^ 3 = 1 ∨ c ^ 3 = -1) ∧
    (d ^ 2 = 1 ∨ d ^ 2 = -1) ∧ ((a * c) ^ 2 = 1 ∨ (a * c) ^ 2 = -1) ∧
    ((a * d) ^ 2 = 1 ∨ (a * d) ^ 2 = -1) ∧ ((b * c) ^ 2 = 1 ∨ (b * c) ^ 2 = -1) ∧
    ((b * d) ^ 2 = 1 ∨ (b * d) ^ 2 = -1) := by
  decide

end GaussianCase

/-! ### `ℚ(√-19)` (manuscript §`S:sqrt19`, l. 5991–6032) -/

namespace Sqrt19

/-- `𝒪 = ℤ[ω]`, `ω = (1+√-19)/2`, `ω² = ω - 5`, as Mathlib's
`QuadraticAlgebra ℤ (-5) 1`. Its norm is `a² + ab + 5b²`. -/
abbrev O19 := QuadraticAlgebra ℤ (-5) 1

/-- `ω`. -/
def ω : O19 := ⟨0, 1⟩

theorem ω_sq : ω * ω = ω - 5 := by
  ext <;> simp [ω] <;> rfl

/-- Manuscript l. 6006: `𝒪^× = {±1}`. -/
theorem units_eq (z : O19) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have hn := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h
    rw [Int.isUnit_iff, QuadraticAlgebra.norm_def] at hn
    obtain ⟨a, b⟩ := z
    simp only at hn
    have hb : b = 0 := by
      rcases hn with hn | hn <;> nlinarith [sq_nonneg (2*a + b), sq_nonneg b]
    subst hb
    have : a = 1 ∨ a = -1 := by
      rcases hn with hn | hn
      · have : a * a = 1 := by linarith
        rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> simp [h]
      · nlinarith [sq_nonneg a]
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- Manuscript l. 6013–6031 (referee S10-07): the bubble centres `ω`, `ω - 1`
have norm `5`, and `ω/2`, `(ω-1)/2` have denominator `2` of norm `4`, so the
radii are `1, 1, 1/2, 1/2`. Here: `N(ω) = N(ω - 1) = 5`, `N(2) = 4`. -/
theorem norms : QuadraticAlgebra.norm ω = 5 ∧ QuadraticAlgebra.norm (ω - 1) = 5 ∧
    QuadraticAlgebra.norm (2 : O19) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [QuadraticAlgebra.norm_def] <;> rfl

end Sqrt19

end CasesSmall.Classical
