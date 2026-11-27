import CliffAuto.Orders.NoZeroDivisors
import CliffAuto.Clifford.Conjugations
import CliffAuto.Clifford.GL2Short
import CliffAuto.Cusps.Completable

/-!
# `eqn:ratios-of-coeffs`: the GCD coefficients have a vector ratio

Manuscript: `cliff-revised-revision-01-auto.tex`, lemma `eqn:ratios-of-coeffs` (lines
3259-3262, proof 3263-3275). The coefficients `c, d` are those of `alg:gcd-coefs`
(lines 3213-3236): from the partial quotients `q_1, …, q_n` of `alg:gcd` (lines 3189-3205),
`c_1 = 1`, `d_1 = -q_n`, `c_{j+1} = d_j`, `d_{j+1} = c_j - d_j q_{n-j}` (`1 ≤ j ≤ n-1`), and
`(c, d) = (c_n, d_n)`, with `(c, d) = (0, 1)` when `n = 0`.

Sign convention: the paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`;
see `CliffAuto.Clifford.Basic`.

## Encoding of the recurrence

`gcdCoeffAux Q n j = (c_j, d_j)` with the uniform start `(c_0, d_0) = (0, 1)` (this is
`r_n = 0 · r_{n-1} + 1 · r_n`); one step of the recurrence from `j = 0` gives the paper's
`(c_1, d_1) = (1, -q_n)`, and `gcdCoeffs Q n = gcdCoeffAux Q n n` is `(c_n, d_n)` for `n ≥ 1`
and `(0, 1)` for `n = 0`, exactly as in `alg:gcd-coefs`.

## Proof used

As printed, except for two shortcuts that avoid the Useful Lemma (`lem:useful`), whose
formalized form needs hypotheses on inverses: for `x, y ∈ C^mon` with `x y^* ∈ Vec`, the
paper's ratio `x⁻¹ y` equals `N(x)⁻¹ · x̄ y`, and `x̄ y ∈ Vec` is `eqn:small`
(`CliffAuto.Clifford.gl2s_small`). Strong anisotropy (`cor:no-zero-divisors`) gives
`N(x) ≠ 0` for `x ≠ 0` (`gl2s_nrd_ne_zero`). That Clifford vectors lie in the Clifford monoid
is `CliffAuto.Cusps.vec_mem_monoid`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The Lean
statements and proofs are AI-generated and checked by the Lean kernel; the fidelity of the
statements to the manuscript has NOT been reviewed by a human. Responsibility for the
mathematics stays with the human authors.
-/

namespace CliffAuto.Orders

open CliffordAlgebra CliffAuto.Clifford

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

/-- The coefficient recurrence of `alg:gcd-coefs` (lines 3218-3232) for partial quotients
`Q 1, …, Q n`: `gcdCoeffAux Q n j = (c_j, d_j)`, with `(c_0, d_0) = (0, 1)` and
`c_{j+1} = d_j`, `d_{j+1} = c_j - d_j Q(n - j)`. -/
def gcdCoeffAux (Q : ℕ → Clf q) (n : ℕ) : ℕ → Clf q × Clf q
  | 0 => (0, 1)
  | j + 1 => ((gcdCoeffAux Q n j).2,
      (gcdCoeffAux Q n j).1 - (gcdCoeffAux Q n j).2 * Q (n - j))

/-- `gcdcoeffs_L(a, b) = (c, d)` of `alg:gcd-coefs` (line 3234), from the partial quotients
`Q 1, …, Q n` of `alg:gcd`. -/
def gcdCoeffs (Q : ℕ → Clf q) (n : ℕ) : Clf q × Clf q := gcdCoeffAux q Q n n

theorem gcdCoeffAux_one (Q : ℕ → Clf q) (n : ℕ) : gcdCoeffAux q Q n 1 = (1, -Q n) := by
  simp [gcdCoeffAux]

theorem gcdCoeffs_zero (Q : ℕ → Clf q) : gcdCoeffs q Q 0 = (0, 1) := rfl

section Main

variable [Module.Finite F W] (h2 : (2 : F) ≠ 0) (ρ : Clf q →ₗ[F] F) (hρ : ρ 1 = 1)
  (hq : IsStronglyAnisotropic q ρ)
include h2 hρ hq

/-- For `x, y ∈ C^mon`, `x ≠ 0`, `x y^* ∈ Vec`: `x` is a unit and `x⁻¹ y ∈ Vec`. -/
theorem inverse_mul_mem_Vec {x y : Clf q} (hx : x ∈ cliffordMonoid q) (hx0 : x ≠ 0)
    (hy : y ∈ cliffordMonoid q) (hxy : x * transpose q y ∈ Vec q) :
    IsUnit x ∧ Ring.inverse x * y ∈ Vec q := by
  obtain ⟨m, hm0, hm⟩ := gl2s_nrd_ne_zero q ρ hq hx hx0
  obtain ⟨m', hm'⟩ := gl2s_bar_mul_self q h2 ρ hρ hq hx
  -- `m = m'`, from `x x̄ x = m x = x m'`
  have hmm : m = m' := by
    have e : (m - m') • x = 0 := by
      rw [sub_smul, ← algebraMap_mul_eq_smul, ← mul_algebraMap_eq_smul, ← hm, ← hm', nrd,
        mul_assoc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hx0)
  have hr : x * (m⁻¹ • bar q x) = 1 := by
    rw [mul_smul_comm]; change m⁻¹ • nrd q x = 1
    rw [hm, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hm0, one_smul]
  have hl : (m⁻¹ • bar q x) * x = 1 := by
    rw [smul_mul_assoc, hm', ← hmm, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hm0, one_smul]
  let u : (Clf q)ˣ := ⟨x, m⁻¹ • bar q x, hr, hl⟩
  have hinv : Ring.inverse x = m⁻¹ • bar q x := by
    change Ring.inverse (u : Clf q) = _
    rw [Ring.inverse_unit]; rfl
  refine ⟨u.isUnit, ?_⟩
  rw [hinv, smul_mul_assoc]
  exact (Vec q).smul_mem _ (gl2s_small q h2 ρ hρ hq hy hxy)

/-- The induction of the proof of `eqn:ratios-of-coeffs` (lines 3265-3274): for `j ≤ n`,
`c_j, d_j ∈ R^mon` and `c_j d_j^* ∈ Vec(K)`. -/
theorem gcdCoeffAux_spec (O : Subring (Clf q)) (Q : ℕ → Clf q) (n : ℕ)
    (hQ : ∀ j, 1 ≤ j → j ≤ n → Q j ∈ O ∧ Q j ∈ Vec q) :
    ∀ j, j ≤ n →
      ((gcdCoeffAux q Q n j).1 ∈ O ∧ (gcdCoeffAux q Q n j).1 ∈ cliffordMonoid q) ∧
      ((gcdCoeffAux q Q n j).2 ∈ O ∧ (gcdCoeffAux q Q n j).2 ∈ cliffordMonoid q) ∧
      (gcdCoeffAux q Q n j).1 * transpose q (gcdCoeffAux q Q n j).2 ∈ Vec q := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⟨O.zero_mem, gl2s_zero_mem_mon q⟩, ⟨O.one_mem, (cliffordMonoid q).one_mem⟩, ?_⟩
    change (0 : Clf q) * transpose q 1 ∈ Vec q
    rw [zero_mul]; exact (Vec q).zero_mem
  | succ j ih =>
    intro hj
    obtain ⟨⟨hcO, hcM⟩, ⟨hdO, hdM⟩, hcd⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hxO, hxV⟩ := hQ (n - j) (by omega) (by omega)
    set c := (gcdCoeffAux q Q n j).1
    set d := (gcdCoeffAux q Q n j).2
    set x := Q (n - j)
    have hstep : gcdCoeffAux q Q n (j + 1) = (d, c - d * x) := rfl
    rw [hstep]
    -- `d c^* = (c d^*)^* ∈ Vec`
    have hdc : d * transpose q c ∈ Vec q := by
      have := transpose_mem_Vec q hcd
      rwa [transpose_mul, transpose_transpose] at this
    refine ⟨⟨hdO, hdM⟩, ⟨O.sub_mem hcO (O.mul_mem hdO hxO), ?_⟩, ?_⟩
    · -- `d_{j+1} ∈ K^mon`
      by_cases hd0 : d = 0
      · rw [hd0, zero_mul, sub_zero]; exact hcM
      obtain ⟨-, hv⟩ := inverse_mul_mem_Vec q h2 ρ hρ hq hdM hd0 hcM hdc
      have hdu : IsUnit d := (inverse_mul_mem_Vec q h2 ρ hρ hq hdM hd0 hcM hdc).1
      have e : c - d * x = d * (Ring.inverse d * c - x) := by
        rw [mul_sub, Ring.mul_inverse_cancel_left d c hdu]
      rw [e]
      exact (cliffordMonoid q).mul_mem hdM
        (CliffAuto.Cusps.vec_mem_monoid q ((Vec q).sub_mem hv hxV))
    · -- `c_{j+1} d_{j+1}^* = (c_j d_j^*)^* - d_j q^* d_j^* ∈ Vec`
      rw [map_sub, transpose_mul, mul_sub, ← mul_assoc]
      exact (Vec q).sub_mem hdc (hdM.2 _ (transpose_mem_Vec q hxV))

/-- `eqn:ratios-of-coeffs` (`cliff-revised-revision-01-auto.tex`, lines 3259-3262):

"For `c` and `d`, as above with `ca+db=\gcd_L(a,b)`, we have `c,d ∈ R^mon` and
`cd^* ∈ Vec(K)`. In particular, `c^{-1}d` is a vector if `c ≠ 0`."

Here `(c, d) = gcdCoeffs q Q n` is the output of `alg:gcd-coefs` for the partial quotients
`Q 1, …, Q n` of `alg:gcd`, `R^mon = O ∩ K^mon`, and `c⁻¹` is `Ring.inverse c`; the theorem
also records that `c` is invertible when `c ≠ 0`.

Divergences:
* `K = Clf(W,q)` over an arbitrary field `F` with `2 ≠ 0` and `W` finite-dimensional, rather
  than a rational Clifford algebra; the order `R` is replaced by an arbitrary subring
  `O ⊆ K` (no order or `*`-stability hypothesis is needed), with `R^mon := O ∩ K^mon`.
* `alg:gcd`'s standing hypothesis "0 is the only zero-divisor in `R^mon`" is replaced by strong
  anisotropy of `(W,q)` (for a scalar part `ρ`, as in `CliffAuto.Orders.NoZeroDivisors`),
  which is how the paper supplies it (`cor:no-zero-divisors`, `rem:still-vec`).
* Generalization: the quotients `Q j` are only assumed to lie in `O ∩ Vec(K)` for
  `1 ≤ j ≤ n` (the paper notes `q_j ∈ Vec(K)` at line 3206); they need not come from a run of
  the division algorithm, and the identity `ca + db = gcd_L(a,b)` (the content of
  `alg:gcd-coefs`, not of this lemma) is neither assumed nor used. -/
theorem ratios_of_coeffs (O : Subring (Clf q)) (Q : ℕ → Clf q) (n : ℕ)
    (hQ : ∀ j, 1 ≤ j → j ≤ n → Q j ∈ O ∧ Q j ∈ Vec q) :
    ((gcdCoeffs q Q n).1 ∈ O ∧ (gcdCoeffs q Q n).1 ∈ cliffordMonoid q) ∧
    ((gcdCoeffs q Q n).2 ∈ O ∧ (gcdCoeffs q Q n).2 ∈ cliffordMonoid q) ∧
    (gcdCoeffs q Q n).1 * transpose q (gcdCoeffs q Q n).2 ∈ Vec q ∧
    ((gcdCoeffs q Q n).1 ≠ 0 →
      IsUnit (gcdCoeffs q Q n).1 ∧
        Ring.inverse (gcdCoeffs q Q n).1 * (gcdCoeffs q Q n).2 ∈ Vec q) := by
  obtain ⟨⟨hcO, hcM⟩, ⟨hdO, hdM⟩, hcd⟩ := gcdCoeffAux_spec q h2 ρ hρ hq O Q n hQ n le_rfl
  exact ⟨⟨hcO, hcM⟩, ⟨hdO, hdM⟩, hcd,
    fun hc0 => inverse_mul_mem_Vec q h2 ρ hρ hq hcM hc0 hdM hcd⟩

end Main

end CliffAuto.Orders
