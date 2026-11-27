import CliffAuto.Intro

/-!
# `thm:mcinroy-correction`: the degeneracy clause for an arbitrary integral form `q`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:mcinroy-correction` (line 788):

> Here `Spin_Q` is the group functor of Definition `defn:spin`; at the primes dividing
> `2d_1⋯d_{n-1}` the form `Q` is degenerate, and there `Spin_Q` is not the spin group of a
> non-degenerate quadratic space in the sense of [Conrad2014, Appendix C].

`CliffAuto/Intro.lean` (`bigQ_degenerate`) proves the "degenerate" part (as polar-degeneracy) only for diagonal
`q = d_1 y_1^2 + ⋯ + d_{n-1} y_{n-1}^2`, because the theorem never defines `d_1, …, d_{n-1}` for
a non-diagonal `q`. This file proves the clause for every integral `q`, as an equivalence:

* `polar_qR`: the polar form of `q_R(x) = Σ M_{ij} x_i x_j` is `y ⬝ (M + Mᵀ) x`.
* `polar_bigQ`: the polar form of `Q = x^2 - yz + q`.
* `bigQ_degenerate_iff`: for every integer matrix `M` and prime `p`, the reduction `Q_{𝔽_p}` has a
  nonzero vector in the radical of its polar bilinear form if and only if
  `p ∣ 2 · det(M + Mᵀ)`.
* `bigQ_degenerate_general`: the clause as printed, with `d_1⋯d_{n-1}` read as `det(M + Mᵀ)`.
* `two_mul_det_diagonal_dvd_iff`: for diagonal `M = diag(d)` this reading gives exactly the
  printed primes, `p ∣ 2 det(M + Mᵀ) ↔ p ∣ 2 d_1⋯d_{n-1}`, so `bigQ_degenerate` is recovered.

Divergences: "degenerate" is read, as in `Intro.lean`, as polar-degenerate: "the polar bilinear form of `Q_{𝔽_p}`
has a nonzero radical vector". The undefined product `d_1⋯d_{n-1}` is read as `det(M + Mᵀ)`, the
determinant of the Gram matrix of the polar form of `q`; this is `2^{n-1} d_1⋯d_{n-1}` in the
diagonal case, and the factor `2^{n-1}` does not change the set of primes dividing `2·(…)`.
The Conrad clause ("there `Spin_Q` is not the spin group of a non-degenerate quadratic space")
is NOT formalized: Conrad's notion is not in Mathlib. Polar-degeneracy is weaker than failure of `QuadraticMap.Nondegenerate` (Knus/EKM) at `p = 2`; the exact criterion is in `McInroyNondegenerate.lean`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code, NIGHT-QUEUE item 7) on 2026-11-12, working for Taylor Dupuy. All Lean statements and
proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity of the
statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Representability.McInroyDegenerate

open CliffAuto.Clifford CliffAuto.Intro Matrix

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The polar form of `q_R(x) = Σ_{i,j} M_{ij} x_i x_j` is `(x, y) ↦ y ⬝ ((M + Mᵀ) x)`. -/
theorem polar_qR (R : Type*) [CommRing R] (x y : Fin m → R) :
    QuadraticMap.polar (qR M R) x y = y ⬝ᵥ ((M + Mᵀ).map (Int.castRingHom R) *ᵥ x) := by
  set B := M.map (Int.castRingHom R)
  have hB : (M + Mᵀ).map (Int.castRingHom R) = B + Bᵀ := by
    ext i j; simp [B]
  have hswap : x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (Bᵀ *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [qR, LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply',
    Matrix.toLinearMap₂'_apply', hB, Matrix.add_mulVec, dotProduct_add, hswap, add_comm]

/-- The polar form of the paper's `Q = x^2 - yz + q` on `W_Q = (R^m × (R × R)) × R`. -/
theorem polar_bigQ (R : Type*) [CommRing R] (v w : ((Fin m → R) × (R × R)) × R) :
    QuadraticMap.polar (bigQ M R) v w =
      2 * v.2 * w.2 - (v.1.2.1 * w.1.2.2 + w.1.2.1 * v.1.2.2) +
        QuadraticMap.polar (qR M R) v.1.1 w.1.1 := by
  simp only [QuadraticMap.polar, bigQ_apply, Prod.fst_add, Prod.snd_add]
  ring

/-- **Degeneracy of `Q` for an arbitrary integral `q`.** For every integer matrix `M` (so `q`
is any `m`-ary quadratic form over `ℤ`, `exists_matrix_qR`) and every prime `p`, the reduction
`Q_{𝔽_p}` of `Q = x^2 - yz + q` has a nonzero radical vector for its polar bilinear form if and
only if `p ∣ 2 · det(M + Mᵀ)`. -/
theorem bigQ_degenerate_iff (p : ℕ) [hp : Fact p.Prime] :
    (∃ v : ((Fin m → ZMod p) × (ZMod p × ZMod p)) × ZMod p, v ≠ 0 ∧
      ∀ w, QuadraticMap.polar (bigQ M (ZMod p)) v w = 0) ↔
      (p : ℤ) ∣ 2 * (M + Mᵀ).det := by
  set A := (M + Mᵀ).map (Int.castRingHom (ZMod p))
  have hdet : ((2 * (M + Mᵀ).det : ℤ) : ZMod p) = 2 * A.det := by
    rw [Int.cast_mul, Int.cast_ofNat]
    congr 1
    exact (Int.castRingHom (ZMod p)).map_det (M + Mᵀ)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hdet]
  constructor
  · rintro ⟨v, hv0, hv⟩
    have h2 : 2 * v.2 = 0 := by
      have := hv ((0, (0, 0)), 1)
      rw [polar_bigQ, polar_qR] at this
      simpa using this
    have hy : v.1.2.2 = 0 := by
      have := hv ((0, (1, 0)), 0)
      rw [polar_bigQ, polar_qR] at this
      simpa using this
    have hz : v.1.2.1 = 0 := by
      have := hv ((0, (0, 1)), 0)
      rw [polar_bigQ, polar_qR] at this
      simpa using this
    have hA : A *ᵥ v.1.1 = 0 := by
      funext i
      have := hv ((Pi.single i 1, (0, 0)), 0)
      rw [polar_bigQ, polar_qR] at this
      simpa [A, single_dotProduct] using this
    by_cases hu : v.1.1 = 0
    · have hx : v.2 ≠ 0 := by
        intro hx
        apply hv0
        ext <;> simp_all
      have : (2 : ZMod p) = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact h
        · exact absurd h hx
      rw [this, zero_mul]
    · have : A.det = 0 := (Matrix.exists_mulVec_eq_zero_iff).1 ⟨v.1.1, hu, hA⟩
      rw [this, mul_zero]
  · intro h
    rcases mul_eq_zero.1 h with h2 | hd
    · refine ⟨((0, (0, 0)), 1), by simp [Prod.ext_iff], fun w => ?_⟩
      rw [polar_bigQ, polar_qR]
      simp [h2]
    · obtain ⟨u, hu0, hu⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hd
      refine ⟨((u, (0, 0)), 0), ?_, fun w => ?_⟩
      · intro h0
        exact hu0 (congrArg (fun v => v.1.1) h0)
      · rw [polar_bigQ, polar_qR]
        change _ - _ + w.1.1 ⬝ᵥ (A *ᵥ u) = 0
        simp [hu]

/-- **`thm:mcinroy-correction`, degeneracy clause, for every integral `q`** (auto tex line 788):
at every prime `p ∣ 2 d_1⋯d_{n-1}`, with `d_1⋯d_{n-1}` read as `det(M + Mᵀ)`, the form `Q_{𝔽_p}`
is polar-degenerate. See the module docstring for the reading of the undefined `d_i`. -/
theorem bigQ_degenerate_general (p : ℕ) [Fact p.Prime] (hdvd : (p : ℤ) ∣ 2 * (M + Mᵀ).det) :
    ∃ v : ((Fin m → ZMod p) × (ZMod p × ZMod p)) × ZMod p, v ≠ 0 ∧
      ∀ w, QuadraticMap.polar (bigQ M (ZMod p)) v w = 0 :=
  (bigQ_degenerate_iff M p).2 hdvd

/-- For diagonal `q`, the reading `d_1⋯d_{n-1} := det(M + Mᵀ)` gives exactly the printed primes:
`p ∣ 2 det(diag d + diag d) ↔ p ∣ 2 d_1 ⋯ d_m`. -/
theorem two_mul_det_diagonal_dvd_iff (d : Fin m → ℤ) (p : ℕ) [hp : Fact p.Prime] :
    (p : ℤ) ∣ 2 * (Matrix.diagonal d + (Matrix.diagonal d)ᵀ).det ↔ (p : ℤ) ∣ 2 * ∏ i, d i := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hdet : (Matrix.diagonal d + (Matrix.diagonal d)ᵀ).det = 2 ^ m * ∏ i, d i := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_add, Matrix.det_diagonal,
      Finset.prod_congr rfl (fun i _ => (two_mul (d i)).symm), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hdet]
  constructor
  · intro h
    rcases hpZ.dvd_or_dvd h with h2 | h'
    · exact dvd_mul_of_dvd_left h2 _
    · rcases hpZ.dvd_or_dvd h' with h2m | hprod
      · exact dvd_mul_of_dvd_left (hpZ.dvd_of_dvd_pow h2m) _
      · exact dvd_mul_of_dvd_right hprod _
  · intro h
    rcases hpZ.dvd_or_dvd h with h2 | hprod
    · exact dvd_mul_of_dvd_left h2 _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hprod _) _

/-- The diagonal case `bigQ_degenerate` of `Intro.lean`, recovered from the general one. -/
theorem bigQ_degenerate_diagonal (d : Fin m → ℤ) (p : ℕ) [Fact p.Prime]
    (hdvd : (p : ℤ) ∣ 2 * ∏ i, d i) :
    ∃ v : ((Fin m → ZMod p) × (ZMod p × ZMod p)) × ZMod p, v ≠ 0 ∧
      ∀ w, QuadraticMap.polar (bigQ (Matrix.diagonal d) (ZMod p)) v w = 0 :=
  bigQ_degenerate_general _ p ((two_mul_det_diagonal_dvd_iff d p).2 hdvd)

end CliffAuto.Representability.McInroyDegenerate
