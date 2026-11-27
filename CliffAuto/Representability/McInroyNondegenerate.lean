import CliffAuto.Representability.McInroyTwo
import CliffAuto.Representability.McInroySpinKernelCorankOne
import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# `thm:mcinroy-correction` with the regular (EKM/Knus) notion of non-degeneracy

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:mcinroy-correction` (label line 788, statement lines 789-790):

> Here `Spin_Q` is the group functor of Definition `defn:spin`; at the primes dividing
> `2d_1⋯d_{n-1}` the form `Q` is degenerate, and there `Spin_Q` is not the spin group of a
> non-degenerate quadratic space in the sense of [Conrad2014, Appendix C].

Following Taylor's instruction (NIGHT-QUEUE item 60), "non-degenerate" is read in the
characteristic-free sense of Knus (regular quadratic forms), as formalized in Mathlib:
`QuadraticMap.Nondegenerate` (`Mathlib/LinearAlgebra/QuadraticForm/Radical.lean`, citing
Elman–Karpenko–Merkurjev, Ch. II §7): the quadratic radical
`{v | Q v = 0, B(v, ·) = 0}` is `0`, and the polar radical `{v | B(v, ·) = 0}` has rank `≤ 1`.
Conrad's Appendix C is NOT used.

Conventions as in `McInroyDegenerate`/`McInroySpinDegenerate`/`McInroyTwo`: `q = q_M`,
`q_M(x) = Σ M_{ij} x_i x_j` for an integer `m × m` matrix `M` (`m = n - 1`);
`Q = bigQ M = x^2 - yz + q_M` on `W = (R^m × (R × R)) × R` (rank `m + 3 = n + 2`); the paper's
`Clf(Q_{𝔽_p})` is `CliffordAlgebra (Qp M p)` with `Qp M p = -Q_{𝔽_p}`; `Spin_Q(𝔽_p)` is
`glgSpin (Qp M p)` (`defn:spin`).

## Results

* `nondegenerate_neg_iff`: `(-Q).Nondegenerate ↔ Q.Nondegenerate` (so the sign convention of
  `Qp` is irrelevant).
* `nondegenerate_iff` (**the criterion, every prime `p`, including `2`**):
  `(Qp M p).Nondegenerate ↔ ¬ p ∣ det(M + Mᵀ)`; `bigQ_nondegenerate_iff`: the same for
  `Q_{𝔽_p}` itself.
  - `p` odd (`nondegenerate_iff_of_ne_two`): here `Nondegenerate ↔ radical = ⊥`, and the
    radical is the polar radical, so this is `McInroyDegenerate.bigQ_degenerate_iff`.
  - `p = 2` (`nondegenerate_two_iff`): if `2 ∣ det`, the isotropic polar-radical vector of
    `McInroyTwo.isotropic_radical_iff` lies in the quadratic radical; if `det` is odd, the polar
    radical is `{0, e_x}` (`McInroyTwo.radical_of_odd`), of rank `1`, and `Q(e_x) ≠ 0`.
  - Parity of the rank (`nondegenerate_two_iff_even`, `finrank_Wp`): at `2`,
    `Nondegenerate ↔ m even ∧ det(M + Mᵀ) odd`; `W` has rank `m + 3`, so `Q_{𝔽_2}` is never
    regular in even rank `n + 2`, and in odd rank it is regular iff `det(M + Mᵀ)` is odd.
* The prime set. `not_nondegenerate_iff`: the primes where `Q_{𝔽_p}` is not regular are
  exactly the primes dividing `det(M + Mᵀ)`. With `d_1⋯d_{n-1}` read as `det(M + Mᵀ)` (as in
  `McInroyDegenerate`):
  - `printed_dvd_iff`: `p ∣ 2 det ↔ p ∣ det ∨ p = 2`;
  - `printed_wrong_iff`: the printed set contains a regular prime iff that prime is `2` and
    `det(M + Mᵀ)` is odd (possible only for `m` even);
  - `printed_correct_iff`: the printed set is exactly the set of non-regular primes iff
    `2 ∣ det(M + Mᵀ)`;
  - `diagonal_not_nondegenerate_iff`: for diagonal `q = Σ d_i y_i^2` with `m ≥ 1`, the
    non-regular primes are exactly the printed `p ∣ 2 d_1⋯d_{n-1}`;
  - `nondegenerate_of_m_eq_zero`: for `m = 0` (`n = 1`, `q = 0`) every `Q_{𝔽_p}` is regular,
    though `2` divides the printed `2 · (empty product)`;
  - `Meis_nondegenerate_two`, `Meis_not_nondegenerate_iff`: for the positive definite
    `q = y₁² + y₁y₂ + y₂²` (`det(M + Mᵀ) = 3`), `Q_{𝔽_2}` IS regular although `2` is printed,
    and the only non-regular prime is `3`.
* The corrected clause (proxies for "not the spin group of a regular quadratic space"):
  - `mcinroy_correction_unipotent`: at EVERY prime `p` where `Q_{𝔽_p}` is not regular,
    `Spin_Q(𝔽_p)` contains `g = 1 + ι(r)ι(w)` with `r ≠ 0` in the quadratic radical, `g ≠ 1`,
    `(g - 1)^2 = 0`, acting on `W` by a nontrivial transvection, and `g ∈` Mathlib's
    `spinGroup`.
  - `mcinroy_correction_kernel_two`: at `p = 2` with `Q_{𝔽_2}` not regular, the vector action
    of `Spin_Q(𝔽_2)` has kernel strictly larger than `μ₂(𝔽_2) = {±1} = {1}`.
  - `mcinroy_correction_kernel_odd_iff`: at odd `p` with `Q_{𝔽_p}` not regular, the kernel is
    strictly larger than `{±1}` IF AND ONLY IF `(M + Mᵀ) mod p` has corank `≥ 2`. So the kernel
    clause is false at odd primes of corank `1`.

## Divergences

* "Non-degenerate" means `QuadraticMap.Nondegenerate` (EKM/Knus regularity), not Conrad's
  Appendix C, per Taylor's instruction. No comparison with Conrad is proved.
* `d_1⋯d_{n-1}` is undefined for non-diagonal `q` and is read as `det(M + Mᵀ)` (the Gram
  determinant of the polar form of `q`, `= 2^{n-1} d_1⋯d_{n-1}` for diagonal `q`). Unformalized
  remark: the Gram determinant of the polar form of `Q` is `-2 det(M + Mᵀ)`, so the uniform
  invariant `det(M + Mᵀ)` is the half-discriminant of `Q` (rank `n + 2`, up to sign).
* "Integral" is read as "given by an integer matrix" (as in `Intro.lean`). For classically
  integral `q` (even cross terms) with `m ≥ 1`, `2 ∣ det(M + Mᵀ)` and the printed set is correct.
* "`Spin_Q` is not the spin group of a regular quadratic space" is NOT formalized as a
  statement about group schemes. It is replaced by the structural proxies above, on
  `𝔽_p`-points. No converse is claimed: it is NOT proved that `Spin_Q ⊗ 𝔽_p` is the spin group
  of a regular space when `Q_{𝔽_p}` is regular.

## Suggested manuscript correction (not applied; the tex is read-only)

Replace "at the primes dividing `2d_1⋯d_{n-1}` the form `Q` is degenerate" by "at the primes
`p` dividing `det(M + Mᵀ)` (for diagonal `q` with `n ≥ 2`: `p ∣ 2d_1⋯d_{n-1}`) the form
`Q_{𝔽_p}` is not regular in the sense of [Knus]/[EKM, §7]", and cite Knus rather than Conrad.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 60) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

namespace CliffAuto.Representability.McInroyNondegenerate

open CliffAuto.Intro CliffAuto.Representability.McInroyDegenerate
  CliffAuto.Representability.McInroySpinDegenerate CliffAuto.Representability.McInroyTwo Matrix

section General

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V)

theorem mem_ker_polarBilin_iff {x : V} :
    x ∈ (QuadraticMap.polarBilin Q).ker ↔ ∀ y, QuadraticMap.polar Q x y = 0 := by
  simp [LinearMap.mem_ker, LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply]

theorem mem_radical_iff_polar {x : V} :
    x ∈ Q.radical ↔ Q x = 0 ∧ ∀ y, QuadraticMap.polar Q x y = 0 := by
  rw [← mem_ker_polarBilin_iff, LinearMap.mem_ker]
  rfl

theorem polar_neg_eq (x y : V) :
    QuadraticMap.polar (-Q) x y = -QuadraticMap.polar Q x y := by
  simp only [QuadraticMap.polar, _root_.neg_apply]; ring

theorem radical_neg : (-Q).radical = Q.radical := by
  ext x
  rw [mem_radical_iff_polar, mem_radical_iff_polar]
  simp only [polar_neg_eq, neg_eq_zero, _root_.neg_apply]

theorem ker_polarBilin_neg :
    (QuadraticMap.polarBilin (-Q)).ker = (QuadraticMap.polarBilin Q).ker := by
  ext x
  rw [mem_ker_polarBilin_iff, mem_ker_polarBilin_iff]
  simp only [polar_neg_eq, neg_eq_zero]

/-- Regularity does not depend on the sign of the form. -/
theorem nondegenerate_neg_iff : (-Q).Nondegenerate ↔ Q.Nondegenerate := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [radical_neg] at h1, by rwa [ker_polarBilin_neg] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [radical_neg], by rwa [ker_polarBilin_neg]⟩

end General

section Criterion

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

theorem dvd_two_mul_iff_of_ne_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ} :
    (p : ℤ) ∣ 2 * a ↔ (p : ℤ) ∣ a := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  refine ⟨fun h => (hpZ.dvd_or_dvd h).resolve_left ?_, fun h => dvd_mul_of_dvd_right h _⟩
  intro h2
  have : p ∣ 2 := by exact_mod_cast h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- **Criterion at odd `p`.** -/
theorem nondegenerate_iff_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Qp M p).Nondegenerate ↔ ¬ (p : ℤ) ∣ (M + Mᵀ).det := by
  have : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod p hp2)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    ← dvd_two_mul_iff_of_ne_two hp2, ← bigQ_degenerate_iff M p, Submodule.eq_bot_iff]
  simp only [mem_ker_polarBilin_iff, polar_Qp, neg_eq_zero]
  constructor
  · rintro h ⟨v, hv0, hv⟩
    exact hv0 (h v hv)
  · intro h v hv
    by_contra hv0
    exact h ⟨v, hv0, hv⟩

theorem exVec_ne_zero : (exVec : Wp (m := m) 2) ≠ 0 := by
  intro h
  have := congrArg Prod.snd h
  simp [exVec] at this

/-- **Criterion at `p = 2`.** -/
theorem nondegenerate_two_iff : (Qp M 2).Nondegenerate ↔ ¬ (2 : ℤ) ∣ (M + Mᵀ).det := by
  constructor
  · intro h hdvd
    obtain ⟨r, hr0, hr, hQ⟩ := (isotropic_radical_iff M).2 hdvd
    exact hr0 ((Submodule.eq_bot_iff _).1 h.radical_eq_bot r
      ((mem_radical_iff_polar _).2 ⟨hQ, hr⟩))
  · intro hodd
    have hker : (QuadraticMap.polarBilin (Qp M 2)).ker ≤ ZMod 2 ∙ (exVec : Wp (m := m) 2) := by
      intro v hv
      rcases radical_of_odd M hodd v ((mem_ker_polarBilin_iff _).1 hv) with h | h
      · rw [h]; exact Submodule.zero_mem _
      · rw [h]; exact Submodule.mem_span_singleton_self _
    refine ⟨(Submodule.eq_bot_iff _).2 fun v hv => ?_,
      (rank_submodule_le_one_iff' _).2 ⟨exVec, hker⟩⟩
    obtain ⟨hQ, hv⟩ := (mem_radical_iff_polar _).1 hv
    rcases radical_of_odd M hodd v hv with h | h
    · exact h
    · rw [h, Qp_exVec] at hQ
      exact absurd hQ one_ne_zero

/-- **`thm:mcinroy-correction`, regular (EKM/Knus) reading, the criterion.** For every integer
matrix `M` and EVERY prime `p` (including `2`), the reduction `Q_{𝔽_p}` of `Q = x^2 - yz + q_M`
(here in the sign convention `Qp M p = -Q_{𝔽_p}`) is non-degenerate in the sense of Mathlib's
`QuadraticMap.Nondegenerate` iff `p ∤ det(M + Mᵀ)`. -/
theorem nondegenerate_iff (p : ℕ) [Fact p.Prime] :
    (Qp M p).Nondegenerate ↔ ¬ (p : ℤ) ∣ (M + Mᵀ).det := by
  by_cases hp2 : p = 2
  · subst hp2
    exact_mod_cast nondegenerate_two_iff M
  · exact nondegenerate_iff_of_ne_two M hp2

/-- The criterion for `Q_{𝔽_p} = x^2 - yz + q_M` itself. -/
theorem bigQ_nondegenerate_iff (p : ℕ) [Fact p.Prime] :
    (bigQ M (ZMod p)).Nondegenerate ↔ ¬ (p : ℤ) ∣ (M + Mᵀ).det := by
  rw [← nondegenerate_neg_iff]
  exact nondegenerate_iff M p

theorem finrank_Wp (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (Wp (m := m) p) = m + 3 := by
  simp [Module.finrank_prod]

/-- **Parity of the rank at `2`.** `Q_{𝔽_2}` (rank `m + 3`, `finrank_Wp`) is regular iff `m` is
even (odd rank) and `det(M + Mᵀ)` is odd. -/
theorem nondegenerate_two_iff_even :
    (Qp M 2).Nondegenerate ↔ Even m ∧ ¬ (2 : ℤ) ∣ (M + Mᵀ).det := by
  rw [nondegenerate_two_iff]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rcases Nat.even_or_odd m with he | ho
  · exact he
  · exact absurd (two_dvd_det_of_odd M ho) h

end Criterion

section PrimeSet

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The non-regular primes are exactly the primes dividing `det(M + Mᵀ)`. -/
theorem not_nondegenerate_iff (p : ℕ) [Fact p.Prime] :
    ¬ (Qp M p).Nondegenerate ↔ (p : ℤ) ∣ (M + Mᵀ).det := by
  rw [nondegenerate_iff, not_not]

/-- The printed prime set, with `d_1⋯d_{n-1} = det(M + Mᵀ)`, is the correct set plus `2`. -/
theorem printed_dvd_iff (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ 2 * (M + Mᵀ).det ↔ (p : ℤ) ∣ (M + Mᵀ).det ∨ p = 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    simp
  · rw [dvd_two_mul_iff_of_ne_two hp2]
    simp [hp2]

/-- **Where the printed prime set is wrong.** A printed prime `p ∣ 2 det(M + Mᵀ)` at which
`Q_{𝔽_p}` is regular exists exactly when `p = 2` and `det(M + Mᵀ)` is odd. -/
theorem printed_wrong_iff (p : ℕ) [Fact p.Prime] :
    ((p : ℤ) ∣ 2 * (M + Mᵀ).det ∧ (Qp M p).Nondegenerate) ↔
      (p = 2 ∧ ¬ (2 : ℤ) ∣ (M + Mᵀ).det) := by
  rw [nondegenerate_iff, printed_dvd_iff]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · subst h; exact ⟨rfl, by exact_mod_cast h'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨Or.inr rfl, by exact_mod_cast h⟩

/-- **Where the printed prime set is right.** The printed primes `p ∣ 2 det(M + Mᵀ)` are exactly
the primes where `Q_{𝔽_p}` is not regular iff `2 ∣ det(M + Mᵀ)`. -/
theorem printed_correct_iff :
    (∀ (p : ℕ) [Fact p.Prime], ((p : ℤ) ∣ 2 * (M + Mᵀ).det ↔ ¬ (Qp M p).Nondegenerate)) ↔
      (2 : ℤ) ∣ (M + Mᵀ).det := by
  constructor
  · intro h
    have := (h 2).1 (dvd_mul_right _ _)
    rw [not_nondegenerate_iff] at this
    exact_mod_cast this
  · intro h2 p _
    rw [not_nondegenerate_iff, printed_dvd_iff]
    refine ⟨?_, Or.inl⟩
    rintro (h | rfl)
    · exact h
    · exact_mod_cast h2

/-- For diagonal `q = d_1 y_1^2 + ⋯ + d_m y_m^2` with `m ≥ 1`, the non-regular primes are
exactly the printed primes `p ∣ 2 d_1⋯d_m`. -/
theorem diagonal_not_nondegenerate_iff (d : Fin m → ℤ) (hm : 0 < m) (p : ℕ) [Fact p.Prime] :
    ¬ (Qp (Matrix.diagonal d) p).Nondegenerate ↔ (p : ℤ) ∣ 2 * ∏ i, d i := by
  rw [not_nondegenerate_iff, ← two_mul_det_diagonal_dvd_iff, printed_dvd_iff]
  have h2 := two_dvd_det_diagonal d hm
  refine ⟨Or.inl, ?_⟩
  rintro (h | rfl)
  · exact h
  · exact_mod_cast h2

/-- For `m = 0` (`n = 1`, `q = 0`), every `Q_{𝔽_p} = x^2 - yz` is regular, although `2` divides
the printed `2 · (empty product) = 2`. -/
theorem nondegenerate_of_m_eq_zero (M : Matrix (Fin 0) (Fin 0) ℤ) (p : ℕ) [hp : Fact p.Prime] :
    (Qp M p).Nondegenerate := by
  rw [nondegenerate_iff, Matrix.det_isEmpty]
  intro h
  have : p ∣ 1 := by exact_mod_cast h
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)

/-- **The counterexample to the printed set at `2`.** For the positive definite
`q = y₁² + y₁y₂ + y₂²`, `2` is printed (`2 ∣ 2 det(M + Mᵀ) = 6`) but `Q_{𝔽_2}` is regular. -/
theorem Meis_nondegenerate_two :
    (qR Meis ℝ).PosDef ∧ (2 : ℤ) ∣ 2 * (Meis + Meisᵀ).det ∧ (Qp Meis 2).Nondegenerate := by
  refine ⟨qR_Meis_posDef, dvd_mul_right _ _, (nondegenerate_two_iff Meis).2 ?_⟩
  rw [det_Meis]; decide

/-- For `q = y₁² + y₁y₂ + y₂²` the only non-regular prime is `3`. -/
theorem Meis_not_nondegenerate_iff (p : ℕ) [hp : Fact p.Prime] :
    ¬ (Qp Meis p).Nondegenerate ↔ p = 3 := by
  rw [not_nondegenerate_iff, det_Meis]
  constructor
  · intro h
    have : p ∣ 3 := by exact_mod_cast h
    exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this
  · rintro rfl; exact dvd_refl _

end PrimeSet

section Clause

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- **`thm:mcinroy-correction`, corrected clause (unipotent proxy), every prime.** At every prime
`p` where `Q_{𝔽_p}` is not regular (`QuadraticMap.Nondegenerate`), equivalently `p ∣ det(M+Mᵀ)`,
there is `r ≠ 0` in the quadratic radical (polar-radical and `Q r = 0`) and `w` such that
`g = 1 + ι(r)ι(w) ∈ Spin_Q(𝔽_p)` is `≠ 1`, unipotent (`(g - 1)^2 = 0`), acts on `W` by a
nontrivial transvection `v ↦ v + B(w, v) r`, and lies in Mathlib's `spinGroup`. This is a PROXY
for "`Spin_Q` is not the spin group of a regular quadratic space"; no converse is claimed. -/
theorem mcinroy_correction_unipotent (p : ℕ) [Fact p.Prime] (h : ¬ (Qp M p).Nondegenerate) :
    ∃ r w : Wp (m := m) p, r ≠ 0 ∧ (∀ v, QuadraticMap.polar (Qp M p) r v = 0) ∧
      Qp M p r = 0 ∧
      gElt (Qp M p) r w ∈ glgSpin (Qp M p) ∧
      gElt (Qp M p) r w ≠ 1 ∧
      (gElt (Qp M p) r w - 1) * (gElt (Qp M p) r w - 1) = 0 ∧
      (∀ v, gElt (Qp M p) r w * ι (Qp M p) v * reverse (gElt (Qp M p) r w) =
        ι (Qp M p) (v + QuadraticMap.polar (Qp M p) w v • r)) ∧
      (∃ v, v + QuadraticMap.polar (Qp M p) w v • r ≠ v) ∧
      gElt (Qp M p) r w ∈ spinGroup (Qp M p) := by
  rw [not_nondegenerate_iff] at h
  by_cases hp2 : p = 2
  · subst hp2
    exact mcinroy_two_unipotent M (by exact_mod_cast h)
  · obtain ⟨r, w, a, b, c, d, e, -, f, g, i, j⟩ := mcinroy_spin_unipotent M p hp2 h
    exact ⟨r, w, a, b, c, d, e, f, g, i, j⟩

theorem neg_one_eq_one_two : (-1 : CliffordAlgebra (Qp M 2)) = 1 := by
  calc (-1 : CliffordAlgebra (Qp M 2)) = algebraMap (ZMod 2) _ (-1) := by rw [map_neg, map_one]
    _ = algebraMap (ZMod 2) _ 1 := by rw [show (-1 : ZMod 2) = 1 from rfl]
    _ = 1 := map_one _

/-- **Corrected clause, kernel, `p = 2`.** If `Q_{𝔽_2}` is not regular, `Spin_Q(𝔽_2)` contains
`g ∉ μ₂(𝔽_2) = {±1}` commuting with every vector. -/
theorem mcinroy_correction_kernel_two (h : ¬ (Qp M 2).Nondegenerate) :
    ∃ g ∈ glgSpin (Qp M 2), g ≠ 1 ∧ g ≠ -1 ∧ ∀ v, g * ι (Qp M 2) v = ι (Qp M 2) v * g := by
  rw [nondegenerate_two_iff, not_not] at h
  obtain ⟨g, hg, h1, hc⟩ := mcinroy_two_kernel M h
  exact ⟨g, hg, h1, by rwa [neg_one_eq_one_two], hc⟩

/-- **Corrected clause, kernel, odd `p`: exact statement.** If `p` is odd and `Q_{𝔽_p}` is not
regular, `Spin_Q(𝔽_p)` contains `g ∉ {±1}` commuting with every vector IF AND ONLY IF
`(M + Mᵀ) mod p` has two independent null vectors (corank `≥ 2`). In corank `1` the kernel of
the vector action is `{±1}` (`McInroySpinKernelCorankOne`), so the kernel clause fails there. -/
theorem mcinroy_correction_kernel_odd_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h : ¬ (Qp M p).Nondegenerate) :
    (∃ g ∈ glgSpin (Qp M p), g ≠ 1 ∧ g ≠ -1 ∧ ∀ v, g * ι (Qp M p) v = ι (Qp M p) v * g) ↔
      ∃ u₁ u₂ : Fin m → ZMod p, (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u₁ = 0 ∧
        (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u₂ = 0 ∧ u₁ ≠ 0 ∧
        u₂ ∉ Submodule.span (ZMod p) {u₁} := by
  rw [not_nondegenerate_iff] at h
  constructor
  · rintro ⟨g, hg, h1, hm1, hc⟩
    by_contra hno
    obtain ⟨u, hu0, hu⟩ := exists_radical M p h
    have hcorank : ∀ v, (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ v = 0 →
        v ∈ ZMod p ∙ u := by
      intro v hv
      by_contra hv'
      exact hno ⟨u, v, hu, hv, hu0, hv'⟩
    rcases (McInroySpinKernelCorankOne.mcinroy_spin_kernel_corank_one M p hp2 hu0 hu hcorank
      g).1 ⟨hg, hc⟩ with h' | h'
    · exact h1 h'
    · exact hm1 h'
  · rintro ⟨u₁, u₂, hu₁, hu₂, h1, h2⟩
    exact mcinroy_spin_kernel M p hp2 hu₁ hu₂ h1 h2

end Clause

end CliffAuto.Representability.McInroyNondegenerate
