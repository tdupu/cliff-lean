import CliffAuto.Algorithms.TidyCusp

/-!
# Example after `def:tidy`: a tidy and an untidy cusp in `C₄`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the example after
`def:tidy` (L5642-5646):

> in `C₄` the cusp `(2+2i₁+2i₂+i₃)/6` is tidy, because the norm of the numerator is
> `4+4+4+1 = 13 ≡ 1 mod 6`. On the other hand, the cusp `(2+2i₁+2i₂+i₃)/5` is not tidy.

`def:tidy` (L5629-5636): for `λ ∈ Vec(O)` and `μ ∈ ℤ` with `λ̄λ mod μ ∈ {±1}`, the cusp `λμ⁻¹` is
tidy; then `ε = ±1` and `c ∈ ℤ` with `λ̄λ - cμ = ε`.

Main declarations (namespace `CliffAuto.Cusps.ExTidy`): `IsTidyZ` (the definition, on integer
coordinates), `tidy_six`, `not_tidy_five`, `not_tidy_five_any_rep`, `example_tidy`, and
`tidySix : TidyCusp.Tidy 3` (the cusp over 6 as an instance of the repo's real-coefficient
`Tidy` structure).

## Conventions and divergences

* `CliffAuto/Algorithms/TidyCusp.lean` has the structure `Tidy p` with REAL `μ, c`; it records
  the data of a tidy cusp but cannot express "not tidy" (any real `c` would do). So `def:tidy` is
  formalized here on integer coordinates: `λ ∈ ℤ⁴` (the coordinates of
  `λ = λ₀ + λ₁i₁ + λ₂i₂ + λ₃i₃ ∈ Vec(ℤ[i₁,i₂,i₃]) ⊂ V₄`), `μ ∈ ℤ`, and
  `IsTidyZ λ μ :↔ μ ≠ 0 ∧ ∃ c ε : ℤ, (ε = 1 ∨ ε = -1) ∧ λ̄λ - cμ = ε`, which is "`λ̄λ mod μ ∈ {±1}`"
  together with the existence of `c` and `ε` stated in the definition. `μ ≠ 0` is added since
  the cusp is `λμ⁻¹`. `normSqZ_cast` checks that `λ̄λ` is the repo's `normSq` (`= |λ|²`).
* The order `O` is not named in the example; tidiness depends only on the pair `(λ, μ)`.
* "the cusp ... is not tidy" is formalized twice: for the printed representation
  (`not_tidy_five`), and for every representation `(kλ, 5k)`, `k ∈ ℤ`, of the same cusp
  (`not_tidy_five_any_rep`): `13k² - 5ck = ±1` forces `k ∣ 1`, then `13 ∓ 1 ≡ 0 mod 5`, false.
  (Representations `(λ', μ')` with `λ' ∈ Vec(O)` for an order whose vectors have
  half-integral coordinates also have `5 ∣ μ'` and `λ' = (μ'/5)λ`, so are covered; larger
  denominators are not treated.)
* Indeed `13 mod 5 = 3 ∉ {1, 4} = {±1 mod 5}`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffAuto.Mobius.Inverses CliffAuto.Algorithms.TidyCusp

noncomputable section

namespace CliffAuto.Cusps.ExTidy

/-- `λ̄λ = λ₀² + λ₁² + λ₂² + λ₃²` for `λ ∈ Vec(ℤ[i₁, i₂, i₃])`, in integer coordinates. -/
def normSqZ (l : Fin 4 → ℤ) : ℤ := ∑ j, l j ^ 2

/-- `def:tidy` (L5629) on integer coordinates: the cusp `λμ⁻¹` is tidy iff `μ ≠ 0` and
`λ̄λ - cμ = ε` for some `c ∈ ℤ`, `ε ∈ {±1}`. -/
def IsTidyZ (l : Fin 4 → ℤ) (μ : ℤ) : Prop :=
  μ ≠ 0 ∧ ∃ c ε : ℤ, (ε = 1 ∨ ε = -1) ∧ normSqZ l - c * μ = ε

/-- The coordinates of a vector `λ ∈ ℤ⁴` in `V₄ = E 3`. -/
def toE (l : Fin 4 → ℤ) : E 3 := ((l 0 : ℝ), fun j => (l j.succ : ℝ))

theorem normSqZ_cast (l : Fin 4 → ℤ) : ((normSqZ l : ℤ) : ℝ) = normSq (toE l) := by
  simp [normSqZ, normSq, toE, Q_apply, Fin.sum_univ_succ, sq]

/-- The numerator `2 + 2i₁ + 2i₂ + i₃`. -/
def lam : Fin 4 → ℤ := ![2, 2, 2, 1]

/-- Its norm: `4 + 4 + 4 + 1 = 13`. -/
theorem normSqZ_lam : normSqZ lam = 13 := by decide

/-- **The cusp `(2+2i₁+2i₂+i₃)/6` is tidy**, with `c = 2`, `ε = 1` (`13 - 2·6 = 1`). -/
theorem tidy_six : IsTidyZ lam 6 :=
  ⟨by norm_num, 2, 1, Or.inl rfl, by rw [normSqZ_lam]; norm_num⟩

/-- The printed reason: `13 ≡ 1 mod 6`. -/
theorem thirteen_mod_six : (13 : ℤ) % 6 = 1 := by norm_num

/-- **The cusp `(2+2i₁+2i₂+i₃)/5` is not tidy** (printed representation). -/
theorem not_tidy_five : ¬ IsTidyZ lam 5 := by
  rintro ⟨-, c, ε, hε, h⟩
  rw [normSqZ_lam] at h
  rcases hε with rfl | rfl <;> omega

/-- `13 mod 5 = 3`, which is neither `1` nor `-1 mod 5 = 4`. -/
theorem thirteen_mod_five : (13 : ℤ) % 5 = 3 := by norm_num

theorem normSqZ_smul (k : ℤ) (l : Fin 4 → ℤ) : normSqZ (k • l) = k ^ 2 * normSqZ l := by
  simp [normSqZ, Finset.mul_sum, mul_pow]

/-- **Untidy for every integer representation** `(kλ)/(5k)` of the same cusp. -/
theorem not_tidy_five_any_rep (k : ℤ) : ¬ IsTidyZ (k • lam) (5 * k) := by
  rintro ⟨hk, c, ε, hε, h⟩
  rw [normSqZ_smul, normSqZ_lam] at h
  -- `k ∣ ε`, so `k = ±1`
  have hdvd : k ∣ ε := ⟨13 * k - 5 * c, by rw [← h]; ring⟩
  have hk1 : k = 1 ∨ k = -1 := by
    rcases hε with rfl | rfl
    · exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    · exact Int.isUnit_iff.mp (isUnit_of_dvd_one ((dvd_neg).mp hdvd))
  rcases hk1 with rfl | rfl <;> rcases hε with rfl | rfl <;> omega

/-- The example after `def:tidy` (`cliff-revised-revision-01-auto.tex`, L5642-5646). -/
theorem example_tidy : normSqZ lam = 13 ∧ IsTidyZ lam 6 ∧ ¬ IsTidyZ lam 5 :=
  ⟨normSqZ_lam, tidy_six, not_tidy_five⟩

/-- The tidy cusp `(2+2i₁+2i₂+i₃)/6` as data of the repo's `Tidy` structure
(`λ = toE lam`, `μ = 6`, `c = 2`, `ε = 1`), so `prop:cross-tidy-cusp` applies to it. -/
def tidySix : Tidy 3 where
  lam := toE lam
  μ := 6
  c := 2
  ε := 1
  hμ := by norm_num
  hε := Or.inl rfl
  htidy := by
    rw [← normSqZ_cast, normSqZ_lam]; norm_num

end CliffAuto.Cusps.ExTidy
