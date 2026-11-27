import CliffAuto.Domains.HermitianForm

/-!
# `T:characterization-of-spheres`: the condition `q_A(u,v) ≥ q_A(0,1)` is "outside a sphere"

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`T:characterization-of-spheres` (L4992-5004), with the bijection
`Φ : \overline{M_2(CC_n)}_herm^pos → H^{n+1}` (L4686-4703), `def:matrix-to-form` (L4707-4713)
and `thm:hermitian-form-shape` (L4717-4734).

Main declarations: `characterization_of_spheres`, with the pieces `normSq_bar`,
`normSq_mul`, `center_eq` and `outside_iff`.

## Conventions

Those of `CliffAuto.Domains.HermitianForm`: `CC_n = Clf (sumSq ι)`, `|x|² = normSq x`,
`|x| = √(normSq x)`, `q_A = hermForm A`, `A = hermMat a b c`, `GL_2(CC_n) = glgGL2`,
`CC_n^mon` read as `cliffordMonoid`. Moreover:

* A point `x = z + i_n ζ ∈ H^{n+1}` is given by its coordinates `z ∈ V_n = Vec`, `ζ > 0`, as in
  the printed proof (L5006). The Euclidean norm of `x - p` for a boundary point `p ∈ V_n` is
  `|x - p| = √(|z - p|² + ζ²)` (`distBdry`), the norm of `(z - p) + i_n ζ` in `CC_{n+1}`.
* "`[A]` is the class corresponding to `x`" is `Φ(A) = x` (L4688-4690): `z = b/c` and
  `ζ = √(ac - |b|²)/c`. The statement holds for every representative `A` of the class.
* "`x` lies outside `B(p)`, the sphere of radius `r` about `p`" is `|x - p| ≥ r` (points on
  the sphere count as outside, matching the non-strict `≥`).
* `ū^{-1}` is `Ring.inverse (bar u)`; the theorem shows `ū` is a unit.
* `q_A(u,v)` and `q_A(0,1)` are elements of `CC_n`; the theorem shows both are real and compares
  their real parts `re`.

## Divergences

* `H^{n+1}` is encoded by the coordinates `(z, ζ) ∈ V_n × ℝ_{>0}` and the norm on it by the
  explicit formula `distBdry` instead of a subset of `CC_{n+1}` (see Conventions).
* `CC_n^mon` is read as `cliffordMonoid` and the number of generators is any finite linearly
  ordered `ι`, as in `CliffAuto.Domains.HermitianForm`.
* "The radius of `B(-ū^{-1}v̄)` is `1/|ū|`" is the definition of the sphere used in the
  equivalence; we also prove `|ū| = |u|` (`normSq_bar`), so `1/|ū| = 1/|u|` as in the proof.
* The theorem says `-ū^{-1}v̄ ∈ Vec(K)`; here `K` is read as `CC_n` (so `Vec(K) = V_n`), and this
  membership is proved.
* Proof: `vu^{-1} = t ∈ V_n` comes from `exists_vec_mul_of_cond` (which avoids `v ≠ 0`, see the
  note on `thm:hermitian-form-shape`), and `ū^{-1}v̄ = t̄` directly from `v̄ = ū t̄`, instead of the
  printed computation through `uv^{-1}` (which needs `v ≠ 0`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains

open CliffordAlgebra CliffAuto.Clifford

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

local notation "𝐐" => sumSq ι
local notation "𝐂" => Clf (sumSq ι)

/-- `|x - p|` for `x = z + i_n ζ ∈ H^{n+1}` and `p ∈ V_n`: `√(|z - p|² + ζ²)`. -/
noncomputable def distBdry (z : Clf (sumSq ι)) (ζ : ℝ) (p : Clf (sumSq ι)) : ℝ :=
  Real.sqrt (normSq (z - p) + ζ ^ 2)

/-- If `x\bar x ∈ ℝ` then `|\bar x| = |x|`. -/
theorem normSq_bar {x : 𝐂} (hx : IsScalar 𝐐 (nrd 𝐐 x)) : normSq (bar 𝐐 x) = normSq x := by
  have h1 : nrd 𝐐 (bar 𝐐 x) = algebraMap ℝ 𝐂 (normSq x) := by
    rw [nrd, bar_bar, bar_mul_self_eq hx]
  have h2 : IsScalar 𝐐 (nrd 𝐐 (bar 𝐐 x)) := ⟨_, h1⟩
  exact algebraMap_inj' ((nrd_eq_normSq h2).symm.trans h1)

/-- If `x\bar x, y\bar y ∈ ℝ` then `(xy)\overline{xy} ∈ ℝ` and `|xy|² = |x|²|y|²`. -/
theorem normSq_mul {x y : 𝐂} (hx : IsScalar 𝐐 (nrd 𝐐 x)) (hy : IsScalar 𝐐 (nrd 𝐐 y)) :
    IsScalar 𝐐 (nrd 𝐐 (x * y)) ∧ normSq (x * y) = normSq x * normSq y := by
  have h1 : nrd 𝐐 (x * y) = algebraMap ℝ 𝐂 (normSq x * normSq y) := by
    rw [nrd, bar_mul, mul_assoc, ← mul_assoc y, ← nrd, nrd_eq_normSq hy, ← mul_assoc,
      ← Algebra.commutes, mul_assoc, ← nrd, nrd_eq_normSq hx, ← map_mul, mul_comm]
  have h2 : IsScalar 𝐐 (nrd 𝐐 (x * y)) := ⟨_, h1⟩
  exact ⟨h2, algebraMap_inj' ((nrd_eq_normSq h2).symm.trans h1)⟩

/-- If `u ≠ 0` has `u\bar u ∈ ℝ`, then `\bar u` is a unit. -/
theorem isUnit_bar {u : 𝐂} (hu : IsScalar 𝐐 (nrd 𝐐 u)) (hu0 : u ≠ 0) : IsUnit (bar 𝐐 u) := by
  have hr : normSq u ≠ 0 := fun h => hu0 (eq_zero_of_normSq_eq_zero h)
  refine ⟨⟨bar 𝐐 u, (normSq u)⁻¹ • u, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, bar_mul_self_eq hu, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hr,
      map_one]
  · rw [smul_mul_assoc, ← nrd, nrd_eq_normSq hu, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hr, map_one]

omit [LinearOrder ι] in
/-- If `v = t u` with `\bar u` a unit, then `\bar u^{-1} \bar v = \bar t`. -/
theorem center_eq {u v t : 𝐂} (hu : IsUnit (bar 𝐐 u)) (htu : v = t * u) :
    Ring.inverse (bar 𝐐 u) * bar 𝐐 v = bar 𝐐 t := by
  rw [htu, bar_mul, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The real inequality behind the theorem: for `N > 0`,
`ζ²N + MN ≥ 1 ⟺ √(M + ζ²) ≥ 1/√N`. -/
theorem outside_iff {N M ζ : ℝ} (hN : 0 < N) (hM : 0 ≤ M) :
    1 ≤ ζ ^ 2 * N + M * N ↔ 1 / Real.sqrt N ≤ Real.sqrt (M + ζ ^ 2) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hM' : 0 ≤ M + ζ ^ 2 := by positivity
  rw [div_le_iff₀ hs, ← Real.sqrt_mul hM', Real.one_le_sqrt]
  constructor <;> intro h <;> nlinarith

omit [LinearOrder ι] in
/-- `q_A(0,1) = c`. -/
theorem hermForm_zero_one (a c : ℝ) (b : 𝐂) :
    hermForm (hermMat a b c) ![0, 1] = algebraMap ℝ 𝐂 c := by
  simp [hermForm, hermMat, Fin.sum_univ_two, bar_one]

/-- `T:characterization-of-spheres` (`cliff-revised-revision-01-auto.tex`, L4992-5004).

"Let `u, v ∈ CC_n^mon` with `u ≠ 0` be such that there exists a matrix `(u *; v *) ∈ GL_2(CC_n)`.
Let `x ∈ H^{n+1}` and let `[A] ∈ \overline{M_2(CC_n)}_herm^pos` be its corresponding homothety
class of positive definite matrices. The condition `q_A(u,v) ≥ q_A(0,1)` on the matrix `A` is
equivalent to the condition that `x` lies outside `B(-ū^{-1}v̄)` where
`-ū^{-1}v̄ ∈ Vec(K) = ∂H^{n+1}`. The radius of `B(-ū^{-1}v̄)` is `1/|ū|`."
(Revision 02, 2026-11-19, reads "lies outside or on", which is what `≥` gives and what this file proves.)

Here `A = (a b; b̄ c)` is positive definite (`b ∈ V_n`, `c > 0`, `ac - |b|² > 0`; `a > 0`
follows) and `x = z + i_n ζ = Φ(A)`, i.e. `z = b/c`, `ζ = √(ac - |b|²)/c`. The conclusion
records: `ū` is a unit; `p = -ū^{-1}v̄ ∈ V_n`; `q_A(u,v)` and `q_A(0,1)` are real; and
`q_A(u,v) ≥ q_A(0,1) ⟺ |x - p| ≥ 1/|ū|`; and `|ū| = |u|`. See the module docstring for
conventions and divergences. -/
theorem characterization_of_spheres {a c : ℝ} {b u v z : 𝐂} {ζ : ℝ}
    (hb : b ∈ Vec 𝐐) (hc : 0 < c) (hdet : 0 < a * c - normSq b)
    (hz : z = c⁻¹ • b) (hζ : ζ = Real.sqrt (a * c - normSq b) / c)
    (hu : u ∈ cliffordMonoid 𝐐) (hv : v ∈ cliffordMonoid 𝐐) (hu0 : u ≠ 0)
    (hcond : ∃ g ∈ glgGL2 𝐐, g 0 0 = u ∧ g 1 0 = v) :
    let p : 𝐂 := -(Ring.inverse (bar 𝐐 u) * bar 𝐐 v)
    IsUnit (bar 𝐐 u) ∧ p ∈ Vec 𝐐 ∧
      (∃ r : ℝ, hermForm (hermMat a b c) ![u, v] = algebraMap ℝ 𝐂 r) ∧
      (∃ s : ℝ, hermForm (hermMat a b c) ![0, 1] = algebraMap ℝ 𝐂 s) ∧
      (re (hermForm (hermMat a b c) ![0, 1]) ≤ re (hermForm (hermMat a b c) ![u, v]) ↔
        1 / Real.sqrt (normSq (bar 𝐐 u)) ≤ distBdry z ζ p) ∧
      Real.sqrt (normSq (bar 𝐐 u)) = Real.sqrt (normSq u) := by
  intro p
  have hU := isUnit_bar hu.1 hu0
  obtain ⟨t, ht, htu⟩ := exists_vec_mul_of_cond hu.1 hcond hu0
  have hp : p = -bar 𝐐 t := by simp only [p, center_eq hU htu]
  have hpV : p ∈ Vec 𝐐 := hp ▸ (Vec 𝐐).neg_mem (bar_mem_Vec 𝐐 ht)
  have hq := hermitian_form_completed hb hc hdet hu hv hcond
  simp only at hq
  rw [← hz, ← hζ] at hq
  have h01 := hermForm_zero_one a c b
  have hNu : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u)
    (fun h => hu0 (eq_zero_of_normSq_eq_zero h.symm))
  have hzV : z ∈ Vec 𝐐 := hz ▸ (Vec 𝐐).smul_mem _ hb
  -- `\bar z u + v = (\bar z + t) u`, and `z - p = \overline{\bar z + t}`
  set w := bar 𝐐 z + t with hw
  have hwV : w ∈ Vec 𝐐 := (Vec 𝐐).add_mem (bar_mem_Vec 𝐐 hzV) ht
  have hwS := isScalar_nrd_of_mem_Vec hwV
  have e1 : bar 𝐐 z * u + v = w * u := by rw [htu, hw, add_mul]
  have e2 : z - p = bar 𝐐 w := by rw [hp, hw, map_add, bar_bar, sub_neg_eq_add]
  have hN1 : normSq (bar 𝐐 z * u + v) = normSq w * normSq u := by
    rw [e1]; exact (normSq_mul hwS hu.1).2
  have hN2 : normSq (z - p) = normSq w := by rw [e2, normSq_bar hwS]
  refine ⟨hU, hpV, ⟨_, hq⟩, ⟨_, h01⟩, ?_, by rw [normSq_bar hu.1]⟩
  rw [hq, h01, re, re, rho_algebraMap, rho_algebraMap, normSq_bar hu.1, distBdry, hN2,
    normSq_smul, hN1, ← outside_iff hNu (normSq_nonneg w)]
  exact le_mul_iff_one_le_right hc

end CliffAuto.Domains
