import CliffAuto.Orders.GcdAlgorithm
import CliffAuto.Orders.InMonNondegenerate

/-!
# `alg:gcd-coefs`: the GCD coefficients are Clifford monoid elements (L404 reading)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Algorithm
`alg:gcd-coefs` (L3018-3042). NIGHT-QUEUE item 46, following item 42 (`GcdAlgorithm`).

## What the tex says

`alg:gcd-coefs` (L3019-3022): "Let `R` be Clifford-Euclidean. We introduce an algorithm
`gcdcoeffs_L` that accepts `a,b ∈ R^mon` with `ab^{-1}` a vector and returns Clifford monoid
elements `c,d` such that `c a + d b = gcd_L(a,b)`." The coefficients come from the recurrence
`c_1 = 1`, `d_1 = -q_n`, `c_{j+1} = d_j`, `d_{j+1} = c_j - d_j q_{n-j}`, `(c,d) = (c_n,d_n)`
(and `(0,1)` if `n = 0`). The algorithm is LEFT (`y = q x + r`, `c a + d b`); so is this file.

## Matrix form of the recurrence

`(c_{j+1}, d_{j+1}) = (c_j, d_j) · S(q_{n-j})` with `S(x) = (0 1; 1 -x)`
(`gcdCoeffAux_succ_row`). For `x ∈ Vec ∩ C^mon`, `S(x)` lies in the Clifford `GL_2` of
`eqn:clifford-algebraic` (`stepMatrix_isGL2`, `Δ = -1`). So `(c, d)` is the bottom row of
`S(q_n) ⋯ S(q_1)`, and "rows of Clifford `GL_2` matrices are monoid elements with `c d^* ∈ Vec`"
would give the claim IF the Clifford `GL_2` (encoded with `C^mon = C^× ∪ {0}`, `InMon`) were
closed under products. No product-closure lemma for `IsGL2`/`IsSL2` exists in `CliffAuto`, and
for isotropic paravector forms it is false (see below).

## Where the argument needs anisotropy

The product step is `(c, d) ↦ (d, c - d x)`. With `d = u ∈ C^×`, `c - d x = u (u^{-1} c - x)`
and `u^{-1} c - x` is a paravector. It lies in `C^× ∪ {0}` exactly when it is `0` or
invertible. This is the ONLY place a hypothesis is needed (`row_step`); it holds when every
nonzero paravector is invertible (`IsParavectorAnisotropic`), e.g. when the form
`(r, w) ↦ r² + q(w)` on `K × W` is anisotropic (`isParavectorAnisotropic_of`), over ANY field
(no `2 ≠ 0`, no finite-dimensionality, no ordered field). This replaces the strong-anisotropy
hypothesis (over `ℚ`, with `2 ≠ 0` and a scalar part `ρ`) of item 42's
`gcd_correct_CM_anisotropic` / `ratios_of_coeffs`.

## Main results

* `gcdCoeffs_inMon_of_run`: for EVERY run of `alg:gcd` (`IsGcdRun`, any `M`, any norm), if
  paravectors are anisotropic then `c, d ∈ 𝒪 ∩ C^mon`, `c d^* ∈ Vec` and `c a + d b = r_n`.
* `gcd_correct_InMon_coeffs`: L404 reading, `𝒪` right Clifford-Euclidean
  (`WeakEuclidean.IsRightCliffordEuclideanWith`), paravectors anisotropic: `alg:gcd` terminates,
  `𝒪a + 𝒪b = 𝒪 r_n`, and `gcdcoeffs_L(a,b) = (c,d)` are Clifford monoid elements of `𝒪` with
  `c d^* ∈ Vec` and `c a + d b = gcd_L(a,b)`.
* `gcd_coeffs_not_inMon_hyp` (**counterexample**, isotropic case): for the hyperbolic plane
  `hyp` over `ℚ`, `𝒪 = Clf(hyp)` with an explicit norm is right Clifford-Euclidean in the L404
  reading, and there is a run of `alg:gcd` (`n = 2`) whose quotients `q_1, q_2, q_3` are all
  invertible paravectors (so every step matrix `S(q_j)` is Clifford `GL_2`), but whose output
  `d = 2 v` (`v` isotropic) is NOT in `C^× ∪ {0}`; moreover `S(q_2) S(q_1)` is not Clifford
  `GL_2`, so the Clifford `GL_2` of `eqn:clifford-algebraic` (with `InMon` entries) is not closed
  under products for `hyp`.

## Divergences

* Input condition `a^* b ∈ Vec` (as in `alg:gcd` and item 42), not `ab^{-1} ∈ Vec`; `b ≠ 0`.
* "Order" is a `*`-stable subring; the counterexample's `𝒪 = Clf(hyp)` is a subring, not a
  `ℤ`-order, so it refutes the claim for the formalized definition, not for a genuine order in an
  isotropic rational Clifford algebra (that case remains open). It also refutes the claim only
  for SOME admissible run (the division step of `def:clifford-euclidean` is existential, and a
  different choice of quotients, e.g. `q_1 = a b^{-1}`, yields `(0, 1)` there).
* The general theorem assumes `IsParavectorAnisotropic` (see above); the manuscript's
  `alg:gcd-coefs` assumes only "Clifford-Euclidean", and every application is positive definite,
  where this holds.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.GcdCoeffsMonoid

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.GcdAlgorithm

section General

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- Every nonzero paravector `r + w ∈ Vec` is invertible. -/
def IsParavectorAnisotropic : Prop := ∀ v ∈ Vec q, v ≠ 0 → IsUnit v

/-- A paravector `r + w` with `r² + q(w) ≠ 0` is invertible, with inverse
`(r² + q(w))⁻¹ (r - w)`, and so lies in `C^× ∪ {0}`. -/
theorem para_isUnit (r : K) (w : W) (h : r ^ 2 + q w ≠ 0) :
    IsUnit (algebraMap K (Clf q) r + clfι q w) := by
  set v := algebraMap K (Clf q) r + clfι q w
  set s := r ^ 2 + q w
  have h1 : v * bar q v = algebraMap K (Clf q) s := nrd_vec q r w
  have h2 : bar q v * v = algebraMap K (Clf q) s := by
    have := nrd_vec q r (-w)
    rw [nrd, bar_vec, map_neg, sub_neg_eq_add, QuadraticMap.map_neg] at this
    rw [bar_vec, sub_eq_add_neg]; exact this
  refine ⟨⟨v, s⁻¹ • bar q v, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, h1, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ h,
      one_smul]
  · rw [smul_mul_assoc, h2, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ h,
      one_smul]

/-- An invertible paravector is in the Clifford monoid `C^× ∪ {0}` (it is a generator). -/
theorem inMon_of_mem_Vec_isUnit {v : Clf q} (hv : v ∈ Vec q) (hu : IsUnit v) : InMon q v := by
  obtain ⟨u, rfl⟩ := hu
  exact Or.inr ⟨u, Subgroup.subset_closure (show u ∈ vecUnits q from hv), rfl⟩

theorem inMon_para (r : K) (w : W) (h : r ^ 2 + q w ≠ 0) :
    InMon q (algebraMap K (Clf q) r + clfι q w) :=
  inMon_of_mem_Vec_isUnit q ((mem_Vec_iff q _).2 ⟨r, w, rfl⟩) (para_isUnit q r w h)

/-- Anisotropy of the paravector form `(r, w) ↦ r² + q(w)` on `K × W` gives
`IsParavectorAnisotropic`, over any field. -/
theorem isParavectorAnisotropic_of (hq : ∀ (r : K) (w : W), r ^ 2 + q w = 0 → r = 0 ∧ w = 0) :
    IsParavectorAnisotropic q := by
  intro v hv hv0
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q v).1 hv
  refine para_isUnit q r w fun h => hv0 ?_
  obtain ⟨rfl, rfl⟩ := hq r w h
  simp

/-! ### The step matrix `S(x) = (0 1; 1 -x)` -/

/-- The matrix of one division step of `alg:gcd`, acting on coefficient rows from the right. -/
def stepMatrix (x : Clf q) : Matrix (Fin 2) (Fin 2) (Clf q) := !![0, 1; 1, -x]

/-- `S(x)` is in the Clifford `GL_2` of `eqn:clifford-algebraic` (`Δ = -1`) for
`x ∈ Vec ∩ (C^× ∪ {0})`. -/
theorem stepMatrix_isGL2 {x : Clf q} (hxV : x ∈ Vec q) (hx : InMon q x) :
    IsGL2 q (stepMatrix q x) := by
  have hneg : InMon q (-x) := by
    rcases hx with rfl | ⟨u, -, rfl⟩
    · left; simp
    · exact inMon_of_mem_Vec_isUnit q (neg_mem hxV) (-u).isUnit
  refine ⟨fun i j => ?_, ⟨-1, by norm_num, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨1, one_mem _, rfl⟩
    · exact Or.inr ⟨1, one_mem _, rfl⟩
    · exact hneg
  · simp [stepMatrix, pseudodet]
  · simp [stepMatrix]
  · simpa [stepMatrix] using neg_mem (transpose_mem_Vec q hxV)

/-- The coefficient recurrence of `alg:gcd-coefs` is right multiplication of the row
`(c_j, d_j)` by `S(q_{n-j})`. -/
theorem gcdCoeffAux_succ_row (Q : ℕ → Clf q) (n j : ℕ) :
    ![(gcdCoeffAux q Q n (j + 1)).1, (gcdCoeffAux q Q n (j + 1)).2] =
      Matrix.vecMul ![(gcdCoeffAux q Q n j).1, (gcdCoeffAux q Q n j).2]
        (stepMatrix q (Q (n - j))) := by
  ext i
  fin_cases i <;> simp [gcdCoeffAux, stepMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

/-! ### The row step and the induction -/

variable {q}

/-- **The row step.** If `(c, d)` are Clifford monoid elements with `c d^* ∈ Vec`, `x ∈ Vec`, and
nonzero paravectors are invertible, then so are `(d, c - d x)`, i.e. the row `(c, d) · S(x)`. -/
theorem row_step (hA : IsParavectorAnisotropic q) {c d x : Clf q} (hc : InMon q c)
    (hd : InMon q d) (hcd : c * transpose q d ∈ Vec q) (hx : x ∈ Vec q) :
    InMon q (c - d * x) ∧ d * transpose q (c - d * x) ∈ Vec q := by
  have hdc : d * transpose q c ∈ Vec q := by
    have := transpose_mem_Vec q hcd
    rwa [transpose_mul, transpose_transpose] at this
  refine ⟨?_, ?_⟩
  · rcases hd with rfl | ⟨u, hu, rfl⟩
    · simpa using hc
    have hw : ((u⁻¹ : (Clf q)ˣ) : Clf q) * c - x ∈ Vec q :=
      sub_mem (inv_mul_mem_Vec hu hdc) hx
    have e : c - (u : Clf q) * x = u * (((u⁻¹ : (Clf q)ˣ) : Clf q) * c - x) := by
      rw [mul_sub, ← mul_assoc, Units.mul_inv, one_mul]
    rw [e]
    by_cases h0 : ((u⁻¹ : (Clf q)ˣ) : Clf q) * c - x = 0
    · rw [h0, mul_zero]; exact Or.inl rfl
    obtain ⟨w, hw'⟩ := hA _ hw h0
    refine Or.inr ⟨u * w, mul_mem hu (Subgroup.subset_closure ?_), by rw [Units.val_mul, hw']⟩
    show (w : Clf q) ∈ Vec q
    rw [hw']; exact hw
  · rw [map_sub, transpose_mul, mul_sub, ← mul_assoc]
    exact sub_mem hdc (InMon.conj_mem_Vec q hd (transpose_mem_Vec q hx))

/-- The induction of `alg:gcd-coefs` in the L404 reading: for `j ≤ n`, `c_j, d_j ∈ 𝒪 ∩ C^mon`
and `c_j d_j^* ∈ Vec`, for any quotients `Q 1, …, Q n` in `𝒪 ∩ Vec`. -/
theorem gcdCoeffAux_inMon (hA : IsParavectorAnisotropic q) (O : Subring (Clf q))
    (Q : ℕ → Clf q) (n : ℕ) (hQ : ∀ j, 1 ≤ j → j ≤ n → Q j ∈ O ∧ Q j ∈ Vec q) :
    ∀ j, j ≤ n →
      ((gcdCoeffAux q Q n j).1 ∈ O ∧ InMon q (gcdCoeffAux q Q n j).1) ∧
      ((gcdCoeffAux q Q n j).2 ∈ O ∧ InMon q (gcdCoeffAux q Q n j).2) ∧
      (gcdCoeffAux q Q n j).1 * transpose q (gcdCoeffAux q Q n j).2 ∈ Vec q := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⟨O.zero_mem, Or.inl rfl⟩, ⟨O.one_mem, Or.inr ⟨1, one_mem _, rfl⟩⟩, ?_⟩
    change (0 : Clf q) * transpose q 1 ∈ Vec q
    rw [zero_mul]; exact (Vec q).zero_mem
  | succ j ih =>
    intro hj
    obtain ⟨⟨hcO, hcM⟩, ⟨hdO, hdM⟩, hcd⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hxO, hxV⟩ := hQ (n - j) (by omega) (by omega)
    obtain ⟨hM, hV⟩ := row_step hA hcM hdM hcd hxV
    exact ⟨⟨hdO, hdM⟩, ⟨O.sub_mem hcO (O.mul_mem hdO hxO), hM⟩, hV⟩

/-- **`alg:gcd-coefs` for every run.** For any run of `alg:gcd` (any `M`, any norm `N`), if
nonzero paravectors are invertible, the output `(c, d) = gcdcoeffs_L(a, b)` consists of
Clifford monoid elements of `𝒪` with `c d^* ∈ Vec` and `c a + d b = r_n`. -/
theorem gcdCoeffs_inMon_of_run (hA : IsParavectorAnisotropic q) {O : Subring (Clf q)}
    {M : Clf q → Prop} {N : Clf q → ℕ} {n : ℕ} {s p : ℕ → Clf q}
    (hrun : IsGcdRun O M N n s p) :
    ((gcdCoeffs q p n).1 ∈ O ∧ InMon q (gcdCoeffs q p n).1) ∧
      ((gcdCoeffs q p n).2 ∈ O ∧ InMon q (gcdCoeffs q p n).2) ∧
      (gcdCoeffs q p n).1 * transpose q (gcdCoeffs q p n).2 ∈ Vec q ∧
      (gcdCoeffs q p n).1 * s 0 + (gcdCoeffs q p n).2 * s 1 = s (n + 1) :=
  let h := gcdCoeffAux_inMon hA O p n (fun j h1 h2 => hrun.2.2.2.1 j h1 (by omega)) n le_rfl
  ⟨h.1, h.2.1, h.2.2, (run_bezout hrun).2.2⟩

/-- **`alg:gcd` / `alg:gcd-coefs`, L404 reading, coefficients in the monoid.**
`alg:gcd-coefs` (L3019-3022): "accepts `a,b ∈ R^mon` with `ab^{-1}` a vector and returns
Clifford monoid elements `c,d` such that `c a + d b = gcd_L(a,b)`".
Here `𝒪` is right Clifford-Euclidean with `R^mon = 𝒪 ∩ (C^× ∪ {0})`
(`WeakEuclidean.IsRightCliffordEuclideanWith`), over any field, and nonzero paravectors are
invertible (`IsParavectorAnisotropic`, e.g. `q` positive definite over an ordered field; see
`isParavectorAnisotropic_of`). Input condition `a^* b ∈ Vec`, `b ≠ 0`. The algorithm
terminates with a run `(n, s, p)`, `𝒪a + 𝒪b = 𝒪 r_n` (`r_n = s (n+1)`), and
`(c, d) = gcdCoeffs q p n` lie in `𝒪 ∩ C^mon` with `c d^* ∈ Vec` and `c a + d b = r_n`. -/
theorem gcd_correct_InMon_coeffs (hA : IsParavectorAnisotropic q) {O : Subring (Clf q)}
    {Nf : Clf q → ℕ} (hE : WeakEuclidean.IsRightCliffordEuclideanWith O Nf) {a b : Clf q}
    (haO : a ∈ O) (ha : InMon q a) (hbO : b ∈ O) (hb : InMon q b) (hb0 : b ≠ 0)
    (hv : transpose q a * b ∈ Vec q) :
    ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O (InMon q) Nf n s p ∧
      leftSpan O a b = leftPrincipal O (s (n + 1)) ∧
      s (n + 1) ∈ O ∧ InMon q (s (n + 1)) ∧ s (n + 1) ≠ 0 ∧
      ((gcdCoeffs q p n).1 ∈ O ∧ InMon q (gcdCoeffs q p n).1) ∧
      ((gcdCoeffs q p n).2 ∈ O ∧ InMon q (gcdCoeffs q p n).2) ∧
      (gcdCoeffs q p n).1 * transpose q (gcdCoeffs q p n).2 ∈ Vec q ∧
      (gcdCoeffs q p n).1 * a + (gcdCoeffs q p n).2 * b = s (n + 1) := by
  obtain ⟨n, s, p, h0, h1, hrun, hspan, hgO, hgM, hg0, -, -, ce⟩ :=
    gcd_correct_InMon hE haO ha hbO hb hb0 hv
  obtain ⟨hc, hd, hcd, -⟩ := gcdCoeffs_inMon_of_run hA hrun
  exact ⟨n, s, p, h0, h1, hrun, hspan, hgO, hgM, hg0, hc, hd, hcd, ce⟩

end General

/-! ### The isotropic case: a counterexample for the hyperbolic plane -/

section Hyperbolic

open CliffAuto.Orders.InMonNondegenerate

local notation "A" => algebraMap ℚ (Clf hyp)
local notation "ιh" => clfι hyp

theorem one_ne_zero_hyp : (1 : Clf hyp) ≠ 0 := by
  intro h
  apply clfι_hyp_ne_zero
  rw [← one_mul (clfι hyp (1, 0)), h, zero_mul]

theorem algebraMap_hyp_injective : Function.Injective A := by
  intro x y h
  by_contra hxy
  apply one_ne_zero_hyp
  have : A (x - y) = 0 := by rw [map_sub, h, sub_self]
  have e : (1 : Clf hyp) = A ((x - y)⁻¹) * A (x - y) := by
    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hxy), map_one]
  rw [e, this, mul_zero]

theorem algebraMap_hyp_ne {x y : ℚ} (h : x ≠ y) : A x ≠ A y :=
  fun e => h (algebraMap_hyp_injective e)

open Classical in
/-- The norm of the counterexample: `0 ↦ 0`, `1 ↦ 1`, `3 ↦ 2`, everything else `↦ 3`. -/
noncomputable def hypNorm (x : Clf hyp) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else if x = A 3 then 2 else 3

theorem hypNorm_zero : hypNorm 0 = 0 := by simp [hypNorm]

theorem hypNorm_pos {x : Clf hyp} (hx : x ≠ 0) : 0 < hypNorm x := by
  unfold hypNorm; split_ifs with h0 <;> first | exact absurd h0 hx | omega

/-- `𝒪 = Clf(hyp)` is right Clifford-Euclidean in the L404 reading for `hypNorm`: every division
can be made exact (`t = x⁻¹ y`, `r = 0`). -/
theorem top_isRightCliffordEuclidean_hyp :
    WeakEuclidean.IsRightCliffordEuclideanWith (⊤ : Subring (Clf hyp)) hypNorm := by
  refine ⟨?_, fun x _ hx => ?_, fun x _ hx y _ hy hpos _ hxy => ?_⟩
  · ext z; exact ⟨fun _ => trivial, fun _ => ⟨transpose hyp z, trivial, transpose_transpose _ z⟩⟩
  · constructor
    · intro h0
      rcases hx with rfl | ⟨u, -, rfl⟩
      · exact ⟨1, trivial, one_ne_zero_hyp, Or.inl (zero_mul 1)⟩
      · exfalso
        have hu0 : (u : Clf hyp) ≠ 0 := fun h => one_ne_zero_hyp (by
          rw [← u.mul_inv, h, zero_mul])
        exact (hypNorm_pos hu0).ne' h0
    · rintro ⟨y, -, hy0, hy⟩
      rcases hx with rfl | ⟨u, -, rfl⟩
      · exact hypNorm_zero
      · exfalso
        rcases hy with hy | hy
        · exact hy0 (by rw [← one_mul y, ← u.inv_mul, mul_assoc, hy, mul_zero])
        · exact hy0 (by rw [← mul_one y, ← u.mul_inv, ← mul_assoc, hy, zero_mul])
  · rcases hx with rfl | ⟨u, hu, rfl⟩
    · exact absurd hpos (by rw [hypNorm_zero]; omega)
    refine ⟨((u⁻¹ : (Clf hyp)ˣ) : Clf hyp) * y, trivial, inv_mul_mem_Vec hu hxy, 0, trivial,
      Or.inl rfl, ?_, by rw [hypNorm_zero]; exact hpos⟩
    rw [add_zero, ← mul_assoc, Units.mul_inv, one_mul]

/-- The remainders `r_{-1}, …, r_3` of the counterexample run. -/
noncomputable def hypS : ℕ → Clf hyp
  | 0 => A (-1/2) + ιh (7, 0)
  | 1 => A 7
  | 2 => A 3
  | 3 => 1
  | _ => 0

/-- The quotients `q_1, q_2, q_3` of the counterexample run. -/
noncomputable def hypP : ℕ → Clf hyp
  | 1 => A (-1/2) + ιh (1, 0)
  | 2 => A 2
  | _ => A 3

theorem hyp_zero_snd (x : ℚ) : hyp (x, 0) = 0 := by simp [hyp_apply]

theorem ι_mul_A (x c : ℚ) : ιh (x, 0) * A c = ιh (c * x, 0) := by
  rw [← Algebra.commutes, ← Algebra.smul_def, ← map_smul, Prod.smul_mk, smul_eq_mul,
    smul_zero]

theorem inMon_A {c : ℚ} (hc : c ≠ 0) : InMon hyp (A c) := by
  have := inMon_para hyp c 0 (by simpa using hc)
  simpa using this

theorem isGcdRun_hyp : IsGcdRun (⊤ : Subring (Clf hyp)) (InMon hyp) hypNorm 2 hypS hypP := by
  have h37 : A 3 ≠ A 7 := algebraMap_hyp_ne (by norm_num)
  have h13 : (1 : Clf hyp) ≠ A 3 := by rw [← map_one A]; exact algebraMap_hyp_ne (by norm_num)
  have h17 : (1 : Clf hyp) ≠ A 7 := by rw [← map_one A]; exact algebraMap_hyp_ne (by norm_num)
  have hA0 : ∀ {c : ℚ}, c ≠ 0 → A c ≠ 0 := fun hc => by
    rw [← map_zero A]; exact algebraMap_hyp_ne hc
  refine ⟨fun j hj => ⟨trivial, ?_⟩, fun j h1 h2 => ?_, rfl, fun j h1 h2 => ⟨trivial, ?_⟩,
    fun j h1 h2 => ?_, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · interval_cases j
    · exact inMon_para hyp _ _ (by rw [hyp_zero_snd]; norm_num)
    · exact inMon_A (by norm_num)
    · exact inMon_A (by norm_num)
    · exact Or.inr ⟨1, one_mem _, rfl⟩
    · exact Or.inl rfl
  · interval_cases j
    · exact hA0 (by norm_num)
    · exact hA0 (by norm_num)
    · exact one_ne_zero_hyp
  · interval_cases j
    · exact (mem_Vec_iff hyp _).2 ⟨_, _, rfl⟩
    · exact algebraMap_mem_Vec hyp _
    · exact algebraMap_mem_Vec hyp _
  · interval_cases j
    · show A (-1/2) + ιh (7, 0) = (A (-1/2) + ιh (1, 0)) * A 7 + A 3
      rw [add_mul, ι_mul_A, ← map_mul, add_right_comm, ← map_add]
      norm_num
    · show A 7 = A 2 * A 3 + 1
      rw [← map_mul, ← map_one A, ← map_add]; norm_num
    · show A 3 = A 3 * 1 + 0
      rw [mul_one, add_zero]
  · interval_cases j
    · show transpose hyp (A (-1/2) + ιh (7, 0)) * A 7 ∈ Vec hyp
      rw [transpose_para, ← Algebra.commutes, ← Algebra.smul_def]
      exact (Vec hyp).smul_mem _ ((mem_Vec_iff hyp _).2 ⟨_, _, rfl⟩)
    · show transpose hyp (A 7) * A 3 ∈ Vec hyp
      rw [transpose_algebraMap, ← map_mul]; exact algebraMap_mem_Vec hyp _
    · show transpose hyp (A 3) * 1 ∈ Vec hyp
      rw [mul_one, transpose_algebraMap]; exact algebraMap_mem_Vec hyp _
    · show transpose hyp 1 * 0 ∈ Vec hyp
      rw [mul_zero]; exact zero_mem _
  · interval_cases j
    · show hypNorm (transpose hyp (A 3)) < hypNorm (transpose hyp (A 7))
      rw [transpose_algebraMap, transpose_algebraMap]
      simp [hypNorm, hA0, h37.symm, h17.symm]
    · show hypNorm (transpose hyp 1) < hypNorm (transpose hyp (A 3))
      rw [transpose_one', transpose_algebraMap]
      simp [hypNorm, hA0, h13.symm]
    · show hypNorm (transpose hyp 0) < hypNorm (transpose hyp 1)
      rw [map_zero, transpose_one']
      simp [hypNorm]

theorem hyp_key : 1 + A 2 * (A (-1/2) + ιh (1, 0)) = ιh (2, 0) := by
  rw [mul_add, ← map_mul, ← Algebra.smul_def, ← map_smul, Prod.smul_mk, smul_eq_mul,
    smul_zero, mul_one, show (2 : ℚ) * (-1/2) = -1 by norm_num, map_neg, map_one]
  abel

theorem gcdCoeffs_hyp : gcdCoeffs hyp hypP 2 = (-A 2, ιh (2, 0)) := by
  change ((0 : Clf hyp) - 1 * A 2, 1 - (0 - 1 * A 2) * (A (-1/2) + ιh (1, 0))) = _
  rw [← hyp_key]
  ext
  · simp
  · simp only; noncomm_ring

theorem ιh_two_ne_zero : ιh (2, 0) ≠ 0 := by
  intro h
  apply clfι_hyp_ne_zero
  have e : ιh (2, 0) = (2 : ℚ) • ιh (1, 0) := by
    rw [← map_smul, Prod.smul_mk, smul_eq_mul, smul_zero, mul_one]
  rw [e] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

theorem stepMatrix_mul_one_one {q' : QuadraticForm ℚ (ℚ × ℚ)} (x y : Clf q') :
    (stepMatrix q' x * stepMatrix q' y) 1 1 = 1 + x * y := by
  simp [stepMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Counterexample to `alg:gcd-coefs` for isotropic paravector forms (L404 reading).**
For the hyperbolic plane `hyp` over `ℚ` and `𝒪 = Clf(hyp)` (a `*`-stable subring, right
Clifford-Euclidean for `hypNorm`), the run `hypS`/`hypP` of `alg:gcd` from
`a = -1/2 + 7v`, `b = 7` (`v = ι(1,0)`, `v² = 0`) has all quotients `q_1 = -1/2 + v`, `q_2 = 2`,
`q_3 = 3` invertible paravectors, so every step matrix `S(q_j)` is Clifford `GL_2`; but its
output `d = 2v` of `gcdcoeffs_L(a,b) = (c, d)` is not in `C^× ∪ {0}`, and the product
`S(q_2) S(q_1)` is not Clifford `GL_2`. -/
theorem gcd_coeffs_not_inMon_hyp :
    WeakEuclidean.IsRightCliffordEuclideanWith (⊤ : Subring (Clf hyp)) hypNorm ∧
      IsGcdRun (⊤ : Subring (Clf hyp)) (InMon hyp) hypNorm 2 hypS hypP ∧
      (∀ j, 1 ≤ j → j ≤ 3 → IsGL2 hyp (stepMatrix hyp (hypP j))) ∧
      (gcdCoeffs hyp hypP 2).1 * hypS 0 + (gcdCoeffs hyp hypP 2).2 * hypS 1 = hypS 3 ∧
      ¬ InMon hyp (gcdCoeffs hyp hypP 2).2 ∧
      ¬ IsGL2 hyp (stepMatrix hyp (hypP 2) * stepMatrix hyp (hypP 1)) := by
  have hnot : ¬ InMon hyp (ιh (2, 0)) := not_inMon_of_isotropic hyp (hyp_zero_snd 2) ιh_two_ne_zero
  refine ⟨top_isRightCliffordEuclidean_hyp, isGcdRun_hyp, fun j h1 h2 => ?_,
    (run_bezout isGcdRun_hyp).2.2, by rw [gcdCoeffs_hyp]; exact hnot, fun h => hnot ?_⟩
  · interval_cases j
    · exact stepMatrix_isGL2 hyp (x := hypP 1) ((mem_Vec_iff hyp _).2 ⟨_, _, rfl⟩)
        (inMon_para hyp _ _ (by rw [hyp_zero_snd]; norm_num))
    · exact stepMatrix_isGL2 hyp (x := hypP 2) (algebraMap_mem_Vec hyp _) (inMon_A (by norm_num))
    · exact stepMatrix_isGL2 hyp (x := hypP 3) (algebraMap_mem_Vec hyp _) (inMon_A (by norm_num))
  · have := h.mon 1 1
    rwa [stepMatrix_mul_one_one, show hypP 2 = A 2 from rfl,
      show hypP 1 = A (-1/2) + ιh (1, 0) from rfl, hyp_key] at this

end Hyperbolic

end CliffAuto.Orders.GcdCoeffsMonoid
