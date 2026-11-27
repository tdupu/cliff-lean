import CliffAuto.Orders.QuasiEuclidean
import CliffAuto.Orders.RatiosCoeffs
import CliffAuto.Orders.NoZeroDivisors

/-!
# Correctness of `alg:gcd` and `alg:gcd-coefs` (left GCD and its coefficients)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Algorithm
`alg:gcd` (L2999-3013) and Algorithm `alg:gcd-coefs` (L3018-3042). NIGHT-QUEUE item 42.

## What the tex says

* `alg:gcd` (L3000-3012): "Let `R` be Clifford-Euclidean, and assume that `0` is the only
  zero-divisor in `R^mon` ... so that `N(r)=0` forces `r=0`. Since `R=R^*`, applying `*` to the
  right division of Definition `def:clifford-euclidean` gives the left division `y=qx+r` used
  below. Given `a,b ∈ R^mon` with `a^*b` a vector we compute the element `g ∈ R` such that
  `Ra + Rb = Rg`. Set `r_{-1}=a` and `r_0=b` and define inductively `q_j` and `r_j` for
  `j ≥ 1` by `r_{j-2} = q_j r_{j-1} + r_j`. ... Eventually this algorithm produces some `n` with
  `r_{n+1}=0` so that `r_n` is an element such that `Rr_n=Ra+Rb`. ... It is useful to note that
  ... we always have `q_j ∈ Vec(K)` for `j=1,…,n` and `r_jr_{j-1}^{-1} ∈ Vec(K)` for
  `j=0,…,n+1`."
* `alg:gcd-coefs` (L3018-3042): "`gcdcoeffs_L` ... accepts `a,b ∈ R^mon` with `ab^{-1}` a vector
  and returns Clifford monoid elements `c,d` such that `c a + d b = gcd_L(a,b)`", with
  `(c,d) = (0,1)` if `n = 0`, and otherwise `c_1 = 1`, `d_1 = -q_n`, `c_{j+1} = d_j`,
  `d_{j+1} = c_j - d_j q_{n-j}`, `(c,d) = (c_n,d_n)`.

**Side.** Both algorithms are LEFT: left division `y = q x + r`, left ideals `Ra + Rb = Rg`,
left combination `c a + d b = g`. This file follows the tex exactly on this point; it is the
`*`-image of the right algorithm of `rem:left-vs-right-division` (`QuasiEuclidean`), which uses
`a = b t + r` and right ideals `a𝒪 + b𝒪 = g𝒪`.

## Encoding

A run of the algorithm is `IsGcdRun O M N n s p` with `s j = r_{j-1}` and `p j = q_j` (the
index shift of `QuasiEuclidean.IsRightQEPairSeq`): `s 0 = a`, `s 1 = b`, `s (n+2) = r_{n+1} = 0`,
`s j ≠ 0` for `1 ≤ j ≤ n+1` (so `r_n = s (n+1)` is the last nonzero remainder), all `s j` in
`R^mon = 𝒪 ∩ M`, all `p j` (`1 ≤ j ≤ n+1`) in `𝒪 ∩ Vec(K)`, the division identities
`s (j-1) = p j * s j + s (j+1)` (`r_{j-2} = q_j r_{j-1} + r_j`, `1 ≤ j ≤ n+1`), the vector
conditions `s j ^* s (j+1) ∈ Vec` (`r_{j-1}^* r_j ∈ Vec`, `0 ≤ j ≤ n+1`), and the strict descent
`N(s (j+1) ^*) < N(s j ^*)` of the left norm `x ↦ N(x^*)` (L2996), which is the termination
measure. `leftSpan O a b = 𝒪a + 𝒪b`, `leftPrincipal O g = 𝒪g`. The coefficients are the existing
`CliffAuto.Orders.gcdCoeffs q p n` of `RatiosCoeffs.lean`, which encodes exactly the recurrence
of `alg:gcd-coefs`.

## Main results

* `gcd_correct` (generic core): for a subring with a division structure `GcdHyp`, every
  admissible input has a terminating run, `𝒪a + 𝒪b = 𝒪 r_n`, `r_n ∈ R^mon`, `r_n ≠ 0`, and
  `c a + d b = r_n` with `(c, d) = gcdCoeffs q p n ∈ 𝒪²`.
* `gcd_correct_CM`: L2944 reading (`R^mon = 𝒪 ∩ cliffordMonoid`,
  `CoveringRadius.IsRightCliffordEuclideanWith`), under the tex's hypothesis (`hz`) and the
  hypothesis `hT` that `*` preserves `R^mon` (see Divergences).
* `gcd_correct_CM_anisotropic`: L2944 reading for strongly anisotropic `(W, q)`: `hz` and `hT`
  are derived (`no_zero_divisors`, `gl2s_transpose_mem_mon`), and the coefficients `c, d` lie in
  `R^mon` with `c d^* ∈ Vec` (`ratios_of_coeffs`), which is the "Clifford monoid elements"
  claim of `alg:gcd-coefs`.
* `gcd_correct_InMon`: L404 reading (`R^mon = 𝒪 ∩ (C^× ∪ {0})`,
  `WeakEuclidean.IsRightCliffordEuclideanWith`), any field, no extra hypothesis (`hz` follows
  from condition 1, and `*` preserves `C^× ∪ {0}`).

## Existing declarations reused (one per step)

* Right division step: `CoveringRadius.IsRightCliffordEuclideanWith` (condition 3) /
  `WeakEuclidean.IsRightCliffordEuclideanWith` (condition 2), applied to `(b^*, a^*)`.
* `N(r) > 0` for nonzero `r`: `hz` (CM reading), `QuasiEuclidean.norm_pos_of` (InMon reading).
* `rem:still-vec` (the next pair still satisfies the vector condition): the conjugation property
  `QuasiEuclidean.cm_conj` / `ClosedUnderConj.InMon.conj_mem_Vec` (as in
  `QuasiEuclidean.still_vec_cm` / `WeakEuclidean.still_vec`, transposed).
* `*` preserves `𝒪`: `hE.1` / `WeakEuclidean.star_mem`; `*` preserves `R^mon`:
  `Clifford.gl2s_transpose_mem_mon` (anisotropic), `ClosedUnderConj.transposeUnit_mem` (InMon).
* No zero-divisors (anisotropic `hz`): `CliffAuto.Orders.no_zero_divisors`.
* Coefficient recurrence: `CliffAuto.Orders.gcdCoeffs`, `gcdCoeffAux`; coefficients in `R^mon`:
  `CliffAuto.Orders.ratios_of_coeffs` (`eqn:ratios-of-coeffs`).
* The right-sided analogue of the descent (termination only, no data on the run) is
  `QuasiEuclidean.quasiEuclidean_of_euclideanCM`; it is not reused because its conclusion
  `IsRightQEPair` records neither the side (it is right) nor the monoid/vector data.

## Divergences

* **`*` preserves `R^mon` (`hT`).** L2996 ("a right Clifford-Euclidean order is also left
  Clifford-Euclidean, for the norm `x ↦ N(x^*)`") and L3001 need `x^* ∈ R^mon` for
  `x ∈ R^mon`. In the L404 reading this is automatic; in the L2944 reading it is proved here
  only for strongly anisotropic forms (`gl2s_transpose_mem_mon`), so `gcd_correct_CM` takes it
  as a hypothesis.
* **The vector conditions** are stated as `r_{j-1}^* r_j ∈ Vec` (the footnote's form, L3002:
  "`a^*b` a vector ... equivalent to `ab^{-1}` being a vector"), not as `r_j r_{j-1}^{-1} ∈ Vec`;
  the ratio form needs `r_{j-1}` invertible, which is not available in the L2944 reading
  without anisotropy. `alg:gcd-coefs` (L3020) states the input condition as `ab^{-1}` a vector;
  here it is `a^* b ∈ Vec`, as in `alg:gcd`.
* `b ≠ 0` is assumed (the tex divides by `r_0 = b` at `j = 1`).
* The quotients `q_j ∈ Vec(K)` are recorded for `1 ≤ j ≤ n+1` (the tex says `j ≤ n`; `q_{n+1}`
  is also a vector), and they lie in `𝒪`.
* `alg:gcd-coefs` says only "Let `R` be Clifford-Euclidean"; it runs `alg:gcd`, so it inherits
  `alg:gcd`'s hypothesis. The coefficients are proved to lie in `𝒪` in general, and in `R^mon`
  only in the anisotropic corollary (via `eqn:ratios-of-coeffs`).
* Norms are total functions `Clf → ℕ`; "order" is replaced by `*`-stable subring, as in
  `CoveringRadius` / `WeakEuclidean`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.GcdAlgorithm

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj

/-! ### Generic core -/

section Core

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

/-- The left ideal `𝒪a + 𝒪b`. -/
def leftSpan (O : Subring (Clf q)) (a b : Clf q) : Set (Clf q) :=
  {z | ∃ s ∈ O, ∃ t ∈ O, z = s * a + t * b}

/-- The principal left ideal `𝒪g`. -/
def leftPrincipal (O : Subring (Clf q)) (g : Clf q) : Set (Clf q) :=
  {z | ∃ u ∈ O, z = u * g}

/-- The left division structure used by `alg:gcd`, for `R^mon = 𝒪 ∩ M` and a right norm `N`:
`*` preserves `𝒪` and `R^mon`, `R^mon` conjugates vectors to vectors, nonzero elements of
`R^mon` have positive norm (the hypothesis of `alg:gcd`), and the right division of
`def:clifford-euclidean`. -/
structure GcdHyp (O : Subring (Clf q)) (M : Clf q → Prop) (N : Clf q → ℕ) : Prop where
  star : ∀ x ∈ O, transpose q x ∈ O
  mon_star : ∀ x ∈ O, M x → M (transpose q x)
  zero : M 0
  conj : ∀ x, M x → ∀ v ∈ Vec q, x * v * transpose q x ∈ Vec q
  pos : ∀ x ∈ O, M x → x ≠ 0 → 0 < N x
  div : ∀ x ∈ O, M x → ∀ y ∈ O, M y → 0 < N x → x * transpose q y ∈ Vec q →
    ∃ c ∈ O, c ∈ Vec q ∧ ∃ r ∈ O, M r ∧ y = x * c + r ∧ N r < N x

/-- A complete run of `alg:gcd` (L3004-3012), with `s j = r_{j-1}` and `p j = q_j`. -/
def IsGcdRun (O : Subring (Clf q)) (M : Clf q → Prop) (N : Clf q → ℕ) (n : ℕ)
    (s p : ℕ → Clf q) : Prop :=
  (∀ j ≤ n + 2, s j ∈ O ∧ M (s j)) ∧
  (∀ j, 1 ≤ j → j ≤ n + 1 → s j ≠ 0) ∧ s (n + 2) = 0 ∧
  (∀ j, 1 ≤ j → j ≤ n + 1 → p j ∈ O ∧ p j ∈ Vec q) ∧
  (∀ j, 1 ≤ j → j ≤ n + 1 → s (j - 1) = p j * s j + s (j + 1)) ∧
  (∀ j ≤ n + 1, transpose q (s j) * s (j + 1) ∈ Vec q) ∧
  (∀ j, 1 ≤ j → j ≤ n + 1 → N (transpose q (s (j + 1))) < N (transpose q (s j)))

variable {O : Subring (Clf q)} {M : Clf q → Prop} {N : Clf q → ℕ}

theorem run_base (hH : GcdHyp O M N) {a b c : Clf q} (haO : a ∈ O) (ha : M a) (hbO : b ∈ O)
    (hb : M b) (hb0 : b ≠ 0) (hcO : c ∈ O) (hcV : c ∈ Vec q) (e : a = c * b)
    (hv : transpose q a * b ∈ Vec q) (hlt : N (transpose q 0) < N (transpose q b)) :
    IsGcdRun O M N 0 (fun j => match j with | 0 => a | 1 => b | _ => 0) (fun _ => c) := by
  refine ⟨fun j hj => ?_, fun j h1 h2 => ?_, rfl, fun _ _ _ => ⟨hcO, hcV⟩, fun j h1 h2 => ?_,
    fun j hj => ?_, fun j h1 h2 => ?_⟩
  · interval_cases j
    · exact ⟨haO, ha⟩
    · exact ⟨hbO, hb⟩
    · exact ⟨O.zero_mem, hH.zero⟩
  · interval_cases j; exact hb0
  · interval_cases j; simpa using e
  · interval_cases j
    · exact hv
    · simp
  · interval_cases j; exact hlt

theorem run_cons {a b t r : Clf q} {n : ℕ} {s p : ℕ → Clf q}
    (haO : a ∈ O) (ha : M a) (hb0 : b ≠ 0) (htO : t ∈ O) (htV : t ∈ Vec q)
    (e : a = t * b + r) (hv : transpose q a * b ∈ Vec q)
    (hlt : N (transpose q r) < N (transpose q b))
    (h0 : s 0 = b) (h1 : s 1 = r) (hrun : IsGcdRun O M N n s p) :
    IsGcdRun O M N (n + 1) (fun j => match j with | 0 => a | k + 1 => s k)
      (fun j => match j with | 0 => 0 | 1 => t | k + 2 => p (k + 1)) := by
  obtain ⟨hs, hne, hz, hp, heq, hvec, hdec⟩ := hrun
  refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_, hz, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_,
    fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · rcases j with _ | k
    · exact ⟨haO, ha⟩
    · exact hs k (by omega)
  · rcases j with _ | _ | k
    · omega
    · show s 0 ≠ 0; rw [h0]; exact hb0
    · exact hne (k + 1) (by omega) (by omega)
  · rcases j with _ | _ | k
    · omega
    · exact ⟨htO, htV⟩
    · exact hp (k + 1) (by omega) (by omega)
  · rcases j with _ | _ | k
    · omega
    · show a = t * s 0 + s 1; rw [h0, h1]; exact e
    · exact heq (k + 1) (by omega) (by omega)
  · rcases j with _ | k
    · show transpose q a * s 0 ∈ Vec q; rw [h0]; exact hv
    · exact hvec k (by omega)
  · rcases j with _ | _ | k
    · omega
    · show N (transpose q (s 1)) < N (transpose q (s 0)); rw [h0, h1]; exact hlt
    · exact hdec (k + 1) (by omega) (by omega)

/-- **Termination of `alg:gcd`.** By strong induction on the left norm `N(b^*)`. -/
theorem exists_run (hH : GcdHyp O M N) :
    ∀ a b : Clf q, a ∈ O → M a → b ∈ O → M b → b ≠ 0 → transpose q a * b ∈ Vec q →
      ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O M N n s p := by
  suffices key : ∀ m, ∀ a b : Clf q, N (transpose q b) = m → a ∈ O → M a → b ∈ O → M b →
      b ≠ 0 → transpose q a * b ∈ Vec q → ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O M N n s p from
    fun a b => key _ a b rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hm haO ha hbO hb hb0 hv
    have hbt0 : transpose q b ≠ 0 := fun h => hb0 (by rw [← transpose_transpose q b, h, map_zero])
    have hpos := hH.pos _ (hH.star b hbO) (hH.mon_star b hbO hb) hbt0
    have hv' : transpose q b * transpose q (transpose q a) ∈ Vec q := by
      have := transpose_mem_Vec q hv; rwa [transpose_mul] at this
    obtain ⟨c, hcO, hcV, r, hrO, hrM, e, hlt⟩ := hH.div _ (hH.star b hbO) (hH.mon_star b hbO hb)
      _ (hH.star a haO) (hH.mon_star a haO ha) hpos hv'
    have ea : a = c * b + transpose q r := by
      have := congrArg (transpose q) e
      rwa [transpose_transpose, map_add, transpose_mul, transpose_transpose,
        transpose_eq_self_of_mem_Vec q hcV] at this
    have hvr : transpose q b * transpose q r ∈ Vec q := by
      have er : transpose q r = a - c * b := by rw [ea]; abel
      have hba : transpose q b * a ∈ Vec q := by rwa [transpose_transpose] at hv'
      have hc := hH.conj _ (hH.mon_star b hbO hb) c hcV
      rw [transpose_transpose] at hc
      rw [er, mul_sub, ← mul_assoc]
      exact sub_mem hba hc
    have hlt' : N (transpose q (transpose q r)) < N (transpose q b) := by
      rw [transpose_transpose]; exact hlt
    by_cases hr0 : transpose q r = 0
    · refine ⟨0, _, _, rfl, rfl, run_base hH haO ha hbO hb hb0 hcO hcV (by rw [ea, hr0, add_zero])
        hv ?_⟩
      rw [← hr0]; exact hlt'
    · obtain ⟨n, s, p, h0, h1, hrun⟩ := ih _ (hm ▸ hlt') b (transpose q r) rfl hbO hb
        (hH.star r hrO) (hH.mon_star r hrO hrM) hr0 hvr
      exact ⟨n + 1, _, _, rfl, h0, run_cons haO ha hb0 hcO hcV ea hv hlt' h0 h1 hrun⟩

/-- The coefficient recurrence of `alg:gcd-coefs` (L3026-3036):
`r_n = c_j r_{n-j-1} + d_j r_{n-j}` for `0 ≤ j ≤ n`. -/
theorem run_coeff {n : ℕ} {s p : ℕ → Clf q} (hrun : IsGcdRun O M N n s p) :
    ∀ j ≤ n, s (n + 1) = (gcdCoeffAux q p n j).1 * s (n - j) +
      (gcdCoeffAux q p n j).2 * s (n + 1 - j) := by
  obtain ⟨-, -, -, -, heq, -, -⟩ := hrun
  intro j
  induction j with
  | zero => intro _; simp [gcdCoeffAux]
  | succ j ih =>
    intro hj
    have e := heq (n - j) (by omega) (by omega)
    rw [show n - j - 1 = n - (j + 1) by omega, show n - j + 1 = n + 1 - j by omega] at e
    rw [show n + 1 - (j + 1) = n - j by omega, e]
    change s (n + 1) = (gcdCoeffAux q p n j).2 * (p (n - j) * s (n - j) + s (n + 1 - j)) +
      ((gcdCoeffAux q p n j).1 - (gcdCoeffAux q p n j).2 * p (n - j)) * s (n - j)
    rw [ih (by omega)]; noncomm_ring

theorem coeffAux_mem {n : ℕ} {p : ℕ → Clf q} (hp : ∀ j, 1 ≤ j → j ≤ n → p j ∈ O) :
    ∀ j ≤ n, (gcdCoeffAux q p n j).1 ∈ O ∧ (gcdCoeffAux q p n j).2 ∈ O := by
  intro j
  induction j with
  | zero => intro _; exact ⟨O.zero_mem, O.one_mem⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    exact ⟨h2, O.sub_mem h1 (O.mul_mem h2 (hp (n - j) (by omega) (by omega)))⟩

/-- `alg:gcd-coefs` (L3037-3041): `c a + d b = r_n` with `(c, d) = gcdcoeffs_L(a, b)`. -/
theorem run_bezout {n : ℕ} {s p : ℕ → Clf q} (hrun : IsGcdRun O M N n s p) :
    (gcdCoeffs q p n).1 ∈ O ∧ (gcdCoeffs q p n).2 ∈ O ∧
      (gcdCoeffs q p n).1 * s 0 + (gcdCoeffs q p n).2 * s 1 = s (n + 1) := by
  have h := run_coeff hrun n le_rfl
  rw [Nat.sub_self, show n + 1 - n = 1 by omega] at h
  obtain ⟨h1, h2⟩ := coeffAux_mem (O := O) (n := n) (p := p)
    (fun j h1 h2 => (hrun.2.2.2.1 j h1 (by omega)).1) n le_rfl
  exact ⟨h1, h2, h.symm⟩

/-- `alg:gcd` (L3009-3011): `𝒪 r_{-1} + 𝒪 r_0 = 𝒪 r_n`. -/
theorem run_span {n : ℕ} {s p : ℕ → Clf q} (hrun : IsGcdRun O M N n s p) :
    leftSpan O (s 0) (s 1) = leftPrincipal O (s (n + 1)) := by
  have hb := run_bezout hrun
  obtain ⟨hs, -, hz, hp, heq, -, -⟩ := hrun
  have key : ∀ m ≤ n + 1, (∃ x ∈ O, s (n + 1 - m) = x * s (n + 1)) ∧
      (∃ y ∈ O, s (n + 2 - m) = y * s (n + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⟨1, O.one_mem, by simp⟩, ⟨0, O.zero_mem, by simpa using hz⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := ih (by omega)
      have e := heq (n + 1 - m) (by omega) (by omega)
      rw [show n + 1 - m - 1 = n + 1 - (m + 1) by omega,
        show n + 1 - m + 1 = n + 2 - m by omega] at e
      refine ⟨⟨p (n + 1 - m) * x + y,
        O.add_mem (O.mul_mem (hp _ (by omega) (by omega)).1 hx) hy, ?_⟩, ⟨x, hx, ?_⟩⟩
      · rw [e, ex, ey]; noncomm_ring
      · rw [show n + 2 - (m + 1) = n + 1 - m by omega]; exact ex
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := key (n + 1) le_rfl
  rw [Nat.sub_self] at ex
  rw [show n + 2 - (n + 1) = 1 by omega] at ey
  ext z
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨u * x + v * y, O.add_mem (O.mul_mem hu hx) (O.mul_mem hv hy), ?_⟩
    rw [ex, ey]; noncomm_ring
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2, e⟩ := hb
    refine ⟨u * (gcdCoeffs q p n).1, O.mul_mem hu h1, u * (gcdCoeffs q p n).2, O.mul_mem hu h2, ?_⟩
    rw [← e]; noncomm_ring

/-- **Correctness of `alg:gcd` and `alg:gcd-coefs` (generic core).** For `a, b ∈ R^mon`,
`b ≠ 0`, `a^* b ∈ Vec`: the algorithm terminates with a run `(n, s, p)`
(`s j = r_{j-1}`, `p j = q_j`), `𝒪a + 𝒪b = 𝒪 r_n` with `r_n = s (n+1) ∈ R^mon` nonzero, and
`c a + d b = r_n` for `(c, d) = gcdcoeffs_L(a, b) ∈ 𝒪²`. -/
theorem gcd_correct (hH : GcdHyp O M N) {a b : Clf q} (haO : a ∈ O) (ha : M a) (hbO : b ∈ O)
    (hb : M b) (hb0 : b ≠ 0) (hv : transpose q a * b ∈ Vec q) :
    ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O M N n s p ∧
      leftSpan O a b = leftPrincipal O (s (n + 1)) ∧
      s (n + 1) ∈ O ∧ M (s (n + 1)) ∧ s (n + 1) ≠ 0 ∧
      (gcdCoeffs q p n).1 ∈ O ∧ (gcdCoeffs q p n).2 ∈ O ∧
      (gcdCoeffs q p n).1 * a + (gcdCoeffs q p n).2 * b = s (n + 1) := by
  obtain ⟨n, s, p, h0, h1, hrun⟩ := exists_run hH a b haO ha hbO hb hb0 hv
  have hspan := run_span hrun
  obtain ⟨c1, c2, ce⟩ := run_bezout hrun
  rw [h0, h1] at hspan ce
  exact ⟨n, s, p, h0, h1, hrun, hspan, (hrun.1 (n + 1) (by omega)).1,
    (hrun.1 (n + 1) (by omega)).2, hrun.2.1 (n + 1) (by omega) le_rfl, c1, c2, ce⟩

end Core

/-! ### The L404 reading: `R^mon = 𝒪 ∩ (C^× ∪ {0})` -/

section InMonReading

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {q : QuadraticForm K W}

theorem inMon_transpose {x : Clf q} (hx : InMon q x) : InMon q (transpose q x) := by
  rcases hx with rfl | ⟨u, hu, rfl⟩
  · left; exact map_zero _
  · right; exact ⟨transposeUnit q u, transposeUnit_mem q hu, rfl⟩

theorem gcdHyp_InMon {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeakEuclidean.IsRightCliffordEuclideanWith O Nf) : GcdHyp O (InMon q) Nf where
  star := fun _ hx => WeakEuclidean.star_mem hE.1 hx
  mon_star := fun _ _ hx => inMon_transpose hx
  zero := Or.inl rfl
  conj := fun _ hx _ hv => InMon.conj_mem_Vec q hx hv
  pos := fun _ hxO hx h0 => QuasiEuclidean.norm_pos_of hE.2.1 hxO hx h0
  div := fun x hxO hx y hyO hy hpos hv =>
    hE.2.2 x hxO hx y hyO hy hpos (mul_mem hxO (WeakEuclidean.star_mem hE.1 hyO)) hv

/-- **`alg:gcd` / `alg:gcd-coefs`, L404 reading.** `𝒪` right Clifford-Euclidean with
`R^mon = 𝒪 ∩ (C^× ∪ {0})` (`WeakEuclidean.IsRightCliffordEuclideanWith`), any field; the
hypothesis of `alg:gcd` holds automatically here. See `gcd_correct` for the conclusion. -/
theorem gcd_correct_InMon {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : WeakEuclidean.IsRightCliffordEuclideanWith O Nf) {a b : Clf q} (haO : a ∈ O)
    (ha : InMon q a) (hbO : b ∈ O) (hb : InMon q b) (hb0 : b ≠ 0)
    (hv : transpose q a * b ∈ Vec q) :
    ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O (InMon q) Nf n s p ∧
      leftSpan O a b = leftPrincipal O (s (n + 1)) ∧
      s (n + 1) ∈ O ∧ InMon q (s (n + 1)) ∧ s (n + 1) ≠ 0 ∧
      (gcdCoeffs q p n).1 ∈ O ∧ (gcdCoeffs q p n).2 ∈ O ∧
      (gcdCoeffs q p n).1 * a + (gcdCoeffs q p n).2 * b = s (n + 1) :=
  gcd_correct (gcdHyp_InMon hE) haO ha hbO hb hb0 hv

end InMonReading

/-! ### The L2944 reading: `R^mon = 𝒪 ∩ cliffordMonoid` -/

section CMReading

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {q : QuadraticForm ℚ W}

theorem gcdHyp_CM {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : CoveringRadius.IsRightCliffordEuclideanWith q O Nf)
    (hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0)
    (hT : ∀ x ∈ O, x ∈ cliffordMonoid q → transpose q x ∈ cliffordMonoid q) :
    GcdHyp O (· ∈ cliffordMonoid q) Nf where
  star := hE.1
  mon_star := hT
  zero := gl2s_zero_mem_mon q
  conj := fun _ hx _ hv => QuasiEuclidean.cm_conj hx hv
  pos := fun x hxO hx h0 => Nat.pos_of_ne_zero fun h => h0 (hz x hxO hx h)
  div := fun x hxO hx y hyO hy hpos hv => by
    obtain ⟨c, ⟨hcO, hcV⟩, r, hrO, hrM, e, hlt⟩ :=
      hE.2.2 x hxO hx y hyO hy hpos ⟨mul_mem hxO (hE.1 y hyO), hv⟩
    exact ⟨c, hcO, hcV, r, hrO, hrM, e, hlt⟩

/-- **`alg:gcd` / `alg:gcd-coefs`, L2944 reading** (`R^mon = 𝒪 ∩ cliffordMonoid`,
`CoveringRadius.IsRightCliffordEuclideanWith`), under the hypothesis of `alg:gcd`
(`hz`: `N(r) = 0` forces `r = 0` on `R^mon`) and `hT`: `*` preserves `R^mon` (tacit at
L2996, L3001). See `gcd_correct` for the conclusion. -/
theorem gcd_correct_CM {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : CoveringRadius.IsRightCliffordEuclideanWith q O Nf)
    (hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0)
    (hT : ∀ x ∈ O, x ∈ cliffordMonoid q → transpose q x ∈ cliffordMonoid q)
    {a b : Clf q} (haO : a ∈ O) (ha : a ∈ cliffordMonoid q) (hbO : b ∈ O)
    (hb : b ∈ cliffordMonoid q) (hb0 : b ≠ 0) (hv : transpose q a * b ∈ Vec q) :
    ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O (· ∈ cliffordMonoid q) Nf n s p ∧
      leftSpan O a b = leftPrincipal O (s (n + 1)) ∧
      s (n + 1) ∈ O ∧ s (n + 1) ∈ cliffordMonoid q ∧ s (n + 1) ≠ 0 ∧
      (gcdCoeffs q p n).1 ∈ O ∧ (gcdCoeffs q p n).2 ∈ O ∧
      (gcdCoeffs q p n).1 * a + (gcdCoeffs q p n).2 * b = s (n + 1) :=
  gcd_correct (gcdHyp_CM hE hz hT) haO ha hbO hb hb0 hv

/-- **`alg:gcd` / `alg:gcd-coefs`, L2944 reading, strongly anisotropic `(W, q)`.** Both `hz`
and `hT` are derived, and the coefficients are "Clifford monoid elements" (L3020) with
`c d^* ∈ Vec` (`eqn:ratios-of-coeffs`). -/
theorem gcd_correct_CM_anisotropic [FiniteDimensional ℚ W] [Module.Finite ℚ (Clf q)]
    (ρ : Clf q →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) (hq : IsStronglyAnisotropic q ρ)
    {O : Subring (Clf q)} {Nf : Clf q → ℕ}
    (hE : CoveringRadius.IsRightCliffordEuclideanWith q O Nf)
    {a b : Clf q} (haO : a ∈ O) (ha : a ∈ cliffordMonoid q) (hbO : b ∈ O)
    (hb : b ∈ cliffordMonoid q) (hb0 : b ≠ 0) (hv : transpose q a * b ∈ Vec q) :
    ∃ n s p, s 0 = a ∧ s 1 = b ∧ IsGcdRun O (· ∈ cliffordMonoid q) Nf n s p ∧
      leftSpan O a b = leftPrincipal O (s (n + 1)) ∧
      s (n + 1) ∈ O ∧ s (n + 1) ∈ cliffordMonoid q ∧ s (n + 1) ≠ 0 ∧
      ((gcdCoeffs q p n).1 ∈ O ∧ (gcdCoeffs q p n).1 ∈ cliffordMonoid q) ∧
      ((gcdCoeffs q p n).2 ∈ O ∧ (gcdCoeffs q p n).2 ∈ cliffordMonoid q) ∧
      (gcdCoeffs q p n).1 * transpose q (gcdCoeffs q p n).2 ∈ Vec q ∧
      (gcdCoeffs q p n).1 * a + (gcdCoeffs q p n).2 * b = s (n + 1) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hz : ∀ x ∈ O, x ∈ cliffordMonoid q → Nf x = 0 → x = 0 := by
    intro x hxO hx h0
    by_contra hx0
    obtain ⟨y, -, hy0, hy⟩ := (hE.2.1 x hxO hx).1 h0
    obtain ⟨hl, hr⟩ := no_zero_divisors q ρ hρ hq hx hx0
    rcases hy with hy | hy
    · exact hy0 (hr y hy)
    · exact hy0 (hl y hy)
  have hT : ∀ x ∈ O, x ∈ cliffordMonoid q → transpose q x ∈ cliffordMonoid q :=
    fun x _ hx => gl2s_transpose_mem_mon q h2 ρ hρ hq hx
  obtain ⟨n, s, p, h0, h1, hrun, hspan, hgO, hgM, hg0, -, -, ce⟩ :=
    gcd_correct_CM hE hz hT haO ha hbO hb hb0 hv
  obtain ⟨hc, hd, hcd, -⟩ := ratios_of_coeffs q h2 ρ hρ hq O p n
    (fun j h1 h2 => hrun.2.2.2.1 j h1 (by omega))
  exact ⟨n, s, p, h0, h1, hrun, hspan, hgO, hgM, hg0, hc, hd, hcd, ce⟩

end CMReading

end CliffAuto.Orders.GcdAlgorithm
