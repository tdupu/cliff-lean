import CliffAuto.Representability.McInroySpinCorankOne
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic

/-!
# `thm:mcinroy-correction`, Conrad clause, corank 1: the kernel of the vector action is `{±1}`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:mcinroy-correction` (label line 788, statement lines 789-790):

> Here `Spin_Q` is the group functor of Definition `defn:spin`; at the primes dividing
> `2d_1⋯d_{n-1}` the form `Q` is degenerate, and there `Spin_Q` is not the spin group of a
> non-degenerate quadratic space in the sense of [Conrad2014, Appendix C].

**This file is a PROXY for the Conrad clause and does not prove it.** It settles option (A) of
NIGHT-QUEUE item 38: when the polar radical of the form is a single line `⟨r⟩` (corank 1), an
element of `Spin_Q` (`defn:spin`) acting trivially on vectors is `±1`. So in corank 1 the kernel
of `Spin_Q(𝔽_p) → O(Q_{𝔽_p})` is `{±1}`, the same as for a non-degenerate space. This confirms
the informal sketch in the docstring of `McInroySpinDegenerate` (item 27), and it shows that the
kernel does not distinguish `Spin_Q(𝔽_p)` from a non-degenerate spin group in corank 1; the
distinguishing feature there is the normal unipotent subgroup of `McInroySpinCorankOne`.

## The parity question

Write `V = U ⊥ ⟨r⟩` with `U` non-degenerate. For `Q = bigQ M`, `dim V = m + 3`, so
`dim U = m + 2`, and its parity is that of `m`. The candidate `1 + c ι(r) ω_U` (`ω_U` the volume
element of `U`) is never an extra kernel element: if `dim U` is odd, `ι(r) ω_U` is even but
anticommutes with every vector of `U`; if `dim U` is even, `ι(r) ω_U` commutes with all of `V`
but is odd, so `1 + c ι(r) ω_U` is not in the even part. The proof below does not split by
parity: it never chooses `U`.

## Method

`ι_mul_sub_involute_mul_ι`: `ι(v) x - x̂ ι(v) = B(v, ·) ⌋ x` for every `x` (`x̂ = involute x`,
`B` the polar form, `⌋` Mathlib's `contractLeft`). So an `x` graded-commuting with all vectors is
killed by every contraction `d ⌋` with `d` in the range of `v ↦ B(v, ·)`; in corank 1 that range
is exactly the annihilator of `r` (`exists_polarBilin_eq_of_apply_eq_zero`, a dimension count).
Fixing `d₀` with `d₀ r = 1`, every `d ⌋ x` equals `d(r) • (d₀ ⌋ x)`, and `d₀ ⌋ x` is killed by
every contraction, hence a scalar `c` (Tau Ceti's
`CliffordAlgebra.exists_eq_algebraMap_of_contractLeft_eq_zero`). Then `x - c ι(r)` is killed by
every contraction, hence a scalar.

## Results

General (field `K`, `2` invertible, `V` finite-dimensional, `r ≠ 0` radical, every radical vector
a multiple of `r`):
* `ι_mul_sub_involute_mul_ι` (any commutative ring, any form): the commutator identity above.
* `involute_mul_ι_eq_iff_corank_one`: the graded centre is `K ⊕ K ι(r)`:
  `(∀ v, x̂ ι(v) = ι(v) x) ↔ ∃ a c, x = a + c ι(r)`.
* `eq_algebraMap_of_even_of_commute_corank_one`: an even `x` commuting with every vector is a
  scalar.
* `glgSpin_commute_iff_corank_one`: `g ∈ glgSpin Q` commutes with every vector iff `g = ±1`.

For `Q_{𝔽_p}`, `p` odd, `(M + Mᵀ) mod p` of corank exactly 1 (hypotheses of
`McInroySpinCorankOne.mcinroy_spin_corank_one`):
* `mcinroy_spin_kernel_corank_one`: `g ∈ Spin_Q(𝔽_p)` with `g ι(v) = ι(v) g` for all `v` iff
  `g = ±1`.

## Divergences

* Proxy only: Conrad's spin group of a non-degenerate quadratic space is not formalized.
* "Corank 1" is the hypothesis that every polar-radical vector is a multiple of `r`
  (for `Qp M p`: `hcorank`, as in `McInroySpinCorankOne`). Corank `≥ 2` is the opposite case,
  covered by `McInroySpinDegenerate.mcinroy_spin_kernel` (kernel strictly larger than `{±1}`).
* `p = 2` is excluded (`2` must be invertible).
* "Acts trivially on vectors" is stated as `g ι(v) = ι(v) g`; for `g ∈ glgSpin`, whose inverse is
  `g^*` (`McInroySpinCorankOne.reverse_mul_self_of_mem_glgSpin`), this is equivalent to
  `g ι(v) g^* = ι(v)`.

## Sources

`ι_mul_sub_involute_mul_ι` is the polar-form version of the private lemma
`two_smul_contractLeft_associated` of `TauCeti/LinearAlgebra/CliffordAlgebra/Basic.lean`; the
proof follows it.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 38) on 2026-11-13, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

namespace CliffAuto.Representability.McInroySpinKernelCorankOne

open CliffAuto.Representability.McInroySpinDegenerate
  CliffAuto.Representability.McInroySpinCorankOne

section CommRing

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V}

/-- `ι(v) x - x̂ ι(v) = B(v, ·) ⌋ x`, `B` the polar form, `x̂ = involute x`. -/
theorem ι_mul_sub_involute_mul_ι (v : V) (x : CliffordAlgebra Q) :
    ι Q v * x - involute x * ι Q v = contractLeft (QuadraticMap.polarBilin Q v) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add x y hx hy =>
      rw [map_add, map_add, ← hx, ← hy, mul_add, add_mul]
      abel
  | ι_mul x a hx =>
      rw [contractLeft_ι_mul, ← hx, QuadraticMap.polarBilin_apply_apply, Algebra.smul_def,
        ← ι_mul_ι_add_swap v a, map_mul, involute_ι]
      noncomm_ring

end CommRing

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [Invertible (2 : K)] in
/-- In corank 1, every functional vanishing on the radical line is `B(v, ·)` for some `v`. -/
theorem exists_polarBilin_eq_of_apply_eq_zero {r : V}
    (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (hline : ∀ s, (∀ m, QuadraticMap.polar Q s m = 0) → s ∈ K ∙ r)
    (d : Module.Dual K V) (hd : d r = 0) : ∃ v, QuadraticMap.polarBilin Q v = d := by
  let A : V →ₗ[K] Module.Dual K V := QuadraticMap.polarBilin Q
  have hker : LinearMap.ker A = K ∙ r := by
    ext s
    rw [LinearMap.mem_ker]
    constructor
    · intro hs
      exact hline s fun m => by
        have := LinearMap.congr_fun hs m
        simpa [A] using this
    · intro hs
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
      ext m
      simp [A, hr m]
  have hle : LinearMap.range A ≤ (K ∙ r).dualAnnihilator := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [A, QuadraticMap.polar_comm Q v r, hr v]
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (K ∙ r)
  rw [hker] at h1
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hdmem : d ∈ (K ∙ r).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, hd, smul_zero]
  rw [← heq] at hdmem
  exact hdmem

/-- **The graded centre in corank 1 is `K ⊕ K ι(r)`.** If the polar radical of `Q` is the line
`K ∙ r` (`r ≠ 0`), then `x` graded-commutes with every vector (`x̂ ι(v) = ι(v) x`) iff
`x = a + c ι(r)`. -/
theorem involute_mul_ι_eq_iff_corank_one {r : V} (hr0 : r ≠ 0)
    (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (hline : ∀ s, (∀ m, QuadraticMap.polar Q s m = 0) → s ∈ K ∙ r) (x : CliffordAlgebra Q) :
    (∀ v, involute x * ι Q v = ι Q v * x) ↔
      ∃ a c : K, x = algebraMap K _ a + c • ι Q r := by
  constructor
  · intro hx
    have hD : ∀ d : Module.Dual K V, d r = 0 → contractLeft d x = 0 := by
      intro d hd
      obtain ⟨v, rfl⟩ := exists_polarBilin_eq_of_apply_eq_zero hr hline d hd
      rw [← ι_mul_sub_involute_mul_ι, hx v, sub_self]
    obtain ⟨e, he⟩ : ∃ e : Module.Dual K V, e r ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hr0 ((Module.forall_dual_apply_eq_zero_iff K r).1 hcon)
    set d₀ : Module.Dual K V := (e r)⁻¹ • e with hd₀def
    have hd₀ : d₀ r = 1 := by
      rw [hd₀def, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ he]
    set y := contractLeft d₀ x with hydef
    have hsplit : ∀ d : Module.Dual K V, contractLeft d x = d r • y := by
      intro d
      have := hD (d - d r • d₀) (by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, hd₀, smul_eq_mul, mul_one, sub_self])
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at this
      exact this
    have hy : ∀ d : Module.Dual K V, contractLeft d y = 0 := by
      intro d
      rw [hydef, contractLeft_comm, hsplit d, map_smul, hydef,
        contractLeft_contractLeft, smul_zero, neg_zero]
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_contractLeft_eq_zero Q y hy
    have hz : ∀ d : Module.Dual K V, contractLeft d (x - c • ι Q r) = 0 := by
      intro d
      rw [map_sub, map_smul, contractLeft_ι, hsplit d, hc, Algebra.smul_def, Algebra.smul_def,
        ← map_mul, ← map_mul, mul_comm, sub_self]
    obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_contractLeft_eq_zero Q _ hz
    exact ⟨a, c, by rw [← ha, sub_add_cancel]⟩
  · rintro ⟨a, c, rfl⟩ v
    rw [map_add, AlgHom.commutes, map_smul, involute_ι, add_mul, mul_add, Algebra.commutes,
      smul_mul_assoc, mul_smul_comm, ι_radical_anticomm hr v, smul_neg, neg_mul,
      ← smul_neg, ← neg_mul]

/-- **An even element commuting with every vector is a scalar (corank 1).** -/
theorem eq_algebraMap_of_even_of_commute_corank_one {r : V} (hr0 : r ≠ 0)
    (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (hline : ∀ s, (∀ m, QuadraticMap.polar Q s m = 0) → s ∈ K ∙ r) {x : CliffordAlgebra Q}
    (he : x ∈ evenOdd Q 0) (hx : ∀ v, x * ι Q v = ι Q v * x) :
    ∃ a : K, x = algebraMap K _ a := by
  have hinv := involute_eq_of_mem_even he
  obtain ⟨a, c, hac⟩ := (involute_mul_ι_eq_iff_corank_one hr0 hr hline x).1
    (fun v => by rw [hinv, hx v])
  refine ⟨a, ?_⟩
  have h2 : ι Q ((2 * c) • r) = 0 := by
    have := hinv
    rw [hac, map_add, AlgHom.commutes, map_smul, involute_ι, add_right_inj, smul_neg,
      neg_eq_iff_add_eq_zero, ← add_smul, ← two_mul] at this
    rw [map_smul, this]
  rw [← map_zero (ι Q), CliffordAlgebra.ι_injective Q |>.eq_iff, smul_eq_zero] at h2
  have hc : c = 0 := by
    rcases h2 with h | h
    · exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero (2 : K))
    · exact absurd h hr0
  rw [hac, hc, zero_smul, add_zero]

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- `-1 ∈ glgSpin Q`. -/
theorem neg_one_mem_glgSpin : (-1 : CliffordAlgebra Q) ∈ glgSpin Q := by
  refine mem_glgSpin_of (neg_mem (SpinGroupBridge.mem_even_iff_mem_evenOdd.1 (one_mem _)))
    (by rw [map_neg, reverse.map_one, neg_mul_neg, one_mul]) fun m => ⟨m, ?_⟩
  rw [map_neg, reverse.map_one, neg_mul, one_mul, neg_mul, mul_neg, mul_one, neg_neg]

omit [Invertible (2 : K)] [FiniteDimensional K V] in
theorem one_mem_glgSpin : (1 : CliffordAlgebra Q) ∈ glgSpin Q :=
  mem_glgSpin_of (SpinGroupBridge.mem_even_iff_mem_evenOdd.1 (one_mem _))
    (by rw [reverse.map_one, one_mul]) fun m => ⟨m, by rw [reverse.map_one, one_mul, mul_one]⟩

/-- **Kernel of the vector action in corank 1.** If the polar radical of `Q` is the line
`K ∙ r`, then an element of `glgSpin Q` (`defn:spin`) commuting with every vector is `±1`, and
conversely. -/
theorem glgSpin_commute_iff_corank_one {r : V} (hr0 : r ≠ 0)
    (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (hline : ∀ s, (∀ m, QuadraticMap.polar Q s m = 0) → s ∈ K ∙ r) (g : CliffordAlgebra Q) :
    (g ∈ glgSpin Q ∧ ∀ v, g * ι Q v = ι Q v * g) ↔ g = 1 ∨ g = -1 := by
  constructor
  · rintro ⟨hg, hc⟩
    obtain ⟨a, rfl⟩ := eq_algebraMap_of_even_of_commute_corank_one hr0 hr hline hg.1 hc
    have h1 := hg.2.2.1
    rw [reverse.commutes, ← map_mul, ← map_one (algebraMap K (CliffordAlgebra Q)),
      (algebraMap_injective Q).eq_iff, mul_self_eq_one_iff] at h1
    rcases h1 with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (by rw [map_neg, map_one])
  · rintro (rfl | rfl)
    · exact ⟨one_mem_glgSpin, fun v => by rw [one_mul, mul_one]⟩
    · exact ⟨neg_one_mem_glgSpin, fun v => by rw [neg_one_mul, mul_neg_one]⟩

end Field

section BigQ

open CliffAuto.Intro CliffAuto.Representability.McInroyDegenerate Matrix

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (p : ℕ) [Fact p.Prime]

/-- **`thm:mcinroy-correction`, proxy for the Conrad clause, corank 1, kernel (option (A)).**
For `p` odd and `(M + Mᵀ) mod p` of corank exactly 1 (null vector `u`, every null vector a
multiple of `u`), an element `g ∈ Spin_Q(𝔽_p)` with `g ι(v) = ι(v) g` for every
`v ∈ W_Q ⊗ 𝔽_p` is `1` or `-1`, and both occur. So the kernel of the vector action is `{±1}`, as
for a non-degenerate space: in corank 1 the kernel does not detect the degeneracy. This is a
proxy, NOT Conrad's definition. -/
theorem mcinroy_spin_kernel_corank_one (hp2 : p ≠ 2) {u : Fin m → ZMod p} (hu0 : u ≠ 0)
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0)
    (hcorank : ∀ v, (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ v = 0 → v ∈ ZMod p ∙ u)
    (g : CliffordAlgebra (Qp M p)) :
    (g ∈ glgSpin (Qp M p) ∧ ∀ v, g * ι (Qp M p) v = ι (Qp M p) v * g) ↔ g = 1 ∨ g = -1 := by
  have : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod p hp2)
  have hr0 : rVec p u ≠ 0 := fun h => hu0 (congrArg (fun v => v.1.1) h)
  exact glgSpin_commute_iff_corank_one hr0 (rVec_radical M p hu)
    (fun s hs => (radical_Qp_iff M p hp2 hu hcorank s).1 hs) g

end BigQ

end CliffAuto.Representability.McInroySpinKernelCorankOne
