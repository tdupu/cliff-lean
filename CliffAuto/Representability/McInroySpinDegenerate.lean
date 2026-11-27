import CliffAuto.Representability.McInroyDegenerate
import CliffAuto.Clifford.SpinGroupBridge
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# `thm:mcinroy-correction`: a Lean proxy for the Conrad clause at the degenerate primes

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:mcinroy-correction` (label line 788, statement lines 789-790):

> Here `Spin_Q` is the group functor of Definition `defn:spin`; at the primes dividing
> `2d_1⋯d_{n-1}` the form `Q` is degenerate, and there `Spin_Q` is not the spin group of a
> non-degenerate quadratic space in the sense of [Conrad2014, Appendix C].

The degeneracy clause is `McInroyDegenerate.bigQ_degenerate_iff`. The second clause refers to
Conrad's notion of the spin group of a non-degenerate quadratic space, which is not in Mathlib
and is NOT formalized here. This file proves a **proxy**: concrete structural features of
`Spin_Q(𝔽_p)` coming from the radical of `Q_{𝔽_p}`. It does not prove the blocked row.

Conventions: `Q = bigQ M = x^2 - yz + q_M`; the paper's `Clf(Q_{𝔽_p})` is
`CliffordAlgebra (Qp M p)` with `Qp M p = -Q_{𝔽_p}`; `Spin_Q(𝔽_p)` is `glgSpin (Qp M p)`
(`defn:spin`). As in `McInroyDegenerate`, `d_1⋯d_{n-1}` is read as `det(M + Mᵀ)`.

## Results

General (any commutative ring `R`, any form, `r` in the radical of the polar form with
`Q r = 0`, any `w`), with `g_w = gElt Q r w = 1 + ι r ι w`:
* `gElt_mem_glgSpin`: `g_w ∈ glgSpin` (`defn:spin`); `gElt_mul`: `g_w g_{w'} = g_{w+w'}`;
* `gElt_conj`: `g_w ι(v) g_w^* = ι(v + B(w,v) r)`, a transvection fixing the radical;
* `gElt_mul_ι_of_radical`: if `w` is also radical, `g_w` commutes with every vector;
* `gElt_mem_spinGroup`: if `Q w` is a unit, `g_w ∈` Mathlib's `spinGroup`
  (`g_w = ι(c⁻¹ w) ι(w - c r)`, `c = Q w`).
* Over a field with `2` invertible, `gElt_ne_one_and_ne_neg_one`: `g_w ∉ {1, -1}` when some
  functional kills `r` but not `w` (proved by contracting twice, `contractLeft`).

For `Q_{𝔽_p}`, `p` odd, `p ∣ det(M + Mᵀ)`:
* `mcinroy_spin_unipotent` (task part (1), and part (3) answered negatively): an element
  `g ∈ Spin_Q(𝔽_p)`, `g ≠ ±1`, `(g - 1)^2 = 0`, acting on `V` by a nontrivial transvection,
  and lying in Mathlib's `spinGroup` as well.
* `mcinroy_spin_kernel` (task part (2), under an extra hypothesis): if `M + Mᵀ` has two
  independent null vectors mod `p`, there is `g ∈ Spin_Q(𝔽_p)` with `g ≠ ±1` and
  `g ι(v) = ι(v) g` for all `v`: the kernel of `Spin_Q(𝔽_p) → O(Q_{𝔽_p})` is larger than
  `{±1}`, unlike the spin group of a non-degenerate space (kernel `μ₂`).

## Divergences

* Part (2) as requested ("for every odd `p ∣ det(M+Mᵀ)` the kernel is larger than `{±1}`") is
  FALSE when the radical of `Q_{𝔽_p}` is a line `⟨r⟩` (corank 1, the generic case). Writing
  `V = U ⊥ ⟨r⟩` with `U` non-degenerate, `Clf(V) = Clf(U) ⊗̂ Λ⟨r⟩`, an even `g = a + ι(r) b`
  commuting with all vectors has `a` central and even in `Clf(U)` (a scalar) and `b` odd and
  graded-central in `Clf(U)` (so `b = 0`); hence the kernel is `{±1}`. This argument is NOT
  formalized. The kernel statement is therefore proved only under the corank `≥ 2` hypothesis.
  In the corank 1 case the distinguishing feature is instead the unipotent subgroup
  `{g_w}` (`gElt_mul`: a homomorphism from `(V, +)`); its normality in `Spin_Q(𝔽_p)` (that is,
  that `Spin_Q` is not reductive) is NOT formalized.
* Part (3) ("`g ∉ spinGroup`") is false for the element of part (1): `gElt_mem_spinGroup`.
* `p = 2` is excluded: there `ι r` need not square to `0` (the `x`-direction is radical with
  `Q = 1`), and `2` is not invertible, so the contraction and `spinGroup` arguments do not apply.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 27) on 2026-11-13, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

namespace CliffAuto.Representability.McInroySpinDegenerate

section General

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V}

/-- A vector `r` in the radical of the polar form anticommutes with every vector. -/
theorem ι_radical_anticomm {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (m : V) :
    ι Q m * ι Q r = -(ι Q r * ι Q m) := by
  have := ι_mul_ι_add_swap (Q := Q) r m
  rw [hr m, map_zero] at this
  exact (neg_eq_of_add_eq_zero_right this).symm

theorem ι_radical_sq {r : V} (h0 : Q r = 0) : ι Q r * ι Q r = 0 := by
  rw [ι_sq_scalar, h0, map_zero]

theorem z_mul_z {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0) (w w' : V) :
    (ι Q r * ι Q w) * (ι Q r * ι Q w') = 0 := by
  rw [mul_assoc, ← mul_assoc (ι Q w), ι_radical_anticomm hr w, neg_mul, mul_neg, ← mul_assoc,
    ← mul_assoc, ι_radical_sq h0, zero_mul, zero_mul, neg_zero]

/-- The unipotent element `g_w = 1 + ι r ι w`. -/
noncomputable def gElt (Q : QuadraticForm R V) (r w : V) : CliffordAlgebra Q :=
  1 + ι Q r * ι Q w

theorem gElt_zero (r : V) : gElt Q r 0 = 1 := by simp [gElt]

theorem gElt_mul {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0) (w w' : V) :
    gElt Q r w * gElt Q r w' = gElt Q r (w + w') := by
  simp only [gElt, add_mul, mul_add, one_mul, mul_one, z_mul_z hr h0, add_zero, map_add]
  abel

theorem reverse_gElt {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (w : V) :
    reverse (gElt Q r w) = gElt Q r (-w) := by
  rw [gElt, gElt, map_add, reverse.map_one, reverse.map_mul, reverse_ι, reverse_ι,
    ι_radical_anticomm hr, map_neg, mul_neg]

theorem gElt_mul_reverse {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0)
    (w : V) : gElt Q r w * reverse (gElt Q r w) = 1 := by
  rw [reverse_gElt hr, gElt_mul hr h0, add_neg_cancel, gElt_zero]

theorem gElt_mem_evenOdd (r w : V) : gElt Q r w ∈ evenOdd Q 0 := by
  have h1 : (1 : CliffordAlgebra Q) ∈ evenOdd Q 0 :=
    SpinGroupBridge.mem_even_iff_mem_evenOdd.1 (one_mem _)
  exact add_mem h1 (ι_mul_ι_mem_evenOdd_zero Q r w)

/-- `g_w ι(m) = ι(m + B(w,m) r) g_w`. -/
theorem gElt_mul_ι {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0)
    (w m : V) :
    gElt Q r w * ι Q m = ι Q (m + QuadraticMap.polar Q w m • r) * gElt Q r w := by
  have hs : ι Q w * ι Q m = algebraMap R _ (QuadraticMap.polar Q w m) - ι Q m * ι Q w :=
    eq_sub_of_add_eq (ι_mul_ι_add_swap w m)
  have ha : ι Q r * ι Q m = -(ι Q m * ι Q r) := by
    rw [ι_radical_anticomm hr m, neg_neg]
  have h1 : ι Q r * ι Q w * ι Q m =
      QuadraticMap.polar Q w m • ι Q r + ι Q m * (ι Q r * ι Q w) := by
    rw [mul_assoc, hs, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, ← mul_assoc, ha,
      neg_mul, sub_neg_eq_add, mul_assoc]
  have h2 : (QuadraticMap.polar Q w m • ι Q r) * (ι Q r * ι Q w) = 0 := by
    rw [smul_mul_assoc, ← mul_assoc, ι_radical_sq h0, zero_mul, smul_zero]
  simp only [gElt, map_add, map_smul, add_mul, mul_add, one_mul, mul_one, h1, h2, add_zero]
  abel

/-- The vector action of `g_w` is the transvection `m ↦ m + B(w,m) r`. -/
theorem gElt_conj {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0)
    (w m : V) :
    gElt Q r w * ι Q m * reverse (gElt Q r w) = ι Q (m + QuadraticMap.polar Q w m • r) := by
  rw [gElt_mul_ι hr h0, mul_assoc, gElt_mul_reverse hr h0, mul_one]

/-- An even `a` with `a a^* = 1` and `a V a^* ⊆ V` lies in `glgSpin` (`defn:spin`). -/
theorem mem_glgSpin_of {a : CliffordAlgebra Q} (he : a ∈ evenOdd Q 0) (h1 : a * reverse a = 1)
    (hv : ∀ m, a * ι Q m * reverse a ∈ LinearMap.range (ι Q)) : a ∈ glgSpin Q := by
  refine ⟨he, ⟨?_, fun v hv' => ?_⟩, h1, ?_⟩
  · rw [glg_even_bar he, h1]
    exact Submodule.mem_one.2 ⟨1, (algebraMap _ (CliffordAlgebra _)).map_one⟩
  · induction hv' using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨m, rfl⟩
      · rw [mul_one, h1]; exact Submodule.subset_span (Set.mem_insert _ _)
      · obtain ⟨m', hm'⟩ := hv m
        rw [← hm']; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨m', rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | smul s x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ s hx
  · rintro _ ⟨m, rfl⟩; exact hv m

theorem gElt_mem_glgSpin {r : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0)
    (w : V) : gElt Q r w ∈ glgSpin Q :=
  mem_glgSpin_of (gElt_mem_evenOdd r w) (gElt_mul_reverse hr h0 w)
    (fun m => ⟨_, (gElt_conj hr h0 w m).symm⟩)

/-- If `w` is also radical, `g_w` commutes with every vector. -/
theorem gElt_mul_ι_of_radical {r w : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0)
    (h0 : Q r = 0) (hw : ∀ m, QuadraticMap.polar Q w m = 0) (m : V) :
    gElt Q r w * ι Q m = ι Q m * gElt Q r w := by
  rw [gElt_mul_ι hr h0, hw m, zero_smul, add_zero]

/-- `g_w ∈ spinGroup Q` (Mathlib) when `Q w` is invertible: `g_w = ι(c⁻¹ w) ι(w - c r)`. -/
theorem gElt_mem_spinGroup {r w : V} (hr : ∀ m, QuadraticMap.polar Q r m = 0) (h0 : Q r = 0)
    (hc : IsUnit (Q w)) : gElt Q r w ∈ spinGroup Q := by
  obtain ⟨c, hcw⟩ := hc
  set x := w - (c : R) • r with hx
  have hQx : Q x = c := by
    rw [hx, sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, QuadraticMap.map_smul,
      h0, QuadraticMap.polar_comm, QuadraticMap.polar_neg_left, QuadraticMap.polar_smul_left,
      hr, ← hcw]
    simp
  have hww : ι Q w * ι Q w = algebraMap R _ c := by rw [ι_sq_scalar, hcw]
  have hxx : ι Q x * ι Q x = algebraMap R _ c := by rw [ι_sq_scalar, hQx]
  let u₁ : (CliffordAlgebra Q)ˣ :=
    ⟨ι Q ((↑c⁻¹ : R) • w), ι Q w, by
      rw [map_smul, smul_mul_assoc, hww, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one],
      by rw [map_smul, mul_smul_comm, hww, Algebra.smul_def, ← map_mul, Units.inv_mul,
        map_one]⟩
  let u₂ : (CliffordAlgebra Q)ˣ :=
    ⟨ι Q x, ι Q ((↑c⁻¹ : R) • x), by
      rw [map_smul, mul_smul_comm, hxx, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one],
      by rw [map_smul, smul_mul_assoc, hxx, Algebra.smul_def, ← map_mul, Units.inv_mul,
        map_one]⟩
  have hprod : ((u₁ * u₂ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = gElt Q r w := by
    change ι Q ((↑c⁻¹ : R) • w) * ι Q x = _
    rw [hx, map_smul, map_sub, map_smul, smul_mul_assoc, mul_sub, mul_smul_comm, hww,
      ι_radical_anticomm hr, smul_neg, sub_neg_eq_add, smul_add, Algebra.smul_def,
      ← map_mul, Units.inv_mul, map_one, smul_smul, Units.inv_mul, one_smul, gElt]
  have hlip : u₁ * u₂ ∈ lipschitzGroup Q :=
    mul_mem (Subgroup.subset_closure ⟨_, rfl⟩) (Subgroup.subset_closure ⟨_, rfl⟩)
  have he := gElt_mem_evenOdd (Q := Q) r w
  have hstar : star (gElt Q r w) = reverse (gElt Q r w) :=
    SpinGroupBridge.star_eq_reverse_of_even he
  have h1 := gElt_mul_reverse hr h0 w
  have h1' : reverse (gElt Q r w) * gElt Q r w = 1 := by
    rw [reverse_gElt hr, gElt_mul hr h0, neg_add_cancel, gElt_zero]
  refine ⟨⟨⟨u₁ * u₂, hlip, hprod⟩, ?_⟩, SpinGroupBridge.mem_even_iff_mem_evenOdd.2 he⟩
  exact Unitary.mem_iff.2 ⟨by rw [hstar]; exact h1', by rw [hstar]; exact h1⟩

end General

section Field

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- `ι r ι w` is not a scalar when some functional kills `r` but not `w`, and another does not
kill `r`. Proved by contracting twice. -/
theorem ι_mul_ι_ne_algebraMap {r w : V} (d d' : Module.Dual K V) (hd : d r ≠ 0)
    (hd'r : d' r = 0) (hd'w : d' w ≠ 0) (c : K) :
    ι Q r * ι Q w ≠ algebraMap K _ c := by
  intro h
  have := congrArg (fun y => contractLeft d (contractLeft d' y)) h
  simp only [contractLeft_ι_mul, contractLeft_ι, contractLeft_algebraMap, hd'r,
    map_zero, Algebra.smul_def] at this
  rw [zero_mul, zero_sub, map_neg, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
    contractLeft_ι, Algebra.smul_def, ← map_mul, neg_eq_zero] at this
  exact mul_ne_zero hd'w hd (algebraMap_injective Q (this.trans (map_zero _).symm))

/-- Under the hypotheses of `ι_mul_ι_ne_algebraMap`, `g_w = 1 + ι r ι w ∉ {1, -1}`. -/
theorem gElt_ne_one_and_ne_neg_one {r w : V} (d d' : Module.Dual K V) (hd : d r ≠ 0)
    (hd'r : d' r = 0) (hd'w : d' w ≠ 0) : gElt Q r w ≠ 1 ∧ gElt Q r w ≠ -1 := by
  constructor
  · intro h
    apply ι_mul_ι_ne_algebraMap (Q := Q) d d' hd hd'r hd'w 0
    rw [map_zero]
    have := congrArg (· - 1) h
    simpa only [gElt, add_sub_cancel_left, sub_self] using this
  · intro h
    apply ι_mul_ι_ne_algebraMap (Q := Q) d d' hd hd'r hd'w (-2)
    have := congrArg (· - 1) h
    simp only [gElt, add_sub_cancel_left] at this
    rw [this, map_neg, map_ofNat]
    norm_num

end Field

section BigQ

open CliffAuto.Intro CliffAuto.Representability.McInroyDegenerate Matrix

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (p : ℕ) [Fact p.Prime]

/-- The space `W_Q = (𝔽_p^m × (𝔽_p × 𝔽_p)) × 𝔽_p` of `Q = x^2 - yz + q`. -/
abbrev Wp := ((Fin m → ZMod p) × (ZMod p × ZMod p)) × ZMod p

/-- The paper's `Clf(Q_{𝔽_p})` is `CliffordAlgebra (Qp M p)` with `Qp M p = -Q_{𝔽_p}`. -/
noncomputable abbrev Qp : QuadraticForm (ZMod p) (Wp (m := m) p) := -bigQ M (ZMod p)

/-- The vector `((u, (0, 0)), 0)`. -/
def rVec (u : Fin m → ZMod p) : Wp (m := m) p := ((u, (0, 0)), 0)

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')

theorem polar_Qp (v w : Wp (m := m) p) :
    QuadraticMap.polar (Qp M p) v w = -QuadraticMap.polar (bigQ M (ZMod p)) v w := by
  simp only [QuadraticMap.polar, Qp, _root_.neg_apply]; ring

theorem rVec_radical {u : Fin m → ZMod p}
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0) (v : Wp (m := m) p) :
    QuadraticMap.polar (Qp M p) (rVec p u) v = 0 := by
  rw [polar_Qp, polar_bigQ, polar_qR]
  simp only [rVec]
  rw [hu]
  simp

theorem Qp_rVec {u : Fin m → ZMod p} (hp2 : p ≠ 2)
    (hu : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0) : Qp M p (rVec p u) = 0 := by
  have h := QuadraticMap.polar_self (Q := Qp M p) (rVec p u)
  rw [rVec_radical M p hu, two_nsmul, ← two_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (two_ne_zero_zmod p hp2)

/-- The `y`-coordinate functional. -/
def dY : Module.Dual (ZMod p) (Wp (m := m) p) :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _))

/-- The `i`-th coordinate of the `𝔽_p^m` part, composed with a functional `φ`. -/
def dU (φ : Module.Dual (ZMod p) (Fin m → ZMod p)) : Module.Dual (ZMod p) (Wp (m := m) p) :=
  φ.comp ((LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _))

/-- The vector `w = ((0, (1, 0)), 1)`, with `Q(w) = 1`. -/
def wVec : Wp (m := m) p := ((0, (1, 0)), 1)

theorem exists_radical (hdvd : (p : ℤ) ∣ (M + Mᵀ).det) :
    ∃ u : Fin m → ZMod p, u ≠ 0 ∧ (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u = 0 := by
  have hA : ((M + Mᵀ).map (Int.castRingHom (ZMod p))).det = 0 := by
    have := (Int.castRingHom (ZMod p)).map_det (M + Mᵀ)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
  exact Matrix.exists_mulVec_eq_zero_iff.2 hA

/-- **`thm:mcinroy-correction`, proxy for the Conrad clause, part (1)**: a nontrivial unipotent
element of `Spin_Q(𝔽_p)` built from the radical. See the module docstring. -/
theorem mcinroy_spin_unipotent (hp2 : p ≠ 2) (hdvd : (p : ℤ) ∣ (M + Mᵀ).det) :
    ∃ r w : Wp (m := m) p, r ≠ 0 ∧ (∀ v, QuadraticMap.polar (Qp M p) r v = 0) ∧
      Qp M p r = 0 ∧
      gElt (Qp M p) r w ∈ glgSpin (Qp M p) ∧
      gElt (Qp M p) r w ≠ 1 ∧ gElt (Qp M p) r w ≠ -1 ∧
      (gElt (Qp M p) r w - 1) * (gElt (Qp M p) r w - 1) = 0 ∧
      (∀ v, gElt (Qp M p) r w * ι (Qp M p) v * reverse (gElt (Qp M p) r w) =
        ι (Qp M p) (v + QuadraticMap.polar (Qp M p) w v • r)) ∧
      (∃ v, v + QuadraticMap.polar (Qp M p) w v • r ≠ v) ∧
      gElt (Qp M p) r w ∈ spinGroup (Qp M p) := by
  have : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod p hp2)
  obtain ⟨u, hu0, hu⟩ := exists_radical M p hdvd
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (funext h)
  have hr := rVec_radical M p hu
  have h0 := Qp_rVec M p hp2 hu
  have hne := gElt_ne_one_and_ne_neg_one (Q := Qp M p) (r := rVec p u) (w := wVec p)
    (dU p (LinearMap.proj i)) (dY p) (by simpa [dU, rVec] using hi) (by simp [dY, rVec])
    (by simp [dY, wVec])
  have hQw : Qp M p (wVec p) = -1 := by
    simp [Qp, wVec]
  have hpol : QuadraticMap.polar (Qp M p) (wVec p) ((0, (0, 1)), 0) = 1 := by
    rw [polar_Qp, polar_bigQ, polar_qR]; simp [wVec]
  refine ⟨rVec p u, wVec p, ?_, hr, h0, gElt_mem_glgSpin hr h0 _, hne.1, hne.2, ?_,
    gElt_conj hr h0 _, ⟨((0, (0, 1)), 0), ?_⟩, gElt_mem_spinGroup hr h0 ?_⟩
  · intro h; exact hu0 (congrArg (fun v => v.1.1) h)
  · simp only [gElt, add_sub_cancel_left]; exact z_mul_z hr h0 _ _
  · rw [hpol, one_smul]; intro h
    exact hu0 (congrArg (fun v => v.1.1) (add_eq_left.1 h))
  · rw [hQw]; exact isUnit_one.neg

/-- **`thm:mcinroy-correction`, proxy for the Conrad clause, part (2)**: if the radical of
`Q_{𝔽_p}` contains two independent vectors `((u₁,0,0),0)`, `((u₂,0,0),0)` (i.e. `M + Mᵀ` has
corank `≥ 2` mod `p`), then `Spin_Q(𝔽_p)` contains an element `g ∉ {1, -1}` that commutes with
every vector, so the vector representation has kernel strictly larger than `{±1}`. -/
theorem mcinroy_spin_kernel (hp2 : p ≠ 2) {u₁ u₂ : Fin m → ZMod p}
    (hu₁ : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u₁ = 0)
    (hu₂ : (M + Mᵀ).map (Int.castRingHom (ZMod p)) *ᵥ u₂ = 0)
    (h1 : u₁ ≠ 0) (h2 : u₂ ∉ Submodule.span (ZMod p) {u₁}) :
    ∃ g ∈ glgSpin (Qp M p), g ≠ 1 ∧ g ≠ -1 ∧ ∀ v, g * ι (Qp M p) v = ι (Qp M p) v * g := by
  have : Invertible (2 : ZMod p) := invertibleOfNonzero (two_ne_zero_zmod p hp2)
  have hr := rVec_radical M p hu₁
  have h0 := Qp_rVec M p hp2 hu₁
  obtain ⟨f, hf2, hf1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h2 inferInstance
  have hf1' : f u₁ = 0 := by
    have : f u₁ ∈ (Submodule.span (ZMod p) {u₁}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self u₁)
    rwa [hf1, Submodule.mem_bot] at this
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod p) (Fin m → ZMod p), φ u₁ ≠ 0 := by
    by_contra h; push Not at h
    exact h1 ((Module.forall_dual_apply_eq_zero_iff (ZMod p) u₁).1 h)
  have hne := gElt_ne_one_and_ne_neg_one (Q := Qp M p) (r := rVec p u₁) (w := rVec p u₂)
    (dU p φ) (dU p f) hφ hf1' hf2
  exact ⟨_, gElt_mem_glgSpin hr h0 _, hne.1, hne.2,
    gElt_mul_ι_of_radical hr h0 (rVec_radical M p hu₂)⟩

end BigQ

end CliffAuto.Representability.McInroySpinDegenerate
