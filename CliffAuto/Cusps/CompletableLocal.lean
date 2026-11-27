import CliffAuto.Cusps.CuspClasses
import CliffAuto.Orders.Basic

/-!
# `lem:completable-local`: completability is a finite local check

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`lem:completable-local` (L4940-4951, proof L4952-4971), with `def:completable-cusp`
(L4855-4858) and `lem:completable` (L4861-4869, `CliffAuto.Cusps.Completable`).
Main theorem: `lem_completable_local`.

## Proof

Item (1) follows the printed proof elementwise: the integers `n` with `n x ∈ x Λ x + O`
(`Λ = {t ∈ Vec(O) : t x ∈ O}`) form an ideal of `ℤ` that contains an integer prime to each
`p` (`completable_of_local`). For item (2): `Vec(O)` is finitely generated, the pairing
`⟨u, v⟩ = u v̄ + v ū` is nondegenerate (strong anisotropy) and integral on `Vec(O)` (integrality
of elements of an order), so `Vec(O)^#` is finitely generated and `Vec(O)^#/Vec(O)` has finite
exponent (`exponent_ne_zero`); `p^{e_p}` kills `ℤ_(p)Vec(O)^#` modulo `Vec(O_(p))`
(`pow_ep_mem_of_local`). The reduction `x ↦ -(x + w)⁻¹ = S τ_w x` and the translation into
`p^{-e_p}Vec(O)` are as printed (`completableAt_of_reduced`, `reduced_completable`), using the
invariance of completability under `SL_2(O_(p))` (`lem:completable` (4) for the ring `O_(p)`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

set_option linter.unusedSectionVars false

namespace CliffAuto.Cusps.Local

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps CliffAuto.Domains CliffAuto.Orders

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W)

/-! ### `ℤ_(p)` inside `ℚ` -/

/-- `c ∈ ℤ_(p)`: `ord_p c ≥ 0` (with `ord_p 0 = 0`). -/
def Zp (p : ℕ) (c : ℚ) : Prop := 0 ≤ padicValRat p c

section Zp

variable {p : ℕ} [hp : Fact p.Prime]

theorem zp_zero : Zp p 0 := by simp [Zp]

theorem zp_add {a b : ℚ} (ha : Zp p a) (hb : Zp p b) : Zp p (a + b) := by
  by_cases h : a + b = 0
  · rw [h]; exact zp_zero
  · exact le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add h)

theorem zp_neg {a : ℚ} (ha : Zp p a) : Zp p (-a) := by
  unfold Zp; rwa [padicValRat.neg]

theorem zp_sub {a b : ℚ} (ha : Zp p a) (hb : Zp p b) : Zp p (a - b) := by
  rw [sub_eq_add_neg]; exact zp_add ha (zp_neg hb)

theorem zp_mul {a b : ℚ} (ha : Zp p a) (hb : Zp p b) : Zp p (a * b) := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact zp_zero
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact zp_zero
  unfold Zp at *
  rw [padicValRat.mul h0 h1]; omega

theorem zp_int (n : ℤ) : Zp p n := by
  unfold Zp; rw [padicValRat.of_int]; exact Int.natCast_nonneg _

theorem zp_nat (n : ℕ) : Zp p n := by exact_mod_cast zp_int (p := p) (n : ℤ)

theorem zp_pow {a : ℚ} (ha : Zp p a) (k : ℕ) : Zp p (a ^ k) := by
  unfold Zp at *; rw [padicValRat.pow]; positivity

/-- `n / s ∈ ℤ_(p)` for `p ∤ s`. -/
theorem zp_div {n : ℤ} {s : ℕ} (hs : ¬ p ∣ s) : Zp p (n / s) := by
  by_cases hn : n = 0
  · rw [hn, Int.cast_zero, zero_div]; exact zp_zero
  have hs0 : (s : ℚ) ≠ 0 := by
    rintro h; exact hs (by rw [Nat.cast_eq_zero.1 h]; exact dvd_zero p)
  unfold Zp
  rw [padicValRat.div (Int.cast_ne_zero.2 hn) hs0, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hs, padicValRat.of_int]
  simp

/-- `c ∈ ℤ_(p)` iff `s c ∈ ℤ` for some `s` prime to `p`. -/
theorem zp_iff (c : ℚ) : Zp p c ↔ ∃ s : ℕ, ¬ p ∣ s ∧ ∃ n : ℤ, (s : ℚ) * c = n := by
  constructor
  · intro h
    refine ⟨c.den, ?_, c.num, by rw [mul_comm]; exact Rat.mul_den_eq_num c⟩
    intro hd
    have hnum : ¬ (p : ℤ) ∣ c.num := by
      intro hn
      have h1 : p ∣ c.num.natAbs := Int.natCast_dvd.1 hn
      have h3 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 c.reduced) hd
      exact hp.out.one_lt.ne' h3
    have h2 : 1 ≤ padicValNat p c.den := one_le_padicValNat_of_dvd c.den_ne_zero hd
    unfold Zp at h
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum] at h
    omega
  · rintro ⟨s, hs, n, hn⟩
    have hs0 : (s : ℚ) ≠ 0 := by
      rintro h; exact hs (by rw [Nat.cast_eq_zero.1 h]; exact dvd_zero p)
    have : c = n / s := by rw [← hn]; field_simp
    rw [this]; exact zp_div hs

/-- If `r ∈ ℤ_(p)` and `ord_p r ≤ m` (i.e. `r / p^{m+1} ∉ ℤ_(p)`), then `p^m / r ∈ ℤ_(p)`. -/
theorem zp_pow_div {r : ℚ} (m : ℕ) (hr : Zp p r) (h : ¬ Zp p (r / (p : ℚ) ^ (m + 1))) :
    Zp p ((p : ℚ) ^ m / r) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl; exact h (by rw [zero_div]; exact zp_zero)
  have hv : padicValRat p (p : ℚ) = 1 := padicValRat.self hp.out.one_lt
  unfold Zp at *
  rw [padicValRat.div hr0 (pow_ne_zero _ hp0), padicValRat.pow, hv] at h
  rw [padicValRat.div (pow_ne_zero _ hp0) hr0, padicValRat.pow, hv]
  push_cast at h ⊢
  omega

end Zp

/-! ### The localization `O_(p) = ℤ_(p) O` -/

section Loc

variable (p : ℕ) [hp : Fact p.Prime] (O : Subring (Clf q))

theorem not_dvd_mul {s t : ℕ} (hs : ¬ p ∣ s) (ht : ¬ p ∣ t) : ¬ p ∣ s * t := fun h =>
  ((Nat.Prime.dvd_mul hp.out).1 h).elim hs ht

/-- `O_(p) = ℤ_(p) O = {o / s : o ∈ O, s ∈ ℕ, p ∤ s}`. -/
def Oloc : Subring (Clf q) where
  carrier := {z | ∃ s : ℕ, ¬ p ∣ s ∧ s • z ∈ O}
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, not_dvd_mul p hs ht, ?_⟩
    rw [← smul_mul_smul_comm]
    exact mul_mem ha hb
  one_mem' := ⟨1, hp.out.not_dvd_one, by rw [one_smul]; exact one_mem _⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, not_dvd_mul p hs ht, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem ha t
    · rw [mul_smul]; exact nsmul_mem hb s
  zero_mem' := ⟨1, hp.out.not_dvd_one, by rw [smul_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [smul_neg]; exact neg_mem ha⟩

theorem mem_Oloc {z : Clf q} : z ∈ Oloc q p O ↔ ∃ s : ℕ, ¬ p ∣ s ∧ s • z ∈ O := Iff.rfl

theorem le_Oloc : O ≤ Oloc q p O := fun z hz =>
  ⟨1, hp.out.not_dvd_one, by rwa [one_smul]⟩

theorem mem_Oloc_of_nsmul {z : Clf q} {s : ℕ} (hs : ¬ p ∣ s) (h : s • z ∈ Oloc q p O) :
    z ∈ Oloc q p O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t * s, not_dvd_mul p ht hs, by rw [mul_smul]; exact h⟩

theorem Oloc_map {f : Clf q →ₗ[ℚ] Clf q} (hf : ∀ z ∈ O, f z ∈ O) {z : Clf q}
    (hz : z ∈ Oloc q p O) : f z ∈ Oloc q p O := by
  obtain ⟨s, hs, h⟩ := hz
  exact ⟨s, hs, by rw [← map_nsmul]; exact hf _ h⟩

theorem qsmul_mem_Oloc {c : ℚ} (hc : Zp p c) {z : Clf q} (hz : z ∈ Oloc q p O) :
    c • z ∈ Oloc q p O := by
  obtain ⟨s, hs, n, hn⟩ := (zp_iff c).1 hc
  obtain ⟨t, ht, h⟩ := hz
  refine ⟨s * t, not_dvd_mul p hs ht, ?_⟩
  have e : ((s * t : ℕ) : ℚ) • (c • z) = (n : ℚ) • ((t : ℚ) • z) := by
    rw [smul_smul, smul_smul, ← hn]; push_cast; ring_nf
  rw [Nat.cast_smul_eq_nsmul] at e
  rw [e, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
  exact zsmul_mem h n

end Loc

/-! ### Norms and the pairing `⟨u, v⟩ = u v̄ + v ū` -/

section Scalars

variable (ρ : Clf q →ₗ[ℚ] ℚ)

/-- `⟨u, v⟩ = u v̄ + v ū`. -/
def pair (u v : Clf q) : Clf q := u * bar q v + v * bar q u

/-- `nrd(u) = u ū`, read off as a rational number through `ρ`. -/
noncomputable def Nq (u : Clf q) : ℚ := ρ (u * bar q u)

/-- `⟨u, v⟩`, read off as a rational number through `ρ`. -/
noncomputable def Pq (u v : Clf q) : ℚ := ρ (pair q u v)

theorem rho_algebraMap (hρ : ρ 1 = 1) (c : ℚ) : ρ (algebraMap ℚ (Clf q) c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul, mul_one]

theorem nrd_vec_scalar {u : Clf q} (hu : u ∈ Vec q) : ∃ c : ℚ, u * bar q u = algebraMap ℚ _ c := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q u).1 hu
  refine ⟨r * r + q w, ?_⟩
  rw [map_add, bar_algebraMap, bar_ι, map_add, map_mul]
  have h := clfι_sq q w
  have hc := Algebra.commutes r (clfι q w)
  rw [add_mul, mul_add, mul_add, mul_neg, mul_neg, h, hc]
  abel

theorem pair_eq (u v : Clf q) :
    pair q u v = (u + v) * bar q (u + v) - u * bar q u - v * bar q v := by
  rw [pair, map_add]; noncomm_ring

theorem pair_vec_scalar {u v : Clf q} (hu : u ∈ Vec q) (hv : v ∈ Vec q) :
    ∃ c : ℚ, pair q u v = algebraMap ℚ _ c := by
  obtain ⟨a, ha⟩ := nrd_vec_scalar q (add_mem hu hv)
  obtain ⟨b, hb⟩ := nrd_vec_scalar q hu
  obtain ⟨c, hc⟩ := nrd_vec_scalar q hv
  exact ⟨a - b - c, by rw [pair_eq, ha, hb, hc, map_sub, map_sub]⟩

variable {ρ} (hρ : ρ 1 = 1)
include hρ

theorem algebraMap_injective_aux : Function.Injective (algebraMap ℚ (Clf q)) := fun a b h => by
  have := congrArg ρ h
  rwa [rho_algebraMap q ρ hρ, rho_algebraMap q ρ hρ] at this

theorem eq_algebraMap_rho {X : Clf q} (h : ∃ c : ℚ, X = algebraMap ℚ _ c) :
    X = algebraMap ℚ _ (ρ X) := by
  obtain ⟨c, rfl⟩ := h
  rw [rho_algebraMap q ρ hρ]

theorem nrd_eq {u : Clf q} (hu : u ∈ Vec q) : u * bar q u = algebraMap ℚ _ (Nq q ρ u) :=
  eq_algebraMap_rho q hρ (nrd_vec_scalar q hu)

theorem pair_eq_alg {u v : Clf q} (hu : u ∈ Vec q) (hv : v ∈ Vec q) :
    pair q u v = algebraMap ℚ _ (Pq q ρ u v) :=
  eq_algebraMap_rho q hρ (pair_vec_scalar q hu hv)

omit hρ

theorem Nq_add (a b : Clf q) : Nq q ρ (a + b) = Nq q ρ a + Pq q ρ a b + Nq q ρ b := by
  have : (a + b) * bar q (a + b) = a * bar q a + pair q a b + b * bar q b := by
    rw [pair, map_add]; noncomm_ring
  rw [Nq, this, map_add, map_add]; rfl

theorem Nq_smul (c : ℚ) (a : Clf q) : Nq q ρ (c • a) = c ^ 2 * Nq q ρ a := by
  rw [Nq, Nq, map_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, sq]

theorem Pq_smul_left (c : ℚ) (a b : Clf q) : Pq q ρ (c • a) b = c * Pq q ρ a b := by
  rw [Pq, Pq, pair, pair, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, map_smul,
    smul_eq_mul]

theorem Pq_smul_right (c : ℚ) (a b : Clf q) : Pq q ρ a (c • b) = c * Pq q ρ a b := by
  rw [Pq, Pq, pair, pair, map_smul, smul_mul_assoc, mul_smul_comm, add_comm, ← smul_add,
    map_smul, smul_eq_mul, add_comm]

theorem Pq_add_right (a b b' : Clf q) : Pq q ρ a (b + b') = Pq q ρ a b + Pq q ρ a b' := by
  rw [Pq, Pq, Pq, ← map_add]; congr 1; rw [pair, pair, pair, map_add]; noncomm_ring

theorem Pq_neg_right (a b : Clf q) : Pq q ρ a (-b) = -Pq q ρ a b := by
  rw [Pq, Pq, ← map_neg]; congr 1; rw [pair, pair, map_neg]; noncomm_ring

theorem Pq_zero_right (a : Clf q) : Pq q ρ a 0 = 0 := by
  rw [Pq, pair]; simp

end Scalars

/-! ### Integrality of norms on an order -/

section Integral

variable {q} {ρ : Clf q →ₗ[ℚ] ℚ} (hρ : ρ 1 = 1) {O : Subring (Clf q)} (hOrd : IsOrder O)
  (hbar : ∀ z ∈ O, bar q z ∈ O)
include hρ hOrd

theorem algebraMap_injective : Function.Injective (algebraMap ℚ (Clf q)) := fun a b h => by
  have := congrArg ρ h
  rwa [rho_algebraMap q ρ hρ, rho_algebraMap q ρ hρ] at this

omit hρ in
theorem isIntegral_of_mem {x : Clf q} (hx : x ∈ O) : IsIntegral ℤ x := by
  have hfg : (Subalgebra.toSubmodule (subalgebraOfSubring O)).FG :=
    (Submodule.fg_iff_addSubgroup_fg _).2 hOrd.1
  exact IsIntegral.of_mem_of_fg _ hfg x hx

/-- A rational number lying in an order is an integer. -/
theorem int_of_mem {c : ℚ} (h : algebraMap ℚ (Clf q) c ∈ O) : ∃ n : ℤ, c = n := by
  have hinj := algebraMap_injective hρ hOrd
  have j := isIntegral_of_mem hOrd h
  have hf : Function.Injective ((Algebra.ofId ℚ (Clf q)).restrictScalars ℤ) := hinj
  have j4 : IsIntegral ℤ c := (isIntegral_algHom_iff _ hf).1 j
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 j4
  exact ⟨z, by rw [← hz, eq_intCast]⟩

include hbar

theorem Pq_int {u v : Clf q} (hu : u ∈ Vec q) (huO : u ∈ O) (hv : v ∈ Vec q) (hvO : v ∈ O) :
    ∃ n : ℤ, Pq q ρ u v = n := by
  apply int_of_mem hρ hOrd
  rw [← pair_eq_alg q hρ hu hv, pair]
  exact add_mem (mul_mem huO (hbar _ hvO)) (mul_mem hvO (hbar _ huO))

theorem Nq_int {u : Clf q} (hu : u ∈ Vec q) (huO : u ∈ O) : ∃ n : ℤ, Nq q ρ u = n := by
  apply int_of_mem hρ hOrd
  rw [← nrd_eq q hρ hu]
  exact mul_mem huO (hbar _ huO)

variable (p : ℕ) [hp : Fact p.Prime]

theorem Pq_zp {u v : Clf q} (hu : u ∈ Vec q) (huO : u ∈ Oloc q p O) (hv : v ∈ Vec q)
    (hvO : v ∈ Oloc q p O) : Zp p (Pq q ρ u v) := by
  obtain ⟨s, hs, hsu⟩ := huO
  obtain ⟨t, ht, htv⟩ := hvO
  obtain ⟨n, hn⟩ := Pq_int hρ hOrd hbar (Submodule.smul_of_tower_mem _ s hu) hsu
    (Submodule.smul_of_tower_mem _ t hv) htv
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, Pq_smul_left, Pq_smul_right]
    at hn
  refine (zp_iff _).2 ⟨s * t, not_dvd_mul p hs ht, n, ?_⟩
  rw [← hn]; push_cast; ring

theorem Nq_zp {u : Clf q} (hu : u ∈ Vec q) (huO : u ∈ Oloc q p O) : Zp p (Nq q ρ u) := by
  obtain ⟨s, hs, hsu⟩ := huO
  obtain ⟨n, hn⟩ := Nq_int hρ hOrd hbar (Submodule.smul_of_tower_mem _ s hu) hsu
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nq_smul] at hn
  refine (zp_iff _).2 ⟨s * s, not_dvd_mul p hs hs, n, ?_⟩
  rw [← hn]; push_cast; ring

end Integral

/-! ### The dual lattice `Vec(O)^#` and the exponents `e_p` -/

section Dual

variable (O : Subring (Clf q))

/-- `Vec(O)^# = {u ∈ Vec(K) : u v̄ + v ū ∈ ℤ for all v ∈ Vec(O)}`. -/
def VecDual : AddSubgroup (Clf q) where
  carrier := {u | u ∈ Vec q ∧ ∀ v ∈ Vec q, v ∈ O → ∃ n : ℤ, pair q u v = (n : Clf q)}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, fun v hv hvO => ?_⟩
    obtain ⟨n, hn⟩ := ha' v hv hvO
    obtain ⟨m, hm⟩ := hb' v hv hvO
    refine ⟨n + m, ?_⟩
    have : pair q (a + b) v = pair q a v + pair q b v := by
      rw [pair, pair, pair, map_add]; noncomm_ring
    rw [this, hn, hm, Int.cast_add]
  zero_mem' := ⟨zero_mem _, fun v _ _ => ⟨0, by simp [pair]⟩⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨neg_mem ha, fun v hv hvO => ?_⟩
    obtain ⟨n, hn⟩ := ha' v hv hvO
    refine ⟨-n, ?_⟩
    have : pair q (-a) v = -pair q a v := by
      rw [pair, pair, map_neg]; noncomm_ring
    rw [this, hn, Int.cast_neg]

/-- The group `Vec(O)^# / Vec(O)` (formally `Vec(O)^# / (Vec(O) ∩ Vec(O)^#)`; `Vec(O) ⊆
Vec(O)^#` for an order closed under `‾`, `dualQuot_eq`). -/
abbrev DualQuot : Type _ := VecDual q O ⧸ (vecO q O).addSubgroupOf (VecDual q O)

/-- `e_p`: `p^{e_p}` is the exponent of the `p`-primary part of `Vec(O)^# / Vec(O)`, i.e.
`e_p = ord_p` of the exponent of this finite group. -/
noncomputable def ep (p : ℕ) : ℕ := (AddMonoid.exponent (DualQuot q O)).factorization p

variable {q O}

theorem exists_nsmul_mem (hOrd : IsOrder O) (z : Clf q) : ∃ m : ℕ, m ≠ 0 ∧ m • z ∈ O := by
  have hz : z ∈ Algebra.adjoin ℚ (O : Set (Clf q)) := by rw [hOrd.2]; trivial
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hz
  have hcl : Submonoid.closure (O : Set (Clf q)) ≤ O.toSubmonoid :=
    Submonoid.closure_le.2 subset_rfl
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [one_smul]; exact hcl hx⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem hxa b
    · rw [mul_smul]; exact nsmul_mem hyb a
  | smul c x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨c.den * a, mul_ne_zero c.den_ne_zero ha, ?_⟩
    have e : ((c.den * a : ℕ) : ℚ) • (c • x) = (c.num : ℚ) • ((a : ℚ) • x) := by
      rw [smul_smul, smul_smul]
      congr 1
      rw [← Rat.mul_den_eq_num]; push_cast; ring
    rw [Nat.cast_smul_eq_nsmul] at e
    rw [e, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hxa _

theorem vecO_fg (hOrd : IsOrder O) : (vecO q O).toIntSubmodule.FG := by
  have hfg : O.toAddSubgroup.toIntSubmodule.FG := (Submodule.fg_iff_addSubgroup_fg _).2 hOrd.1
  exact hfg.of_le (fun x hx => hx.2)

/-- A property of `w ∈ Vec(O)` that holds on generators and is closed under `ℤ`-linear
combinations holds on `Vec(O)`. -/
theorem vecO_induction {S : Finset (Clf q)} (hS : Submodule.span ℤ (S : Set (Clf q)) =
    (vecO q O).toIntSubmodule) (P : Clf q → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (n : ℤ) a, P a → P (n • a)) (hgen : ∀ v ∈ S, P v) {w : Clf q}
    (hw : w ∈ vecO q O) : P w := by
  have hw' : w ∈ Submodule.span ℤ (S : Set (Clf q)) := by rw [hS]; exact hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul n x _ hx => exact hsmul n x hx

variable {ρ : Clf q →ₗ[ℚ] ℚ} (hρ : ρ 1 = 1)
include hρ

theorem pair_int_iff {u v : Clf q} (hu : u ∈ Vec q) (hv : v ∈ Vec q) (n : ℤ) :
    pair q u v = (n : Clf q) ↔ Pq q ρ u v = n := by
  rw [pair_eq_alg q hρ hu hv, ← map_intCast (algebraMap ℚ (Clf q)) n]
  exact (algebraMap_injective_aux q hρ).eq_iff

end Dual

section DualFacts

variable {q} {O : Subring (Clf q)} {ρ : Clf q →ₗ[ℚ] ℚ} (hρ : ρ 1 = 1) (hOrd : IsOrder O)
include hρ hOrd

omit hρ hOrd in
theorem mem_of_mem_span {S : Finset (Clf q)} (hS : Submodule.span ℤ (S : Set (Clf q)) =
    (vecO q O).toIntSubmodule) {v : Clf q} (hv : v ∈ S) : v ∈ vecO q O := by
  have : v ∈ Submodule.span ℤ (S : Set (Clf q)) := Submodule.subset_span hv
  rw [hS] at this; exact this

/-- If `⟨u, w⟩ ∈ ℤ_(p)` for all `w ∈ Vec(O)`, then `u ∈ ℤ_(p) Vec(O)^#` (uses that `Vec(O)`
is finitely generated). -/
theorem smul_mem_dual_of_local (p : ℕ) [hp : Fact p.Prime] {u : Clf q} (hu : u ∈ Vec q)
    (h : ∀ w ∈ Vec q, w ∈ O → Zp p (Pq q ρ u w)) : ∃ s : ℕ, ¬ p ∣ s ∧ s • u ∈ VecDual q O := by
  classical
  obtain ⟨S, hS⟩ := vecO_fg hOrd
  have hSv : ∀ v ∈ S, v ∈ vecO q O := fun v hv => mem_of_mem_span hS hv
  have hloc : ∀ v ∈ S, ∃ s : ℕ, ¬ p ∣ s ∧ ∃ n : ℤ, (s : ℚ) * Pq q ρ u v = n := fun v hv =>
    (zp_iff _).1 (h v (hSv v hv).1 (hSv v hv).2)
  choose! sv hsv nv hnv using hloc
  set s := ∏ v ∈ S, sv v
  have hs : ¬ p ∣ s := by
    rw [Prime.dvd_finsetProd_iff hp.out.prime]
    push Not; exact fun v hv => hsv v hv
  have hgen : ∀ v ∈ S, ∃ n : ℤ, (s : ℚ) * Pq q ρ u v = n := by
    intro v hv
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem sv hv
    have hr' : s = sv v * r := hr
    refine ⟨r * nv v, ?_⟩
    rw [hr', Nat.cast_mul, mul_comm (sv v : ℚ), mul_assoc, hnv v hv]; push_cast; ring
  have hall : ∀ w ∈ vecO q O, ∃ n : ℤ, (s : ℚ) * Pq q ρ u w = n := by
    intro w hw
    refine vecO_induction hS (fun w => ∃ n : ℤ, (s : ℚ) * Pq q ρ u w = n)
      ⟨0, by rw [Pq_zero_right]; simp⟩ ?_ ?_ hgen hw
    · rintro a b ⟨n, hn⟩ ⟨m, hm⟩
      exact ⟨n + m, by rw [Pq_add_right, mul_add, hn, hm]; push_cast; ring⟩
    · rintro k a ⟨n, hn⟩
      refine ⟨k * n, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ, Pq_smul_right, mul_left_comm, hn]; push_cast; ring
  refine ⟨s, hs, Submodule.smul_of_tower_mem _ s hu, fun v hv hvO => ?_⟩
  obtain ⟨n, hn⟩ := hall v ⟨hv, hvO⟩
  refine ⟨n, (pair_int_iff hρ (Submodule.smul_of_tower_mem _ s hu) hv n).2 ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ, Pq_smul_left, hn]

variable (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
include hU

/-- `Vec(O)^# / Vec(O)` has finite exponent. -/
theorem exponent_ne_zero : AddMonoid.exponent (DualQuot q O) ≠ 0 := by
  classical
  obtain ⟨S, hS⟩ := vecO_fg hOrd
  have hSv : ∀ v ∈ S, v ∈ vecO q O := fun v hv => mem_of_mem_span hS hv
  let pairL : Clf q → Clf q →ₗ[ℚ] Clf q := fun v =>
    LinearMap.mulRight ℚ (bar q v) + (LinearMap.mulLeft ℚ v).comp (bar q)
  let φ : Clf q →ₗ[ℤ] (S → ℚ) :=
    (LinearMap.pi fun v : S => ρ.comp (pairL v)).restrictScalars ℤ
  have hφ : ∀ u (v : S), φ u v = Pq q ρ u v := fun u v => rfl
  let castL : (S → ℤ) →ₗ[ℤ] (S → ℚ) :=
    LinearMap.pi fun i => (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.proj i)
  let VD := (VecDual q O).toIntSubmodule
  have hZ : (LinearMap.range castL).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _
  have hle : VD.map φ ≤ LinearMap.range castL := by
    rintro _ ⟨u, hu, rfl⟩
    have : ∀ v : S, ∃ n : ℤ, Pq q ρ u v = n := fun v => by
      obtain ⟨n, hn⟩ := hu.2 v (hSv v v.2).1 (hSv v v.2).2
      exact ⟨n, (pair_int_iff hρ hu.1 (hSv v v.2).1 n).1 hn⟩
    choose f hf using this
    refine ⟨f, funext fun v => ?_⟩
    rw [hφ, hf v]; rfl
  have hker : VD ⊓ LinearMap.ker φ = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, hk⟩
    have hk' : ∀ v ∈ S, Pq q ρ u v = 0 := fun v hv => by
      rw [← hφ u ⟨v, hv⟩]; exact congrFun (LinearMap.mem_ker.1 hk) ⟨v, hv⟩
    have hall : ∀ w ∈ vecO q O, Pq q ρ u w = 0 := fun w hw =>
      vecO_induction hS (fun w => Pq q ρ u w = 0) (Pq_zero_right q u)
        (fun a b ha hb => by rw [Pq_add_right, ha, hb, add_zero])
        (fun n a ha => by rw [← Int.cast_smul_eq_zsmul ℚ, Pq_smul_right, ha, mul_zero]) hk' hw
    obtain ⟨m, hm, hmu⟩ := exists_nsmul_mem hOrd u
    have h1 := hall _ ⟨Submodule.smul_of_tower_mem _ m hu.1, hmu⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, Pq_smul_right] at h1
    have h2 : Pq q ρ u u = 0 := (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have h3 : u * bar q u = 0 := by
      have h5 : pair q u u = 0 := by rw [pair_eq_alg q hρ hu.1 hu.1, h2, map_zero]
      have h4 : pair q u u = (2 : ℚ) • (u * bar q u) := by rw [pair, two_smul]
      rw [h4] at h5; exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
    show u = 0
    by_contra hu0
    have hun := hU u (vec_mem_monoid q hu.1) hu0
    have hb : bar q u = 0 := hun.mul_left_cancel (h3.trans (mul_zero u).symm)
    exact hu0 (by rw [← bar_bar q u, hb, map_zero])
  have hVD : VD.FG := Submodule.fg_of_fg_map_of_fg_inf_ker φ (hZ.of_le hle)
    (by rw [hker]; exact Submodule.fg_bot)
  obtain ⟨T, hT⟩ := hVD
  have hTv : ∀ u ∈ T, u ∈ VecDual q O := fun u hu => by
    have : u ∈ Submodule.span ℤ (T : Set (Clf q)) := Submodule.subset_span hu
    rw [hT] at this; exact this
  have hm : ∀ u ∈ T, ∃ m : ℕ, m ≠ 0 ∧ m • u ∈ O := fun u _ => exists_nsmul_mem hOrd u
  choose! mu hmu0 hmu using hm
  set M := ∏ u ∈ T, mu u
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 hmu0
  have hkill : ∀ u ∈ VecDual q O, M • u ∈ vecO q O := by
    intro u hu
    have hu' : u ∈ Submodule.span ℤ (T : Set (Clf q)) := by rw [hT]; exact hu
    clear hu
    induction hu' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem mu hx
      have hr' : M = mu x * r := hr
      rw [hr', mul_comm, mul_smul]
      exact nsmul_mem (⟨Submodule.smul_of_tower_mem _ _ (hTv x hx).1, hmu x hx⟩ :
        mu x • x ∈ vecO q O) r
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul n x _ hx => rw [smul_comm]; exact zsmul_mem hx n
  have hdvd : AddMonoid.exponent (DualQuot q O) ∣ M := by
    rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro g
    induction g using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul]
      exact hkill x x.2
  exact fun h0 => hM0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))

/-- `p^{e_p}` kills `ℤ_(p) Vec(O)^# / Vec(O_(p))`. -/
theorem pow_ep_nsmul_mem (p : ℕ) [hp : Fact p.Prime] {u : Clf q} (hu : u ∈ VecDual q O) :
    p ^ ep q O p • u ∈ Oloc q p O := by
  have hE := exponent_ne_zero hρ hOrd hU
  have h := AddMonoid.exponent_nsmul_eq_zero (QuotientAddGroup.mk ⟨u, hu⟩ : DualQuot q O)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_nsmul] at h
  refine ⟨AddMonoid.exponent (DualQuot q O) / p ^ ep q O p,
    Nat.not_dvd_ordCompl hp.out hE, ?_⟩
  rw [← mul_smul, mul_comm, ep, Nat.ordProj_mul_ordCompl_eq_self]
  exact h.2

/-- If `⟨u, w⟩ ∈ ℤ_(p)` for all `w ∈ Vec(O)`, then `p^{e_p} u ∈ Vec(O_(p))`. -/
theorem pow_ep_mem_of_local (p : ℕ) [hp : Fact p.Prime] {u : Clf q} (hu : u ∈ Vec q)
    (h : ∀ w ∈ Vec q, w ∈ O → Zp p (Pq q ρ u w)) : p ^ ep q O p • u ∈ Oloc q p O := by
  obtain ⟨s, hs, hsu⟩ := smul_mem_dual_of_local hρ hOrd p hu h
  have := pow_ep_nsmul_mem hρ hOrd hU p hsu
  rw [smul_comm] at this
  exact mem_Oloc_of_nsmul q p O hs this

end DualFacts

/-! ### Item (1): completability is local -/

section Item1

variable {q}

theorem completable_mono {O O' : Subring (Clf q)} (h : O ≤ O') {x : Option (Clf q)}
    (hx : Completable q O x) : Completable q O' x := by
  cases x with
  | none => trivial
  | some x =>
    obtain ⟨t, ht, htO, htx, h1⟩ := hx
    exact ⟨t, ht, h htO, h htx, h h1⟩

theorem completable_of_mem {O : Subring (Clf q)} {x : Clf q} (hx : x ∈ O) :
    Completable q O (some x) :=
  ⟨0, zero_mem _, zero_mem _, by rw [zero_mul]; exact zero_mem _,
    by rw [mul_zero, zero_mul, sub_zero]; exact hx⟩

theorem nsmul_mem_of_dvd {O : Subring (Clf q)} {a b : ℕ} (hab : a ∣ b) {z : Clf q}
    (h : a • z ∈ O) : b • z ∈ O := by
  obtain ⟨c, rfl⟩ := hab
  rw [mul_comm, mul_smul]; exact nsmul_mem h c

variable {O : Subring (Clf q)}

/-- Completable at every prime implies completable. -/
theorem completable_of_local {x : Clf q}
    (h : ∀ (p : ℕ) [Fact p.Prime], Completable q (Oloc q p O) (some x)) :
    Completable q O (some x) := by
  let I : Ideal ℤ :=
    { carrier := {n | ∃ t ∈ Vec q, t ∈ O ∧ t * x ∈ O ∧ n • x - x * t * x ∈ O}
      add_mem' := by
        rintro a b ⟨t, ht, htO, htx, h1⟩ ⟨t', ht', htO', htx', h1'⟩
        refine ⟨t + t', add_mem ht ht', add_mem htO htO', by rw [add_mul]; exact add_mem htx htx',
          ?_⟩
        have e : (a + b) • x - x * (t + t') * x = (a • x - x * t * x) + (b • x - x * t' * x) := by
          rw [add_smul, mul_add, add_mul]; abel
        rw [e]; exact add_mem h1 h1'
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by rw [zero_mul]; exact zero_mem _,
        by simp⟩
      smul_mem' := by
        rintro c a ⟨t, ht, htO, htx, h1⟩
        refine ⟨c • t, Submodule.smul_of_tower_mem _ c ht, zsmul_mem htO c,
          by rw [smul_mul_assoc]; exact zsmul_mem htx c, ?_⟩
        have e : (c • a) • x - x * (c • t) * x = c • (a • x - x * t * x) := by
          rw [smul_eq_mul, mul_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
        rw [e]; exact zsmul_mem h1 c }
  have hloc : ∀ p : ℕ, p.Prime → ∃ s : ℕ, ¬ p ∣ s ∧ (s : ℤ) ∈ I := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨t, ht, ⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩, ⟨s3, hs3, h3⟩⟩ := h p
    refine ⟨s1 * s2 * s3, not_dvd_mul p (not_dvd_mul p hs1 hs2) hs3, (s1 * s2 * s3) • t,
      Submodule.smul_of_tower_mem _ _ ht,
      nsmul_mem_of_dvd ⟨s2 * s3, by ring⟩ h1, ?_, ?_⟩
    · rw [smul_mul_assoc]; exact nsmul_mem_of_dvd ⟨s1 * s3, by ring⟩ h2
    · have e : ((s1 * s2 * s3 : ℕ) : ℤ) • x - x * ((s1 * s2 * s3) • t) * x =
          (s1 * s2 * s3) • (x - x * t * x) := by
        rw [natCast_zsmul, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [e]; exact nsmul_mem_of_dvd ⟨s1 * s2, by ring⟩ h3
  set g := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hg : g.natAbs = 1 := by
    by_contra hg1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
    obtain ⟨s, hs, hsI⟩ := hloc p hp
    rw [hI, Ideal.mem_span_singleton] at hsI
    exact hs (hpg.trans (by simpa using Int.natAbs_dvd_natAbs.2 hsI))
  have h1 : (1 : ℤ) ∈ I := by
    rw [hI, Ideal.span_singleton_eq_top.2 (Int.isUnit_iff_natAbs_eq.2 hg)]; trivial
  obtain ⟨t, ht, htO, htx, h1⟩ := h1
  exact ⟨t, ht, htO, htx, by rwa [one_smul] at h1⟩

end Item1

/-! ### Translations, `S τ_w`, and invariance -/

section Moebius

variable {q} [Module.Finite ℚ (Clf q)] [Nontrivial (Clf q)]
  (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
include hU

theorem tau_mem {O : Subring (Clf q)} {v : Clf q} (hv : v ∈ Vec q) (hvO : v ∈ O) :
    InSL2 q O (tau q v) := by
  rw [InSL2_iff]
  refine ⟨fun i j => ?_, by simpa using tau_mul_mem q hU (one_mem_SL2 q ⊤) hv⟩
  fin_cases i <;> fin_cases j <;> simp [tau, one_mem, zero_mem, hvO]

omit hU in
theorem moeb_tau (v x : Clf q) : moeb q (tau q v) (some x) = some (x + v) := by
  simp [moeb, tau]

/-- `S τ_w = (0 -1; 1 w)`, which sends `x` to `-(x + w)⁻¹`. -/
def Gmat (w : Clf q) : Matrix (Fin 2) (Fin 2) (Clf q) := !![0, -1; 1, w]

omit hU in
theorem Gmat_eq (w : Clf q) : Gmat w = Smat q * (tau q w * 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gmat, Smat, tau]

theorem Gmat_mem {O : Subring (Clf q)} {w : Clf q} (hw : w ∈ Vec q) (hwO : w ∈ O) :
    InSL2 q O (Gmat w) := by
  rw [InSL2_iff]
  refine ⟨fun i j => ?_, by rw [Gmat_eq]; exact Smat_mul_mem q (tau_mul_mem q hU (one_mem_SL2 q ⊤) hw)⟩
  fin_cases i <;> fin_cases j <;> simp [Gmat, one_mem, zero_mem, hwO]

omit hU in
theorem moeb_Gmat {w x : Clf q} (hz : x + w ≠ 0) :
    moeb q (Gmat w) (some x) = some (-Ring.inverse (x + w)) := by
  simp [moeb, Gmat, hz]

variable {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
include hO

/-- Translation by `Vec(O)` preserves completability. -/
theorem completable_translate {x v : Clf q} (hx : x ∈ Vec q) (hv : v ∈ Vec q) (hvO : v ∈ O)
    (h : Completable q O (some x)) : Completable q O (some (x + v)) := by
  have := item_invariant q hU hO (tau_mem hU hv hvO) (some x) hx h
  rwa [moeb_tau] at this

/-- Completability of `γ x` for `γ ∈ SL_2(O)` implies completability of `x`. -/
theorem completable_of_moeb {γ : Matrix (Fin 2) (Fin 2) (Clf q)} (hγ : InSL2 q O γ)
    {x : Option (Clf q)} (hx : IsCusp q x) (h : Completable q O (moeb q γ x)) :
    Completable q O x := by
  have hy := (cocycle_exists q hU hγ x hx).1
  obtain ⟨δ, hδ, e⟩ := (gammaRel_equivalence q hU hO).symm
    (x := (⟨x, hx⟩ : Cusp q)) (y := ⟨moeb q γ x, hy⟩) ⟨γ, hγ, rfl⟩
  have := item_invariant q hU hO hδ _ hy h
  rwa [e] at this

end Moebius

/-! ### Item (2): the reduction at a prime `p` -/

section Reduction

theorem nsmul_eq_qsmul (n : ℕ) (z : Clf q) : n • z = (n : ℚ) • z :=
  (Nat.cast_smul_eq_nsmul ℚ n z).symm

theorem field_identity {P A B C : ℚ} (hP : P ≠ 0) (e j : ℕ) :
    (A + P ^ (e + 1 + j) * (P ^ (e + 1) * B) + (P ^ (e + 1 + j)) ^ 2 * C) /
        P ^ (e + 1 + j + e + 1) = A / P ^ (e + 1 + j + e + 1) + B + P ^ j * C := by
  field_simp
  ring

variable {q} [Module.Finite ℚ (Clf q)] {ρ : Clf q →ₗ[ℚ] ℚ} (hρ : ρ 1 = 1)
  (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {O : Subring (Clf q)} (hOrd : IsOrder O)
  (hO : ∀ z ∈ O, transpose q z ∈ O ∧ bar q z ∈ O ∧ parity q z ∈ O)
  (p : ℕ) [hp : Fact p.Prime]
include hρ hU hOrd hO

/-- The claim in the proof of `lem:completable-local` (2): if every `x' ∈ Vec(K)` with
`p^{e_p} x' ∈ Vec(O_(p))` is completable at `p`, then every `x ∈ Vec(K)` is. -/
theorem completableAt_of_reduced {x : Clf q} (hx : x ∈ Vec q)
    (hred : ∀ x' ∈ Vec q, p ^ ep q O p • x' ∈ Oloc q p O →
      Completable q (Oloc q p O) (some x')) :
    Completable q (Oloc q p O) (some x) := by
  classical
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hbar : ∀ z ∈ O, bar q z ∈ O := fun z hz => (hO z hz).2.1
  have hO' : ∀ z ∈ Oloc q p O, transpose q z ∈ Oloc q p O := fun z hz =>
    Oloc_map q p O (fun z hz => (hO z hz).1) hz
  have hbar' : ∀ z ∈ Oloc q p O, bar q z ∈ Oloc q p O := fun z hz =>
    Oloc_map q p O hbar hz
  set e := ep q O p with he
  set P : ℚ := (p : ℚ) with hPdef
  have hP0 : P ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hpow : ∀ (n : ℕ) (z : Clf q), p ^ n • z = P ^ n • z := fun n z => by
    rw [nsmul_eq_qsmul q, Nat.cast_pow]
  -- some `p^k x` lies in `O_(p)`
  have hex : ∃ k : ℕ, p ^ k • x ∈ Oloc q p O := by
    obtain ⟨m, hm, hmx⟩ := exists_nsmul_mem hOrd x
    refine ⟨m.factorization p, m / p ^ m.factorization p, Nat.not_dvd_ordCompl hp.out hm, ?_⟩
    rw [← mul_smul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
    exact hmx
  set k := Nat.find hex with hkdef
  have hk : p ^ k • x ∈ Oloc q p O := Nat.find_spec hex
  have hmin : ∀ i < k, ¬ p ^ i • x ∈ Oloc q p O := fun i hi => Nat.find_min hex hi
  by_cases hke : k ≤ e
  · apply hred x hx
    rw [show e = (e - k) + k by omega, pow_add, mul_smul]
    exact nsmul_mem hk _
  push Not at hke
  obtain ⟨j, hj⟩ : ∃ j, k = e + 1 + j := ⟨k - e - 1, by omega⟩
  set y : Clf q := P ^ k • x with hydef
  have hyv : y ∈ Vec q := Submodule.smul_mem _ _ hx
  have hyO : y ∈ Oloc q p O := by rw [hydef, ← hpow]; exact hk
  set u : Clf q := P ^ j • x with hudef
  have huv : u ∈ Vec q := Submodule.smul_mem _ _ hx
  have hyu : y = P ^ (e + 1) • u := by rw [hydef, hudef, smul_smul, ← pow_add, hj]
  -- a vector `w ∈ Vec(O)` with `ord_p ⟨y, w⟩ ≤ e`
  obtain ⟨w, hwv, hwO, hwz⟩ : ∃ w ∈ Vec q, w ∈ O ∧ ¬ Zp p (Pq q ρ u w) := by
    by_contra hcon
    push Not at hcon
    have h1 := pow_ep_mem_of_local hρ hOrd hU p huv hcon
    apply hmin (k - 1) (by omega)
    rw [show k - 1 = e + j by omega, pow_add, mul_smul, hpow j, ← hudef]
    exact h1
  set w' : Clf q := if Zp p (Nq q ρ y / P ^ (k + e + 1)) then w else 0 with hw'def
  have hw'v : w' ∈ Vec q := by rw [hw'def]; split_ifs; exacts [hwv, zero_mem _]
  have hw'O : w' ∈ O := by rw [hw'def]; split_ifs; exacts [hwO, zero_mem _]
  set y' : Clf q := y + P ^ k • w' with hy'def
  have hy'v : y' ∈ Vec q := add_mem hyv (Submodule.smul_mem _ _ hw'v)
  have hy'O : y' ∈ Oloc q p O := by
    refine add_mem hyO ?_
    rw [← hpow]; exact nsmul_mem (le_Oloc q p O hw'O) _
  have hNy' : ¬ Zp p (Nq q ρ y' / P ^ (k + e + 1)) := by
    by_cases hc : Zp p (Nq q ρ y / P ^ (k + e + 1))
    · have hw'w : w' = w := by rw [hw'def, ite_eq_left_iff.2 (fun h => absurd hc h)]
      intro hcon
      have hPy : Pq q ρ y w = P ^ (e + 1) * Pq q ρ u w := by rw [hyu, Pq_smul_left]
      have e1 : Nq q ρ y' = Nq q ρ y + P ^ k * (P ^ (e + 1) * Pq q ρ u w) +
          (P ^ k) ^ 2 * Nq q ρ w := by
        rw [hy'def, hw'w, Nq_add, Pq_smul_right, Nq_smul q (P ^ k) w, hPy]
      have hid : Nq q ρ y' / P ^ (k + e + 1) =
          Nq q ρ y / P ^ (k + e + 1) + Pq q ρ u w + P ^ j * Nq q ρ w := by
        rw [e1, hj]
        exact field_identity hP0 e j
      rw [hid] at hcon
      have hNw : Zp p (Nq q ρ w) := Nq_zp hρ hOrd hbar p hwv (le_Oloc q p O hwO)
      have h3 : Zp p (P ^ j * Nq q ρ w) := zp_mul (zp_pow (zp_nat p) j) hNw
      apply hwz
      have e2 : Pq q ρ u w = (Nq q ρ y / P ^ (k + e + 1) + Pq q ρ u w + P ^ j * Nq q ρ w) -
          Nq q ρ y / P ^ (k + e + 1) - P ^ j * Nq q ρ w := by ring
      rw [e2]
      exact zp_sub (zp_sub hcon hc) h3
    · have hw'0 : w' = 0 := by rw [hw'def, ite_eq_right_iff.2 (fun h => absurd h hc)]
      rw [hy'def, hw'0, smul_zero, add_zero]; exact hc
  set z : Clf q := x + w' with hzdef
  have hzv : z ∈ Vec q := add_mem hx hw'v
  have hyz : y' = P ^ k • z := by rw [hy'def, hzdef, smul_add]
  have hz0 : z ≠ 0 := by
    intro h0
    apply hNy'
    rw [hyz, h0, smul_zero, Nq, zero_mul, map_zero, zero_div]
    exact zp_zero
  have hzu : IsUnit z := hU z (vec_mem_monoid q hzv) hz0
  have hNz : Nq q ρ z ≠ 0 := by
    intro h0
    have h1 : z * bar q z = 0 := by rw [nrd_eq q hρ hzv, h0, map_zero]
    have hb : bar q z = 0 := hzu.mul_left_cancel (h1.trans (mul_zero z).symm)
    exact hz0 (by rw [← bar_bar q z, hb, map_zero])
  have hinv : Ring.inverse z = (Nq q ρ z)⁻¹ • bar q z := by
    apply inverse_eq_of_mul_eq_one q hzu
    rw [mul_smul_comm, nrd_eq q hρ hzv, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hNz,
      map_one]
  set x' : Clf q := -Ring.inverse z with hx'def
  have hx'v : x' ∈ Vec q := by
    rw [hx'def, hinv]; exact neg_mem (Submodule.smul_mem _ _ (bar_mem_Vec q hzv))
  have hx'red : p ^ e • x' ∈ Oloc q p O := by
    have hc : Zp p (P ^ (k + e) / Nq q ρ y') :=
      zp_pow_div (k + e) (Nq_zp hρ hOrd hbar p hy'v hy'O) hNy'
    have hmem := neg_mem (qsmul_mem_Oloc q p O hc (hbar' _ hy'O))
    convert hmem using 1
    rw [hpow, hx'def, hinv, hyz, Nq_smul, map_smul, smul_smul, smul_neg, smul_smul]
    congr 2
    field_simp
    ring
  -- conclude
  have hx'c := hred x' hx'v hx'red
  refine completable_of_moeb hU hO' (Gmat_mem hU hw'v (le_Oloc q p O hw'O))
    (x := some x) hx ?_
  rw [moeb_Gmat hz0]
  exact hx'c

/-- The hypothesis of (2) at `p` makes every `x'` with `p^{e_p} x' ∈ Vec(O_(p))` completable
at `p`: translate by `Vec(O_(p))` into `p^{-e_p} Vec(O)`. -/
theorem reduced_completable
    (H : 0 < ep q O p → ∀ x ∈ Vec q, p ^ ep q O p • x ∈ O → Completable q O (some x))
    {x' : Clf q} (hx' : x' ∈ Vec q) (hred : p ^ ep q O p • x' ∈ Oloc q p O) :
    Completable q (Oloc q p O) (some x') := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hO' : ∀ z ∈ Oloc q p O, transpose q z ∈ Oloc q p O := fun z hz =>
    Oloc_map q p O (fun z hz => (hO z hz).1) hz
  set e := ep q O p with he
  set X : Clf q := p ^ e • x' with hXdef
  have hXO : X ∈ Oloc q p O := hred
  obtain ⟨s, hs, hsX⟩ := hred
  have hcop : IsCoprime (s : ℤ) ((p : ℤ) ^ e) := by
    rw [← Nat.cast_pow]
    exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right e
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hs)))
  obtain ⟨a, b, hab⟩ := hcop
  have hXv : X ∈ Vec q := Submodule.smul_of_tower_mem _ _ hx'
  set x'' : Clf q := x' - b • X with hx''def
  have hx''v : x'' ∈ Vec q := sub_mem hx' (zsmul_mem hXv b)
  have h1 : X = a • (s • X) + b • (p ^ e • X) := by
    conv_lhs => rw [← one_smul ℤ X, ← hab]
    rw [add_smul, mul_smul, mul_smul, natCast_zsmul, ← Nat.cast_pow, natCast_zsmul]
  have hx''O : p ^ e • x'' ∈ O := by
    have e2 : p ^ e • x'' = a • (s • X) := by
      rw [hx''def, smul_sub, smul_comm (p ^ e) b X, ← hXdef, sub_eq_iff_eq_add]
      exact h1
    rw [e2]; exact zsmul_mem hsX a
  have hc : Completable q O (some x'') := by
    by_cases he0 : e = 0
    · apply completable_of_mem
      have := hx''O
      rwa [he0, pow_zero, one_smul] at this
    · exact H (Nat.pos_of_ne_zero he0) x'' hx''v hx''O
  have hc' := completable_mono (le_Oloc q p O) hc
  have := completable_translate hU hO' hx''v (zsmul_mem hXv b) (zsmul_mem hXO b) hc'
  rwa [hx''def, sub_add_cancel] at this

end Reduction

/-! ### The lemma -/

/-- `lem:completable-local` (`cliff-revised-revision-01-auto.tex`, L4940-4951; proof
L4952-4971), with `def:completable-cusp` (L4855-4858) and `χ_x`, `L_x` (L4843):

"Let `O` be closed under the Clifford conjugations.
For a prime `p` let `ℤ_(p)` be the localization of `ℤ` at `p` and `O_(p) = ℤ_(p) O`, and say
that `x ∈ Vec(K)` is *completable at `p`* if there is `t ∈ Vec(O_(p))` such that
`t x ∈ O_(p)` and `x - x t x ∈ O_(p)`.
Let `Vec(O)^# = {u ∈ Vec(K) : u v̄ + v ū ∈ ℤ for all v ∈ Vec(O)}`, and let `p^{e_p}` be the
exponent of the `p`-primary part of the finite group `Vec(O)^#/Vec(O)`.
(1) A cusp `x ∈ Vec(K)` is completable if and only if it is completable at every prime `p`.
It is completable at every `p` with `x ∈ Vec(O_(p))`.
(2) Suppose that for every prime `p` with `e_p > 0`, every `x ∈ p^{-e_p} Vec(O)` is
completable. Then every cusp is completable.
Since translations by `Vec(O)` lie in `Γ`, the hypothesis of (2) only has to be checked for
the finitely many classes of `p^{-e_p} Vec(O)` modulo `Vec(O)`."

Formalization (`Clf q = CliffordAlgebra (-q)`, the paper's `v² = -q(v)` convention):
* `K = Clf(W, q)` over `ℚ`, finite-dimensional; `O` is an order (`IsOrder`: a subring that is
  a finitely generated `ℤ`-module and generates `K` over `ℚ`, the paper's definition L2290)
  closed under the three Clifford conjugations (`hO`).
* `O_(p)` is `Oloc q p O = {z : s z ∈ O for some s ∈ ℕ with p ∤ s}`, which is `ℤ_(p) O`
  (every element of `ℤ_(p) O` is `o / s`); "completable at `p`" is `Completable q (Oloc q p O)`,
  i.e. `def:completable-cusp` for the ring `O_(p)`, which is literally the printed condition.
* `Vec(O)^#` is `VecDual q O` (with `u v̄ + v ū = (n : K)` for some `n : ℤ`), `Vec(O)` is
  `vecO q O = Vec(K) ∩ O`, and `e_p` is `ep q O p = ord_p(exp(Vec(O)^#/Vec(O)))`; for a finite
  abelian group this is the exponent of its `p`-primary part. "Finite group" is formalized as
  "finite exponent" (first conjunct), which is all that `e_p` needs.
* `x ∈ p^{-e_p} Vec(O)` is `x ∈ Vec(K) ∧ p^{e_p} x ∈ O`. Cusps are `Option (Clf q)`,
  `none = ∞`, completable by definition.
* The last sentence is formalized as: translation by `v ∈ Vec(O)` preserves completability
  (fourth conjunct). The finiteness of `p^{-e_p}Vec(O)/Vec(O)` is not formalized.

Divergences:
* As in `lem_completable`, positive definiteness of `q` is replaced by strong anisotropy
  (`def:strongly-anisotropic`, through a functional `ρ` with `ρ 1 = 1`), used to invert
  nonzero elements of the Clifford monoid (`prop:anisotropic`); `ρ` also reads off the
  rational numbers `u ū` and `u v̄ + v ū`.
* The proof uses `ord_p` through `padicValRat`; `ℤ_(p) ⊂ ℚ` is `Zp p`. -/
theorem lem_completable_local [Module.Finite ℚ (Clf q)] (ρ : Clf q →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ) (O : Subring (Clf q)) (hOrd : IsOrder O)
    (hO : ∀ z ∈ O, transpose q z ∈ O ∧ bar q z ∈ O ∧ parity q z ∈ O) :
    AddMonoid.exponent (DualQuot q O) ≠ 0 ∧
    (∀ x ∈ Vec q,
      (Completable q O (some x) ↔ ∀ (p : ℕ) [Fact p.Prime], Completable q (Oloc q p O) (some x)) ∧
      ∀ (p : ℕ) [Fact p.Prime], x ∈ Oloc q p O → Completable q (Oloc q p O) (some x)) ∧
    ((∀ (p : ℕ) [Fact p.Prime], 0 < ep q O p →
        ∀ x ∈ Vec q, p ^ ep q O p • x ∈ O → Completable q O (some x)) →
      ∀ x : Option (Clf q), IsCusp q x → Completable q O x) ∧
    (∀ x ∈ Vec q, ∀ v ∈ Vec q, v ∈ O →
      (Completable q O (some x) ↔ Completable q O (some (x + v)))) := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x := fun x hx hx0 =>
    isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0
  have hOt : ∀ z ∈ O, transpose q z ∈ O := fun z hz => (hO z hz).1
  refine ⟨exponent_ne_zero hρ hOrd hU, fun x _ => ⟨⟨fun h p _ => completable_mono
    (le_Oloc q p O) h, completable_of_local⟩, fun p _ hx => completable_of_mem hx⟩,
    fun H x hx => ?_, fun x hx v hv hvO => ⟨completable_translate hU hOt hx hv hvO, fun h => ?_⟩⟩
  · cases x with
    | none => trivial
    | some x =>
      change x ∈ Vec q at hx
      exact completable_of_local fun p _ =>
        completableAt_of_reduced hρ hU hOrd hO p hx fun x' hx' hred =>
          reduced_completable hρ hU hOrd hO p (H p) hx' hred
  · have := completable_translate hU hOt (add_mem hx hv) (neg_mem hv) (neg_mem hvO) h
    rwa [add_neg_cancel_right] at this


end CliffAuto.Cusps.Local
