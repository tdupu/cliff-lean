import Mathlib
import CliffAuto.Orders.Basic

/-!
# Unlabelled example at auto tex L579–604, items (1) and (2)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, the example at
L579–604 (STATUS row `L579-example`). This file proves items (1) (`ℤ[i₁]` is the unique maximal
order of `ℚ[i₁]`) and (2) (the Hurwitz order `𝒪₃` is the unique maximal order of `ℚ[i₁,i₂]`
containing the Lipschitz order, and `Vec(𝒪₃) = Vec(ℤ[i₁,i₂]) ≅ ℤ³`), together with the
quaternion lemma `hz_of_integral` used again for item (3) in `Ex579/O4.lean`.
See `CliffAuto/CasesSmall/Ex579.lean` for the statement as a whole and the divergences.

## Models

* `ℚ[i₁] = Clf(ℚ, x²)` is Mathlib's `QuadraticAlgebra ℚ (-1) 0` (`QI`), with `i₁ = ω`.
* `ℚ[i₁,i₂] = Clf(ℚ², x² + y²)` is Mathlib's `ℍ[ℚ]`, with `i₁ = i`, `i₂ = j`, `i₁i₂ = k`
  (Mathlib identifies the Clifford algebra with `ℍ[ℚ]` by `CliffordAlgebraQuaternion.equiv`;
  not used here). The Clifford vectors are `span{1, i, j}`, i.e. `imK = 0`.
* Orders are `CliffAuto.Orders.IsOrder` (finitely generated subring spanning the algebra).

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. Statements and proofs are
AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
Responsibility for the mathematics stays with the human authors of the manuscript.
-/

namespace CliffAuto.CasesSmall.Ex579

open Polynomial CliffAuto.Orders

/-! ### Integrality of quadratic elements -/

theorem int_of_isIntegral {r : ℚ} (h : IsIntegral ℤ r) : ∃ z : ℤ, (z : ℚ) = r := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨z, by simpa using hz⟩

/-- An element `w ∉ ℚ`, integral over `ℤ`, with `w² - t w + s = 0`: then `t, s ∈ ℤ`.
(Adapted from `CliffAuto/Orders/OrderToCode.lean`, `trace_int_of_quadratic`, which gives `t`.) -/
theorem quad_coeffs_int {B : Type*} [Ring B] [Algebra ℚ B] [Nontrivial B] {w : B}
    (hw : IsIntegral ℤ w) {t s : ℚ}
    (hq : w * w - t • w + algebraMap ℚ B s = 0) (hns : w ∉ (algebraMap ℚ B).range) :
    (∃ z : ℤ, (z : ℚ) = t) ∧ ∃ z : ℤ, (z : ℚ) = s := by
  set m : ℚ[X] := X ^ 2 - C t * X + C s with hm
  have hmdeg : m.natDegree = 2 := by rw [hm]; compute_degree!
  have hmmon : m.Monic := by
    rw [Monic, leadingCoeff, hmdeg, hm]; simp
  have hwQ : IsIntegral ℚ w := hw.tower_top
  have hmw : aeval w m = 0 := by
    rw [hm]; simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, map_pow]
    rw [← hq, Algebra.smul_def, sq]
  have hdvd : minpoly ℚ w ∣ m := minpoly.dvd ℚ w hmw
  have h2 : 2 ≤ (minpoly ℚ w).natDegree := (minpoly.two_le_natDegree_iff hwQ).mpr hns
  have heq : m = minpoly ℚ w :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hwQ) hmmon hdvd (by omega)
  obtain ⟨f, hfmon, hf⟩ := hw
  have hdvd' : minpoly ℚ w ∣ f.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_def, hf]
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hfmon hdvd'
  rw [← heq, hmmon.leadingCoeff, C_1, mul_one] at hg
  refine ⟨⟨-g.coeff 1, ?_⟩, ⟨g.coeff 0, ?_⟩⟩
  · have := congrArg (fun p => p.coeff 1) hg
    simp only [coeff_map, eq_intCast, hm, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C] at this
    push_cast
    norm_num at this
    linarith
  · have := congrArg (fun p => p.coeff 0) hg
    simp only [coeff_map, eq_intCast, hm, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C] at this
    norm_num at this
    linarith

/-- Elements of an order are integral over `ℤ`. -/
theorem isIntegral_of_mem {B : Type*} [Ring B] [Algebra ℚ B] {O : Subring B} (hO : IsOrder O)
    {x : B} (hx : x ∈ O) : IsIntegral ℤ x :=
  IsIntegral.of_mem_of_fg (subalgebraOfSubring O)
    ((Submodule.fg_iff_addSubgroup_fg _).mpr hO.1) x hx

/-- A rational whose square is an integer is an integer. -/
theorem int_of_sq_int {r : ℚ} {n : ℤ} (h : r ^ 2 = n) : ∃ z : ℤ, (z : ℚ) = r := by
  apply int_of_isIntegral
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  rw [h]
  simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := n)

/-! ### Parity -/

theorem sq_emod_four (a : ℤ) : a ^ 2 % 4 = a % 2 := by
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
  · have : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [this]; generalize k * k = t; omega
  · have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [this]; generalize k * k + k = t; omega

/-- `a₀² + a₁² + a₂² + a₃² ≡ 0 (mod 4)` forces all `aᵢ` to have the same parity. -/
theorem parity4 (a0 a1 a2 a3 n : ℤ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 4 * n) :
    (a1 - a0) % 2 = 0 ∧ (a2 - a0) % 2 = 0 ∧ (a3 - a0) % 2 = 0 := by
  have h0 := sq_emod_four a0
  have h1 := sq_emod_four a1
  have h2 := sq_emod_four a2
  have h3 := sq_emod_four a3
  generalize a0 ^ 2 = s0 at *
  generalize a1 ^ 2 = s1 at *
  generalize a2 ^ 2 = s2 at *
  generalize a3 ^ 2 = s3 at *
  omega

/-- `a₀² + a₁² ≡ 0 (mod 4)` forces both `aᵢ` even. -/
theorem parity2 (a0 a1 n : ℤ) (h : a0 ^ 2 + a1 ^ 2 = 4 * n) : a0 % 2 = 0 ∧ a1 % 2 = 0 := by
  have h0 := sq_emod_four a0
  have h1 := sq_emod_four a1
  generalize a0 ^ 2 = s0 at *
  generalize a1 ^ 2 = s1 at *
  omega

/-! ### Item (1): `ℤ[i₁]` in `ℚ[i₁]` -/

/-- `ℚ[i₁] = Clf(ℚ, x²)`, with `i₁ = ω`, `ω² = -1`. -/
abbrev QI := QuadraticAlgebra ℚ (-1) 0

theorem QI_algebraMap (r : ℚ) : algebraMap ℚ QI r = ⟨r, 0⟩ := by
  rw [← QuadraticAlgebra.C_eq_algebraMap]; rfl

@[simp] theorem re_alg (r : ℚ) : (algebraMap ℚ QI r).re = r := by rw [QI_algebraMap]
@[simp] theorem im_alg (r : ℚ) : (algebraMap ℚ QI r).im = 0 := by rw [QI_algebraMap]

/-- The Gaussian integers `𝒪₂ = ℤ[i₁] ⊂ ℚ[i₁]`. -/
def GI : Subring QI where
  carrier := {z | ∃ a b : ℤ, z = ⟨a, b⟩}
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  one_mem' := ⟨1, 0, by ext <;> simp <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c, by ext <;> simp <;> ring⟩

/-- `ω`. -/
def ωQ : QI := ⟨0, 1⟩

theorem GI_eq_span : GI.toAddSubgroup =
    (Submodule.span ℤ (Set.range ![(1 : QI), ωQ])).toAddSubgroup := by
  ext z
  simp only [Subring.mem_toAddSubgroup, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun, Fin.sum_univ_two]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨![a, b], by ext <;> simp [ωQ]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, by ext <;> simp [ωQ]⟩

theorem GI_isOrder : IsOrder GI := by
  refine ⟨?_, ?_⟩
  · rw [GI_eq_span]
    exact (Submodule.fg_iff_addSubgroup_fg _).1 (Submodule.fg_span (Set.finite_range _))
  · refine eq_top_iff.2 fun z _ => ?_
    have hω : ωQ ∈ Algebra.adjoin ℚ (GI : Set QI) := Algebra.subset_adjoin ⟨0, 1, by simp [ωQ]⟩
    have hz : z = algebraMap ℚ QI z.re + z.im • ωQ := by
      ext <;> simp [ωQ]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hω _)

theorem QI_quadratic (z : QI) :
    z * z - (2 * z.re) • z + algebraMap ℚ QI (z.re ^ 2 + z.im ^ 2) = 0 := by
  ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero, smul_eq_mul, re_alg, im_alg] <;> ring

/-- An element of `ℚ[i₁]` integral over `ℤ` lies in `ℤ[i₁]`. -/
theorem mem_GI_of_integral (z : QI) (hz : IsIntegral ℤ z) : z ∈ GI := by
  by_cases hs : z ∈ (algebraMap ℚ QI).range
  · obtain ⟨r, rfl⟩ := hs
    have hr : IsIntegral ℤ r := isIntegral_algebraMap_iff.1 hz
    obtain ⟨n, rfl⟩ := int_of_isIntegral hr
    exact ⟨n, 0, by ext <;> simp⟩
  · obtain ⟨⟨a, ha⟩, ⟨N, hN⟩⟩ := quad_coeffs_int hz (QI_quadratic z) hs
    obtain ⟨b, hb⟩ := int_of_sq_int (r := 2 * z.im) (n := 4 * N - a ^ 2) (by
      push_cast; rw [hN, ha]; ring)
    obtain ⟨h0, h1⟩ := parity2 a b N (by
      have : ((a ^ 2 + b ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
        push_cast; rw [hb, ha, hN]; ring
      exact_mod_cast this)
    refine ⟨a / 2, b / 2, ?_⟩
    have ea : ((a / 2 : ℤ) : ℚ) = z.re := by
      have : a = 2 * (a / 2) := by omega
      have h : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) := by exact_mod_cast this
      linarith
    have eb : ((b / 2 : ℤ) : ℚ) = z.im := by
      have : b = 2 * (b / 2) := by omega
      have h : (b : ℚ) = 2 * ((b / 2 : ℤ) : ℚ) := by exact_mod_cast this
      linarith
    ext <;> simp [ea, eb]

/-- Every order of `ℚ[i₁]` is contained in `ℤ[i₁]`. -/
theorem le_GI (O : Subring QI) (hO : IsOrder O) : O ≤ GI := fun _ hx =>
  mem_GI_of_integral _ (isIntegral_of_mem hO hx)

/-- **Item (1).** `ℤ[i₁]` is a maximal order of `ℚ[i₁]`, every order is contained in it, and it
is the only maximal order. -/
theorem item1 : IsMaximalOrder GI ∧ (∀ O : Subring QI, IsOrder O → O ≤ GI) ∧
    ∀ O : Subring QI, IsMaximalOrder O → O = GI :=
  ⟨⟨GI_isOrder, fun O hO hle => le_antisymm (le_GI O hO) hle⟩, le_GI,
    fun O hO => (hO.2 GI GI_isOrder (le_GI O hO.1)).symm⟩

/-! ### Quaternions: the Lipschitz and Hurwitz orders -/

open Quaternion

/-- `i, j, k ∈ ℍ[ℚ]`. -/
def qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℚ] := ⟨0, 0, 0, 1⟩
/-- `ζ = (1 + i + j + k)/2`. -/
def qζ : ℍ[ℚ] := ⟨1/2, 1/2, 1/2, 1/2⟩

/-- Hurwitz coordinates: `q = m₀ ζ + m₁ i + m₂ j + m₃ k` with `mᵢ ∈ ℤ`. -/
def HZ (q : ℍ[ℚ]) : Prop :=
  ∃ m0 m1 m2 m3 : ℤ, q = ⟨(m0 : ℚ) / 2, (m0 : ℚ) / 2 + m1, (m0 : ℚ) / 2 + m2, (m0 : ℚ) / 2 + m3⟩

/-- The Hurwitz order `𝒪₃ = ℤ[i₁,i₂][(1+i₁+i₂+i₁i₂)/2]` (the `ℤ`-span of `ζ, i, j, k`; the
product formula below shows it is a ring). -/
def Hur : Subring ℍ[ℚ] where
  carrier := {q | HZ q}
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> simp⟩
  one_mem' := ⟨2, -1, -1, -1, by ext <;> norm_num⟩
  add_mem' := by
    rintro _ _ ⟨m0, m1, m2, m3, rfl⟩ ⟨n0, n1, n2, n3, rfl⟩
    exact ⟨m0 + n0, m1 + n1, m2 + n2, m3 + n3, by ext <;> simp <;> push_cast <;> ring⟩
  neg_mem' := by
    rintro _ ⟨m0, m1, m2, m3, rfl⟩
    exact ⟨-m0, -m1, -m2, -m3, by ext <;> simp <;> push_cast <;> ring⟩
  mul_mem' := by
    rintro _ _ ⟨m0, m1, m2, m3, rfl⟩ ⟨n0, n1, n2, n3, rfl⟩
    refine ⟨-m0*n0 - m0*n1 - m0*n2 - m0*n3 - m1*n0 - 2*m1*n1 - m2*n0 - 2*m2*n2 - m3*n0 - 2*m3*n3,
      m0*n0 + m0*n1 + m0*n3 + m1*n0 + m1*n1 + m2*n0 + m2*n2 + m2*n3 - m3*n2 + m3*n3,
      m0*n0 + m0*n1 + m0*n2 + m1*n1 - m1*n3 + m2*n0 + m2*n2 + m3*n0 + m3*n1 + m3*n3,
      m0*n0 + m0*n2 + m0*n3 + m1*n0 + m1*n1 + m1*n2 - m2*n1 + m2*n2 + m3*n0 + m3*n3, ?_⟩
    ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> push_cast <;> ring

/-- The Lipschitz order `ℤ[i₁,i₂] = ℤ + ℤi + ℤj + ℤk`. -/
def Lip : Subring ℍ[ℚ] where
  carrier := {q | ∃ a b c d : ℤ, q = ⟨a, b, c, d⟩}
  zero_mem' := ⟨0, 0, 0, 0, by ext <;> simp⟩
  one_mem' := ⟨1, 0, 0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    exact ⟨a + a', b + b', c + c', d + d', by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, rfl⟩
    exact ⟨-a, -b, -c, -d, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    refine ⟨a*a' - b*b' - c*c' - d*d', a*b' + b*a' + c*d' - d*c',
      a*c' - b*d' + c*a' + d*b', a*d' + b*c' - c*b' + d*a', ?_⟩
    ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> push_cast <;> ring

theorem qi_mem_Lip : qi ∈ Lip := ⟨0, 1, 0, 0, by ext <;> simp [qi]⟩
theorem qj_mem_Lip : qj ∈ Lip := ⟨0, 0, 1, 0, by ext <;> simp [qj]⟩
theorem qk_mem_Lip : qk ∈ Lip := ⟨0, 0, 0, 1, by ext <;> simp [qk]⟩

/-- The paper's `𝒪₃ = ℤ[i₁,i₂][(1+i₁+i₂+i₁i₂)/2]` is literally `Hur`: the subring generated
by `i, j, ζ`. -/
theorem Hur_eq_closure : Hur = Subring.closure {qi, qj, qζ} := by
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨m0, m1, m2, m3, rfl⟩
    have hi : qi ∈ Subring.closure {qi, qj, qζ} := Subring.subset_closure (by simp)
    have hj : qj ∈ Subring.closure {qi, qj, qζ} := Subring.subset_closure (by simp)
    have hz : qζ ∈ Subring.closure {qi, qj, qζ} := Subring.subset_closure (by simp)
    have hk : qk ∈ Subring.closure {qi, qj, qζ} := by
      have : qk = qi * qj := by ext <;> simp [qi, qj, qk]
      rw [this]; exact Subring.mul_mem _ hi hj
    have e : (⟨(m0 : ℚ) / 2, (m0 : ℚ) / 2 + m1, (m0 : ℚ) / 2 + m2, (m0 : ℚ) / 2 + m3⟩ : ℍ[ℚ]) =
        m0 • qζ + m1 • qi + m2 • qj + m3 • qk := by
      ext <;> simp [qζ, qi, qj, qk] <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (zsmul_mem hz _) (zsmul_mem hi _)) (zsmul_mem hj _))
      (zsmul_mem hk _)
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨0, 1, 0, 0, by ext <;> simp [qi]⟩
    · exact ⟨0, 0, 1, 0, by ext <;> simp [qj]⟩
    · exact ⟨1, 0, 0, 0, by ext <;> simp [qζ]⟩

theorem Lip_le_Hur : Lip ≤ Hur := by
  rintro _ ⟨a, b, c, d, rfl⟩
  exact ⟨2 * a, b - a, c - a, d - a, by ext <;> simp⟩

theorem Hur_eq_span : Hur.toAddSubgroup =
    (Submodule.span ℤ (Set.range ![qζ, qi, qj, qk])).toAddSubgroup := by
  ext z
  simp only [Subring.mem_toAddSubgroup, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun, Fin.sum_univ_four]
  constructor
  · rintro ⟨m0, m1, m2, m3, rfl⟩
    exact ⟨![m0, m1, m2, m3], by ext <;> simp [qζ, qi, qj, qk] <;> ring⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, c 2, c 3, by ext <;> simp [qζ, qi, qj, qk] <;> ring⟩

/-- An order of `ℍ[ℚ]` containing `i, j, k` (hence `1, i, j, k`) spans `ℍ[ℚ]`. -/
theorem adjoin_eq_top {O : Subring ℍ[ℚ]} (hi : qi ∈ O) (hj : qj ∈ O) (hk : qk ∈ O) :
    Algebra.adjoin ℚ (O : Set ℍ[ℚ]) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : z = algebraMap ℚ ℍ[ℚ] z.re + z.imI • qi + z.imJ • qj + z.imK • qk := by
    ext <;> simp [qi, qj, qk]
  rw [hz]
  exact add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin hi) _))
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin hj) _))
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin hk) _)

theorem Hur_isOrder : IsOrder Hur := by
  refine ⟨?_, adjoin_eq_top (Lip_le_Hur qi_mem_Lip) (Lip_le_Hur qj_mem_Lip)
    (Lip_le_Hur qk_mem_Lip)⟩
  rw [Hur_eq_span]
  exact (Submodule.fg_iff_addSubgroup_fg _).1 (Submodule.fg_span (Set.finite_range _))

theorem quat_quadratic (q : ℍ[ℚ]) :
    q * q - (2 * q.re) • q + algebraMap ℚ ℍ[ℚ] (normSq q) = 0 := by
  have h1 := Quaternion.self_mul_star q
  rw [Quaternion.star_eq_two_re_sub, mul_sub, Quaternion.mul_coe_eq_smul] at h1
  rw [Quaternion.algebraMap_def, ← h1]; abel

/-- An integral quaternion has `2 re q ∈ ℤ` and `N(q) ∈ ℤ`. -/
theorem quat_int (q : ℍ[ℚ]) (hq : IsIntegral ℤ q) :
    (∃ z : ℤ, (z : ℚ) = 2 * q.re) ∧ ∃ z : ℤ, (z : ℚ) = normSq q := by
  by_cases hs : q ∈ (algebraMap ℚ ℍ[ℚ]).range
  · obtain ⟨r, rfl⟩ := hs
    have hr : IsIntegral ℤ r := isIntegral_algebraMap_iff.1 hq
    obtain ⟨z, hz⟩ := int_of_isIntegral hr
    refine ⟨⟨2 * z, ?_⟩, ⟨z * z, ?_⟩⟩
    · simp [hz]
    · rw [Quaternion.normSq_def']; simp [hz]; ring
  · exact quad_coeffs_int hq (quat_quadratic q) hs

/-- **Key lemma.** If `q, q i, q j, q k` are integral over `ℤ`, then `q` is a Hurwitz
quaternion. -/
theorem hz_of_integral (q : ℍ[ℚ]) (h0 : IsIntegral ℤ q) (h1 : IsIntegral ℤ (q * qi))
    (h2 : IsIntegral ℤ (q * qj)) (h3 : IsIntegral ℤ (q * qk)) : HZ q := by
  obtain ⟨⟨a0, ha0⟩, ⟨n, hn⟩⟩ := quat_int q h0
  obtain ⟨⟨a1, ha1⟩, -⟩ := quat_int _ h1
  obtain ⟨⟨a2, ha2⟩, -⟩ := quat_int _ h2
  obtain ⟨⟨a3, ha3⟩, -⟩ := quat_int _ h3
  simp only [qi, qj, qk, Quaternion.re_mul] at ha1 ha2 ha3
  norm_num at ha1 ha2 ha3
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨p1, p2, p3⟩ := parity4 a0 (-a1) (-a2) (-a3) n (by
    have : ((a0 ^ 2 + (-a1) ^ 2 + (-a2) ^ 2 + (-a3) ^ 2 : ℤ) : ℚ) = 4 * n := by
      push_cast; rw [hn, ha0, ha1, ha2, ha3]; ring
    exact_mod_cast this)
  refine ⟨a0, (-a1 - a0) / 2, (-a2 - a0) / 2, (-a3 - a0) / 2, ?_⟩
  have e1 : (((-a1 - a0) / 2 : ℤ) : ℚ) = (-a1 - a0) / 2 := by
    have : -a1 - a0 = 2 * ((-a1 - a0) / 2) := by omega
    have h : ((-a1 - a0 : ℤ) : ℚ) = 2 * (((-a1 - a0) / 2 : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at h; linarith
  have e2 : (((-a2 - a0) / 2 : ℤ) : ℚ) = (-a2 - a0) / 2 := by
    have : -a2 - a0 = 2 * ((-a2 - a0) / 2) := by omega
    have h : ((-a2 - a0 : ℤ) : ℚ) = 2 * (((-a2 - a0) / 2 : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at h; linarith
  have e3 : (((-a3 - a0) / 2 : ℤ) : ℚ) = (-a3 - a0) / 2 := by
    have : -a3 - a0 = 2 * ((-a3 - a0) / 2) := by omega
    have h : ((-a3 - a0 : ℤ) : ℚ) = 2 * (((-a3 - a0) / 2 : ℤ) : ℚ) := by exact_mod_cast this
    push_cast at h; linarith
  rw [e1, e2, e3, ha0, ha1, ha2, ha3]
  ext <;> simp <;> ring

/-- Every order of `ℍ[ℚ]` containing the Lipschitz order lies in the Hurwitz order. -/
theorem le_Hur (O : Subring ℍ[ℚ]) (hO : IsOrder O) (hL : Lip ≤ O) : O ≤ Hur := fun q hq =>
  hz_of_integral q (isIntegral_of_mem hO hq)
    (isIntegral_of_mem hO (O.mul_mem hq (hL qi_mem_Lip)))
    (isIntegral_of_mem hO (O.mul_mem hq (hL qj_mem_Lip)))
    (isIntegral_of_mem hO (O.mul_mem hq (hL qk_mem_Lip)))

/-- Clifford vectors of `ℍ[ℚ] = ℚ[i₁,i₂]`: `span{1, i₁, i₂}`, i.e. `imK = 0`. -/
def IsVecQ (q : ℍ[ℚ]) : Prop := q.imK = 0

/-- `ℤ³ → Vec`, `(a, b, c) ↦ a + b i₁ + c i₂`. -/
def vec3 (n : Fin 3 → ℤ) : ℍ[ℚ] := ⟨n 0, n 1, n 2, 0⟩

theorem vec3_injective : Function.Injective vec3 := by
  intro n n' h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  simp only [vec3, Int.cast_inj] at h0 h1 h2
  funext t; fin_cases t <;> assumption

/-- `Vec(𝒪₃) = Vec(ℤ[i₁,i₂]) = ℤ + ℤ i₁ + ℤ i₂ ≅ ℤ³`. -/
theorem vec_Hur : {q | q ∈ Hur ∧ IsVecQ q} = {q | q ∈ Lip ∧ IsVecQ q} ∧
    {q | q ∈ Lip ∧ IsVecQ q} = Set.range vec3 := by
  refine ⟨Set.ext fun q => ⟨fun ⟨hq, hv⟩ => ⟨?_, hv⟩, fun ⟨hq, hv⟩ => ⟨Lip_le_Hur hq, hv⟩⟩,
    Set.ext fun q => ⟨?_, ?_⟩⟩
  · obtain ⟨m0, m1, m2, m3, rfl⟩ := hq
    simp only [IsVecQ] at hv
    have h3 : (m0 : ℚ) = -2 * m3 := by linarith
    have h3' : m0 = -2 * m3 := by exact_mod_cast h3
    refine ⟨-m3, m1 - m3, m2 - m3, 0, ?_⟩
    ext <;> simp [h3] <;> ring
  · rintro ⟨⟨a, b, c, d, rfl⟩, hv⟩
    simp only [IsVecQ] at hv
    refine ⟨![a, b, c], ?_⟩
    ext <;> simp [vec3, hv]
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n 0, n 1, n 2, 0, by simp [vec3]⟩, rfl⟩

/-- **Item (2).** The Lipschitz order is contained in the Hurwitz order `𝒪₃`, which is a maximal
order; every order containing the Lipschitz order lies in `𝒪₃`, so `𝒪₃` is the unique maximal
order containing it; and `Vec(𝒪₃) = Vec(ℤ[i₁,i₂]) ≅ ℤ³`. -/
theorem item2 :
    Lip ≤ Hur ∧ Hur = Subring.closure {qi, qj, qζ} ∧ IsMaximalOrder Hur ∧
    (∀ O : Subring ℍ[ℚ], IsOrder O → Lip ≤ O → O ≤ Hur) ∧
    (∀ O : Subring ℍ[ℚ], IsMaximalOrder O → Lip ≤ O → O = Hur) ∧
    {q | q ∈ Hur ∧ IsVecQ q} = {q | q ∈ Lip ∧ IsVecQ q} ∧
    {q | q ∈ Lip ∧ IsVecQ q} = Set.range vec3 ∧ Function.Injective vec3 :=
  ⟨Lip_le_Hur, Hur_eq_closure,
    ⟨Hur_isOrder, fun O hO hle => le_antisymm (le_Hur O hO (Lip_le_Hur.trans hle)) hle⟩,
    le_Hur, fun O hO hL => (hO.2 Hur Hur_isOrder (le_Hur O hO.1 hL)).symm,
    vec_Hur.1, vec_Hur.2, vec3_injective⟩

end CliffAuto.CasesSmall.Ex579
