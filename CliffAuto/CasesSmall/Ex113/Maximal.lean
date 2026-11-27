import CliffAuto.CasesSmall.Ex113.Orders

/-!
# `ex:113`, part 3: the four orders are maximal

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `ex:113`
(L559: "we found four maximal orders"). The tex obtains maximality from a `magma` computation
(L551–552); it gives no proof. The proof here is new.

## Proof

Write `I = i₁i₂a₃` (central, `I² = 3`) and `ȳ` for Clifford conjugation. For every `y`,
`t(y) = y + ȳ = 2y₀ + 2y₇ I` is central (`y₀`, `y₇` the coordinates of `1` and `I`), so `y` and
`ȳ` commute. If `y` is integral over `ℤ`, so is `ȳ` (conjugation is an anti-automorphism), hence
so is `t(y)` (computed in the commutative subalgebra `ℤ[y, ȳ]`). Now `t = a + bI` satisfies
`t² - 2a t + (a² - 3b²) = 0`; integrality gives `2a ∈ ℤ` and `a² - 3b² ∈ ℤ`, and then
`a, b ∈ ℤ` because `ℤ[√3]` is integrally closed (`3 ≢ 1 mod 4`). So: **`2y₀` and `2y₇` are
integers for every element `y` of every order** (`trd_int`). This is integrality of the reduced
trace `A → ℚ(√3)` of the quaternion algebra `(-1,-1,-3 / ℚ)` over its centre `ℚ(√3)`.

If `L ⊇ 𝒪` is an order and `x ∈ L`, then `x b_j ∈ L` for each basis vector `b_j` of `𝒪`, so
the sixteen numbers `2 (x b_j)₀`, `2 (x b_j)₇` are integers. For each of the four orders an
explicit integer matrix (`R0`, `R7`, computed in Python) expresses the coordinates of `x` in the
basis of `𝒪` as integer combinations of these sixteen numbers; so `x ∈ 𝒪`. (The dual of `𝒪`
for the reduced trace is `𝒪` itself: the algebra is unramified at every finite prime of
`ℚ(√3)`.)

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The proof
strategy, the matrices `F0, F7, R0, R7` (computed with exact arithmetic in Python/sympy) and the
Lean proofs are AI-generated; the kernel re-checks the matrices. No human has reviewed this
file yet. Responsibility for the mathematics stays with the human authors of the manuscript.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex113

open CliffCases Matrix CliffordAlgebra CliffAuto.Clifford Polynomial

/-! ### Clifford conjugation and the centre -/

/-- `I = i₁ i₂ a₃`, central with `I² = 3`. -/
def I7 : A := Cl.mk ![0, 0, 0, 0, 0, 0, 0, 1]

theorem I7_central (y : A) : I7 * y = y * I7 := by
  have h : (LinearMap.mulLeft ℚ I7 : A →ₗ[ℚ] A) = LinearMap.mulRight ℚ I7 := by
    refine bA.ext fun i => ?_
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, bA_apply]
    revert i; decide +kernel
  exact LinearMap.congr_fun h y

theorem conj_coords (y : A) :
    Cl.conj y = Cl.mk ![y 0, -y 1, -y 2, -y 3, -y 4, -y 5, -y 6, y 7] := by
  funext k; fin_cases k <;> simp (config := {decide := true}) [Cl.conj, Cl.rev, Cl.par, Cl.mk]

/-- `y + ȳ = 2y₀ + 2y₇ I`. -/
theorem add_conj (y : A) : y + Cl.conj y = (2 * y 0) • (1 : A) + (2 * y 7) • I7 := by
  rw [conj_coords, one_lit]
  funext k; simp only [Cl.add_apply, Cl.smul_apply]
  fin_cases k <;> simp [Cl.mk, I7] <;> ring

theorem add_conj_central (y z : A) : (y + Cl.conj y) * z = z * (y + Cl.conj y) := by
  rw [add_conj, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    one_mul, mul_one, I7_central]

theorem commute_conj (y : A) : Commute y (Cl.conj y) := by
  have h : Cl.conj y = (y + Cl.conj y) - y := by abel
  change y * Cl.conj y = Cl.conj y * y
  rw [h, mul_sub, sub_mul, add_conj_central]

theorem conj_one : Cl.conj (1 : A) = 1 := by decide +kernel

/-- Clifford conjugation as a ring map `A → Aᵐᵒᵖ`. -/
def conjOp : A →+* Aᵐᵒᵖ where
  toFun y := MulOpposite.op (Cl.conj y)
  map_one' := by rw [conj_one]; rfl
  map_mul' x y := by rw [conj_mul]; rfl
  map_zero' := by rw [show Cl.conj (0 : A) = conjL 0 from rfl, map_zero]; rfl
  map_add' x y := by
    rw [show Cl.conj (x + y) = conjL (x + y) from rfl, map_add]; rfl

theorem isIntegral_conj {y : A} (hy : IsIntegral ℤ y) : IsIntegral ℤ (Cl.conj y) := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p, hp, ?_⟩
  have h0 : Polynomial.aeval y p = 0 := hpy
  have h1 := Polynomial.aeval_algHom_apply conjOp.toIntAlgHom y p
  rw [h0, map_zero] at h1
  change Polynomial.aeval (MulOpposite.op (Cl.conj y)) p = 0 at h1
  rw [Polynomial.aeval_op_apply] at h1
  exact MulOpposite.op_injective (h1.trans MulOpposite.op_zero.symm)

open scoped IsMulCommutative in
theorem isIntegral_add_conj {y : A} (hy : IsIntegral ℤ y) : IsIntegral ℤ (y + Cl.conj y) := by
  let S := Algebra.adjoin ℤ ({y, Cl.conj y} : Set A)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℤ (by
    intro a ha b hb _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Commute.refl _
    · exact commute_conj _
    · exact (commute_conj _).symm
    · exact Commute.refl _)
  have m1 : y ∈ S := Algebra.subset_adjoin (by simp)
  have m2 : Cl.conj y ∈ S := Algebra.subset_adjoin (by simp)
  have i1 : IsIntegral ℤ (⟨y, m1⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).1 hy
  have i2 : IsIntegral ℤ (⟨Cl.conj y, m2⟩ : S) :=
    (isIntegral_algHom_iff S.val Subtype.val_injective).1 (isIntegral_conj hy)
  have := (i1.add i2).map S.val
  simpa using this

/-! ### Number theory in `ℤ[√3]` -/

/-- Copied from `CliffAuto/CasesO5/NotInvariant.lean` (`int_of_isIntegral'`). -/
theorem int_of_isIntegral {r : ℚ} (h : IsIntegral ℤ r) : ∃ z : ℤ, (z : ℚ) = r := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨z, by simpa using hz⟩

/-- Copied from `CliffAuto/CasesO5/NotInvariant.lean` (`trace_int_of_quadratic'`). -/
theorem trace_int_of_quadratic {B : Type*} [Ring B] [Algebra ℚ B] [Nontrivial B] {w : B}
    (hw : IsIntegral ℤ w) {t s : ℚ}
    (hq : w * w - t • w + algebraMap ℚ B s = 0) (hns : w ∉ (algebraMap ℚ B).range) :
    ∃ z : ℤ, (z : ℚ) = t := by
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
  refine ⟨-g.coeff 1, ?_⟩
  have := congrArg (fun p => p.coeff 1) hg
  simp only [coeff_map, eq_intCast, hm, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C] at this
  push_cast
  norm_num at this
  linarith

/-- If `3 q²` is an integer then so is `q`. -/
theorem int_of_three_sq {q : ℚ} {n : ℤ} (h : 3 * q ^ 2 = n) : ∃ m : ℤ, q = m := by
  have hint : IsIntegral ℤ (3 * q) := by
    refine ⟨X ^ 2 - C (3 * n), ?_, ?_⟩
    · exact monic_X_pow_sub_C _ (by norm_num)
    · rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast]
      push_cast
      linear_combination 3 * h
  obtain ⟨m, hm⟩ := int_of_isIntegral hint
  have h3 : (3 : ℤ) ∣ m ^ 2 := ⟨n, by
    have : ((m ^ 2 : ℤ) : ℚ) = 3 * n := by push_cast; rw [hm, ← h]; ring
    exact_mod_cast this⟩
  obtain ⟨k, hk⟩ := Int.prime_three.dvd_of_dvd_pow h3
  exact ⟨k, by
    have : (m : ℚ) = 3 * k := by exact_mod_cast hk
    linarith⟩

/-- `N² - 3M² ≡ 0 (mod 4)` forces `N` and `M` even. -/
theorem even_of_norm (N M S : ℤ) (h : N ^ 2 - 3 * M ^ 2 = 4 * S) :
    ∃ u v : ℤ, N = 2 * u ∧ M = 2 * v := by
  have key : ∀ a : ℤ, ∃ b r, a = 2 * b + r ∧ (r = 0 ∨ r = 1) ∧
      a ^ 2 = 4 * (b ^ 2 + b * r) + r := by
    intro a
    have ha := (Int.mul_ediv_add_emod a 2).symm
    have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
    generalize a / 2 = b at ha
    generalize a % 2 = r at ha hr
    refine ⟨b, r, ha, hr, ?_⟩
    subst ha
    rcases hr with rfl | rfl <;> ring
  obtain ⟨u, r, e1, hr, q1⟩ := key N
  obtain ⟨v, r', e2, hr', q2⟩ := key M
  rw [q1, q2] at h
  generalize u ^ 2 + u * r = U at h
  generalize v ^ 2 + v * r' = V at h
  have : r = 0 ∧ r' = 0 := by omega
  exact ⟨u, v, by omega, by omega⟩

/-- **Integrality of the reduced trace.** If `y` is integral over `ℤ`, then `2y₀` and `2y₇`
are integers. -/
theorem trd_int {y : A} (hy : IsIntegral ℤ y) :
    (∃ n : ℤ, 2 * y 0 = n) ∧ ∃ n : ℤ, 2 * y 7 = n := by
  have ht := isIntegral_add_conj hy
  rw [add_conj] at ht
  set a := 2 * y 0 with ha
  set b := 2 * y 7 with hb
  set t : A := a • (1 : A) + b • I7 with htdef
  have hq : t * t - (2 * a) • t + algebraMap ℚ A (a ^ 2 - 3 * b ^ 2) = 0 := by
    have hI : I7 * I7 = (3 : ℚ) • (1 : A) := by decide +kernel
    rw [algebraMap_A, htdef]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hI]
    module
  by_cases hb0 : b = 0
  · -- `t = a` is a rational integral element
    have hta : t = algebraMap ℚ A a := by rw [htdef, hb0, zero_smul, add_zero, algebraMap_A]
    rw [hta] at ht
    obtain ⟨n, hn⟩ := int_of_isIntegral (isIntegral_algebraMap_iff.1 ht)
    exact ⟨⟨n, hn.symm⟩, ⟨0, by simp [hb0]⟩⟩
  · have hns : t ∉ (algebraMap ℚ A).range := by
      rintro ⟨r, hr⟩
      have h7 := congrArg (fun z : A => z 7) hr
      simp only [algebraMap_A, htdef, Cl.smul_apply, Cl.add_apply] at h7
      rw [show (1 : A) 7 = 0 from rfl, show I7 7 = 1 from rfl] at h7
      apply hb0; linarith
    obtain ⟨N, hN⟩ := trace_int_of_quadratic ht hq hns
    -- `a² - 3b²` is integral, being `2a t - t²`
    have hS : IsIntegral ℤ (algebraMap ℚ A (a ^ 2 - 3 * b ^ 2)) := by
      have hmem : algebraMap ℚ A (a ^ 2 - 3 * b ^ 2) ∈ Algebra.adjoin ℤ ({t} : Set A) := by
        have e : algebraMap ℚ A (a ^ 2 - 3 * b ^ 2) = N • t - t * t := by
          rw [← Int.cast_smul_eq_zsmul ℚ, hN]
          rw [← sub_eq_zero, ← hq]; abel
        rw [e]
        have hts : t ∈ Algebra.adjoin ℤ ({t} : Set A) := Algebra.subset_adjoin rfl
        exact Subalgebra.sub_mem _ (Subalgebra.zsmul_mem _ hts N) (Subalgebra.mul_mem _ hts hts)
      exact IsIntegral.of_mem_of_fg _ (IsIntegral.fg_adjoin_singleton ht) _ hmem
    obtain ⟨S, hS'⟩ := int_of_isIntegral (isIntegral_algebraMap_iff.1 hS)
    -- `3 (2b)² = N² - 4S`
    obtain ⟨M, hM⟩ := int_of_three_sq (q := 2 * b) (n := N ^ 2 - 4 * S) (by
      push_cast; rw [hN, hS']; ring)
    obtain ⟨u, v, hu, hv⟩ := even_of_norm N M S (by
      have : ((N ^ 2 - 3 * M ^ 2 : ℤ) : ℚ) = 4 * S := by
        push_cast; rw [← hM, hN, hS']; ring
      exact_mod_cast this)
    refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · have : (N : ℚ) = 2 * u := by exact_mod_cast hu
      linarith
    · have : (M : ℚ) = 2 * v := by exact_mod_cast hv
      linarith

/-! ### Elements of orders are integral -/

theorem isIntegral_of_mem_order {L : Subring K} (hL : CliffAuto.Orders.IsOrder L) {x : K}
    (hx : x ∈ L) : IsIntegral ℤ (Φ x) := by
  have hint : IsIntegral ℤ x :=
    IsIntegral.of_mem_of_fg (subalgebraOfSubring L)
      ((Submodule.fg_iff_addSubgroup_fg _).mpr hL.1) x hx
  exact hint.map (Φ : K →+* A).toIntAlgHom

/-- `y = ∑ₖ yₖ eₖ`, coordinatewise for products. -/
theorem coords_mul_expand (y z : A) (c : Fin (2 ^ 3)) :
    Cl.coords (y * z) c = ∑ k : Fin (2 ^ 3), Cl.coords y k * Cl.coords (Cl.blade k.val * z) c := by
  conv_lhs => rw [Cl.eq_sum_blade y]
  rw [Cl.sum_smul_mul]
  change ((∑ k : Fin (2 ^ 3), Cl.coords y k • (Cl.blade k.val * z) : A)) c = _
  rw [Cl.sum_apply]
  rfl

/-- **Maximality criterion.** Let `O ⊂ K` correspond to the lattice `lat B`. Suppose that the
coordinates in the basis `B` are integer combinations (`R0`, `R7`) of the sixteen functionals
`y ↦ 2 (y B_j)₀`, `y ↦ 2 (y B_j)₇` (`F0`, `F7`). Then `O` is a maximal order. -/
theorem maximal_of_check (O : Subring K) (B D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ)
    (hBD : B * D = 1) (hDB : D * B = 1) (hO : ∀ x, x ∈ O ↔ Φ x ∈ lat B)
    (hOrd : CliffAuto.Orders.IsOrder O)
    (F0 F7 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) (R0 R7 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ)
    (hF0 : matBeq F0 (Matrix.of fun k j => 2 * Cl.coords ((Cl.blade k.val : A) * Cl.mk (B j)) 0) = true)
    (hF7 : matBeq F7 (Matrix.of fun k j => 2 * Cl.coords ((Cl.blade k.val : A) * Cl.mk (B j)) 7) = true)
    (hR : F0 * R0.map (Int.cast : ℤ → ℚ) + F7 * R7.map (Int.cast : ℤ → ℚ) = D) :
    CliffAuto.Orders.IsMaximalOrder O := by
  have hF0' := congrFun₂ (eq_of_matBeq hF0)
  have hF7' := congrFun₂ (eq_of_matBeq hF7)
  simp only [Matrix.of_apply] at hF0' hF7'
  refine ⟨hOrd, fun L hL hle => le_antisymm (fun x hx => ?_) hle⟩
  set y := Cl.coords (Φ x) with hy
  have hbj : ∀ j, Φ.symm (Cl.mk (B j)) ∈ L := fun j =>
    hle ((hO _).2 (by rw [Φ.apply_symm_apply]; exact row_mem_lat B j))
  have hint : ∀ j, IsIntegral ℤ (Φ x * Cl.mk (B j)) := fun j => by
    have := isIntegral_of_mem_order hL (L.mul_mem hx (hbj j))
    rwa [map_mul, Φ.apply_symm_apply] at this
  choose n0 hn0 using fun j => (trd_int (hint j)).1
  choose n7 hn7 using fun j => (trd_int (hint j)).2
  have hv0 : vecMul y F0 = fun j => (n0 j : ℚ) := by
    funext j
    rw [← hn0 j]
    change ∑ k, y k * F0 k j = 2 * Cl.coords (Φ x * Cl.mk (B j)) 0
    rw [coords_mul_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF0']; ring
  have hv7 : vecMul y F7 = fun j => (n7 j : ℚ) := by
    funext j
    rw [← hn7 j]
    change ∑ k, y k * F7 k j = 2 * Cl.coords (Φ x * Cl.mk (B j)) 7
    rw [coords_mul_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF7']; ring
  rw [hO, mem_lat_iff B D hBD hDB]
  intro i
  have e : vecMul (Cl.coords (Φ x)) D i =
      ((vecMul n0 R0 + vecMul n7 R7) i : ℤ) := by
    rw [← hR, vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, ← hy, hv0, hv7]
    simp [vecMul, dotProduct, Matrix.map_apply]
  rw [e]
  exact Rat.den_intCast _

/-! ### The data and the four maximality theorems -/

def F0B0 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0; -3, 0, 0, 0, -6, 0, 0, 0; 0, -3, 0, 0, 0, -6, 0, 0;
    0, 0, -3, 0, 0, 0, -6, 0; 0, 0, 0, 3, 0, 0, 0, 6]
def F7B0 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![0, 0, 0, 1, 0, 0, 0, 2; 0, 0, 1, 0, 0, 0, 2, 0; 0, -1, 0, 0, 0, -2, 0, 0;
    1, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
def R0B0 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ := 0
def R7B0 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, -1, 0, 0, 0]

def F0B1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0; 0, -3, 0, 0, -6, 0, 0, 0; -3, 0, 0, 0, 0, -6, 0, 0;
    0, 0, 0, -3, 0, 0, -6, 0; 0, 0, 3, 0, 0, 0, 0, 6]
def F7B1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![0, 0, 1, 0, 0, 0, 0, 2; 0, 0, 0, 1, 0, 0, 2, 0; -1, 0, 0, 0, 0, -2, 0, 0;
    0, 1, 0, 0, 2, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
def R0B1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, -1, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]
def R7B1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
  !![0, 0, -3, 0, 0, 0, 0, 1; 0, 0, 0, 3, 0, 0, -2, 0; 3, 0, 0, 0, 0, -1, 0, 0;
    0, 3, 0, 0, -2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]

def F0B2 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0; 0, 0, -3, 0, -6, 0, 0, 0; 0, 0, 0, -3, 0, -6, 0, 0;
    -3, 0, 0, 0, 0, 0, -6, 0; 0, 3, 0, 0, 0, 0, 0, 6]
def F7B2 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![0, 1, 0, 0, 0, 0, 0, 2; 1, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, -1, 0, -2, 0, 0;
    0, 0, 1, 0, 2, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
def R0B2 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ := 0
def R7B2 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, -1; 1, 0, 0, 0, 0, 0, -1, 0]

def F0AA : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    -1, -1, -1, -2, 0, 0, 0, 0; 0, 0, 0, 0, -3, 0, 0, 0; -3, -3, 0, 0, -3, -6, 0, 0;
    -3, 0, -3, 0, -3, 0, -6, 0; 0, 3, 3, 0, 3, 0, 0, 6]
def F7AA : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ :=
  !![0, 1, 1, 0, 1, 0, 0, 2; 1, 0, 1, 0, 1, 0, 2, 0; -1, -1, 0, 0, -1, -2, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0; 1, 1, 1, 2, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]
def R0AA : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
  !![-1, 0, -1, 1, 0, 0, 1, 0; -2, 0, -1, 2, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]
def R7AA : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ :=
  !![6, 0, 3, -6, 0, 0, -6, 1; -3, 0, -3, 3, 0, 0, 4, 0; 9, 0, 6, -9, 0, -1, -9, 0;
    -6, 0, -3, 6, 1, 0, 5, -1; -3, 0, -2, 4, 0, 0, 3, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    -7, 1, -4, 6, 0, 0, 7, -1; 0, 0, 0, 0, 0, 0, 0, 0]

/-- The matrix identity `F0 R0 + F7 R7 = D`, checked entrywise. -/
theorem matR {F0 F7 D : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ}
    {R0 R7 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℤ}
    (h : matBeq (F0 * R0.map (Int.cast : ℤ → ℚ) + F7 * R7.map (Int.cast : ℤ → ℚ)) D = true) :
    F0 * R0.map (Int.cast : ℤ → ℚ) + F7 * R7.map (Int.cast : ℤ → ℚ) = D :=
  eq_of_matBeq h

/-- `B(-1,-1,-3)₀` is a maximal order. -/
theorem B0K_maximal : CliffAuto.Orders.IsMaximalOrder B0K :=
  maximal_of_check B0K B0B B0D B0_inv.1 B0_inv.2 mem_B0K B0K_isOrder F0B0 F7B0 R0B0 R7B0
    (by decide +kernel) (by decide +kernel) (matR (by decide +kernel))

/-- `B(-1,-1,-3)₁` is a maximal order. -/
theorem B1K_maximal : CliffAuto.Orders.IsMaximalOrder B1K :=
  maximal_of_check B1K B1B B1D B1_inv.1 B1_inv.2 mem_B1K B1K_isOrder F0B1 F7B1 R0B1 R7B1
    (by decide +kernel) (by decide +kernel) (matR (by decide +kernel))

/-- `B(-1,-1,-3)₂` is a maximal order. -/
theorem B2K_maximal : CliffAuto.Orders.IsMaximalOrder B2K :=
  maximal_of_check B2K B2B B2D B2_inv.1 B2_inv.2 mem_B2K B2K_isOrder F0B2 F7B2 R0B2 R7B2
    (by decide +kernel) (by decide +kernel) (matR (by decide +kernel))

/-- `A(-1,-1,-3)` is a maximal order. -/
theorem AK_maximal : CliffAuto.Orders.IsMaximalOrder AK :=
  maximal_of_check AK AAB AAD AA_inv.1 AA_inv.2 mem_AK AK_isOrder F0AA F7AA R0AA R7AA
    (by decide +kernel) (by decide +kernel) (matR (by decide +kernel))

end CliffAuto.CasesSmall.Ex113
