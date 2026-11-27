import CliffAuto.CasesSmall.Ex579.Quat
import CliffAuto.CasesSmall.Ex579.O4
import CliffAuto.CasesSmall.CliffordSL2

/-!
# `ex:orders-not-closed` (auto tex L2295–2320), the `C₃` part

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `ex:orders-not-closed`
(L2295–2320). In `C₃ = (-1,-1/ℚ)` the Hurwitz order `𝒪₃` is closed under the standard
involutions; `α = (3j+4k)/5` has minimal polynomial `x²+1`, is conjugate to `i`, hence lies in a
maximal order `𝒪'`; `𝒪'` does not contain `α* = (3j-4k)/5`, since `α + α* = 6j/5` is not
integral. Every order is closed under `v ↦ v̄`; an order is closed under `'` iff it is closed
under `*`; so `𝒪'` is closed under neither.

## Model and conventions

* `C₃ = Clf(ℚ², x²+y²)` is `ℍ[ℚ] = ℍ[ℚ,-1,0,-1]` with `i₁ = i`, `i₂ = j`, `i₁i₂ = k` (Mathlib's
  `CliffordAlgebraQuaternion.toQuaternion`), as in `Ex579/Quat.lean`.
* The three standard involutions are the concrete coordinate maps
  `rev = *` (reversion, `k ↦ -k`; `CasesSmall.rev`), `par = '` (main/parity involution,
  `i, j ↦ -i, -j`, `k ↦ k`) and `star = ‾` (conjugation `= * ∘ '`). `toQuaternion_reverse`
  (from `CliffordSL2.lean`), `toQuaternion_involute` and Mathlib's
  `CliffordAlgebraQuaternion.toQuaternion_star` show they are Mathlib's `reverse`, `involute`
  and `star` on `CliffordAlgebra (Q (-1) (-1))` transported to `ℍ[ℚ]`.
* Orders are `CliffAuto.Orders.IsOrder`; `𝒪₃ = Ex579.Hur`, maximal by `Ex579.item2`.

## Divergences

* Skolem–Noether is replaced by an explicit witness: `u = 5 - 4j + 3k` with `u i u⁻¹ = α`.
* `𝒪'` is the explicit maximal order `u 𝒪₃ u⁻¹`. The non-membership is proved in the stronger
  form the paper's argument gives: **no** order of `C₃` contains both `α` and `α*` (nor both `α`
  and `α'`), so every maximal order containing `α` is not closed under `*` or `'`.
* "Minimal polynomial `x² + 1`" is formalized as `minpoly ℚ α = X² + 1`.
* The `C₄` sentences (`β = (3i₁ + 4i₁i₂)/5`) are `ex_orders_not_closed_C4`, in
  `K = Clf(ℚ³, x₁²+x₂²+x₃²)` (`CasesO4.O4Euclidean.K`), with `'` Mathlib's `involute`;
  "`β` is integral and hence contained in a maximal order" is formalized as `β² = -1`, and
  "no order contains both" as: no `IsOrder` subring of `K` contains `β` and `β'`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto child agent) on 2026-11-11, working for Taylor Dupuy. Statements and proofs are
AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
Responsibility for the mathematics stays with the human authors of the manuscript.
-/

namespace CliffAuto.CasesSmall.ExOrdersNotClosed

open Polynomial Quaternion CliffAuto.Orders
open CliffAuto.CasesSmall.Ex579 (Hur HZ qi qj qk quat_int isIntegral_of_mem Hur_isOrder item2)

/-! ### The standard involutions -/

/-- Reversion `*` on `ℍ[ℚ]`: `i ↦ i`, `j ↦ j`, `k = ij ↦ ji = -k`. -/
abbrev rev (x : ℍ[ℚ]) : ℍ[ℚ] := CasesSmall.rev x

/-- The main (parity) involution `'` on the quaternion model: `i ↦ -i`, `j ↦ -j`, `k ↦ k`. -/
def par {R : Type*} [CommRing R] {c₁ c₃ : R} (x : ℍ[R,c₁,0,c₃]) : ℍ[R,c₁,0,c₃] :=
  ⟨x.re, -x.imI, -x.imJ, x.imK⟩

theorem par_mul {R : Type*} [CommRing R] {c₁ c₃ : R} (x y : ℍ[R,c₁,0,c₃]) :
    par (x * y) = par x * par y := by
  ext <;> simp [par] <;> ring

theorem par_add {R : Type*} [CommRing R] {c₁ c₃ : R} (x y : ℍ[R,c₁,0,c₃]) :
    par (x + y) = par x + par y := by
  ext <;> simp [par] <;> ring

open CliffordAlgebraQuaternion in
/-- `par` is Mathlib's `CliffordAlgebra.involute` transported along `toQuaternion`. -/
theorem toQuaternion_involute {R : Type*} [CommRing R] {c₁ c₃ : R}
    (x : CliffordAlgebra (Q c₁ c₃)) :
    toQuaternion (CliffordAlgebra.involute x) = par (toQuaternion x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      ext <;> simp [par, QuaternionAlgebra.algebraMap_eq]
  | ι x => rw [CliffordAlgebra.involute_ι, map_neg]; ext <;> simp [par]
  | mul x₁ x₂ hx₁ hx₂ => rw [map_mul, map_mul, map_mul, hx₁, hx₂, par_mul]
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, hx₁, hx₂, par_add]

/-- `v* = (v')‾` and `v̄ = (v')*`. -/
theorem rev_eq_star_par (v : ℍ[ℚ]) : rev v = star (par v) := by
  ext <;> simp [par, rev, CasesSmall.rev]

/-! ### (1) `𝒪₃` is closed under the three standard involutions -/

theorem Hur_rev {x : ℍ[ℚ]} (hx : x ∈ Hur) : rev x ∈ Hur := by
  obtain ⟨m0, m1, m2, m3, rfl⟩ := hx
  exact ⟨m0, m1, m2, -m0 - m3, by ext <;> simp; ring⟩

theorem Hur_par {x : ℍ[ℚ]} (hx : x ∈ Hur) : par x ∈ Hur := by
  obtain ⟨m0, m1, m2, m3, rfl⟩ := hx
  exact ⟨m0, -m0 - m1, -m0 - m2, m3, by ext <;> simp [par] <;> ring⟩

theorem Hur_star {x : ℍ[ℚ]} (hx : x ∈ Hur) : star x ∈ Hur := by
  obtain ⟨m0, m1, m2, m3, rfl⟩ := hx
  exact ⟨m0, -m0 - m1, -m0 - m2, -m0 - m3, by ext <;> simp <;> ring⟩

/-! ### (2) `α = (3j+4k)/5`: `α² = -1`, minimal polynomial `x²+1`, conjugate to `i` -/

/-- `α = (3j + 4k)/5`. -/
def α : ℍ[ℚ] := ⟨0, 0, 3/5, 4/5⟩
/-- `α* = (3j - 4k)/5`. -/
def αs : ℍ[ℚ] := ⟨0, 0, 3/5, -4/5⟩

theorem rev_α : rev α = αs := by ext <;> norm_num [α, αs]
theorem par_α : par α = -αs := by ext <;> norm_num [α, αs, par]
theorem star_α : star α = -α := by ext <;> simp [α]

theorem α_sq : α * α = -1 := by
  ext <;> simp [α, QuaternionAlgebra.mk_mul_mk] <;> norm_num

theorem α_not_mem_range : α ∉ (algebraMap ℚ ℍ[ℚ]).range := by
  rintro ⟨r, hr⟩
  have := congrArg QuaternionAlgebra.imJ hr
  simp [α] at this
  norm_num at this

theorem minpoly_α : minpoly ℚ α = X ^ 2 + 1 := by
  have hm : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hev : aeval α (X ^ 2 + 1 : ℚ[X]) = 0 := by
    simp [sq, α_sq]
  have hint : IsIntegral ℚ α := ⟨_, hm, by rwa [← aeval_def]⟩
  have h2 : 2 ≤ (minpoly ℚ α).natDegree := (minpoly.two_le_natDegree_iff hint).mpr α_not_mem_range
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ α hev)
    (by omega)).symm

/-- The explicit Skolem–Noether witness `u = 5 - 4j + 3k`. -/
def u : ℍ[ℚ] := ⟨5, 0, -4, 3⟩

theorem u_ne_zero : u ≠ 0 := by
  intro h; have := congrArg QuaternionAlgebra.re h; simp [u] at this

theorem u_mul_i : u * qi = α * u := by
  ext <;> simp [u, qi, α, QuaternionAlgebra.mk_mul_mk] <;> norm_num

/-- `u i u⁻¹ = α`. -/
theorem conj_i : u * qi * u⁻¹ = α := by
  rw [u_mul_i, mul_assoc, mul_inv_cancel₀ u_ne_zero, mul_one]

/-! ### (3) The maximal order `𝒪' = u 𝒪₃ u⁻¹ ∋ α` -/

/-- Conjugation `y ↦ u y u⁻¹` as a `ℚ`-algebra automorphism of `ℍ[ℚ]`. -/
noncomputable def conjU : ℍ[ℚ] ≃ₐ[ℚ] ℍ[ℚ] where
  toFun y := u * y * u⁻¹
  invFun y := u⁻¹ * y * u
  left_inv y := by
    simp only [mul_assoc, inv_mul_cancel₀ u_ne_zero, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ u_ne_zero, one_mul]
  right_inv y := by
    simp only [mul_assoc, mul_inv_cancel₀ u_ne_zero, mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ u_ne_zero, one_mul]
  map_mul' a b := by
    simp only [mul_assoc]; rw [← mul_assoc u⁻¹, inv_mul_cancel₀ u_ne_zero, one_mul]
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes, mul_assoc, mul_inv_cancel₀ u_ne_zero, mul_one]

/-- The image of an order under a `ℚ`-algebra automorphism is an order. -/
theorem isOrder_map (e : ℍ[ℚ] ≃ₐ[ℚ] ℍ[ℚ]) {O : Subring ℍ[ℚ]} (hO : IsOrder O) :
    IsOrder (O.map (e : ℍ[ℚ] →+* ℍ[ℚ])) := by
  obtain ⟨hfg, hgen⟩ := hO
  refine ⟨?_, ?_⟩
  · rw [show (O.map (e : ℍ[ℚ] →+* ℍ[ℚ])).toAddSubgroup =
        O.toAddSubgroup.map (e : ℍ[ℚ] →+* ℍ[ℚ]).toAddMonoidHom from
        AddSubgroup.ext fun _ => Iff.rfl]
    have := hfg
    infer_instance
  · have h : ((O.map (e : ℍ[ℚ] →+* ℍ[ℚ])) : Set ℍ[ℚ]) = (e : ℍ[ℚ] →ₐ[ℚ] ℍ[ℚ]) '' O := by
      ext y; simp
    rw [h, ← AlgHom.map_adjoin, hgen]
    exact eq_top_iff.2 fun y _ => ⟨e.symm y, trivial, by simp⟩

/-- The image of a maximal order under a `ℚ`-algebra automorphism is a maximal order. -/
theorem isMaximalOrder_map (e : ℍ[ℚ] ≃ₐ[ℚ] ℍ[ℚ]) {O : Subring ℍ[ℚ]} (hO : IsMaximalOrder O) :
    IsMaximalOrder (O.map (e : ℍ[ℚ] →+* ℍ[ℚ])) := by
  refine ⟨isOrder_map e hO.1, fun O' hO' hle => ?_⟩
  have hback : (O'.map (e.symm : ℍ[ℚ] →+* ℍ[ℚ])).map (e : ℍ[ℚ] →+* ℍ[ℚ]) = O' := by
    ext y; simp
  have hle' : O ≤ O'.map (e.symm : ℍ[ℚ] →+* ℍ[ℚ]) := by
    intro x hx
    exact ⟨e x, hle ⟨x, hx, rfl⟩, by simp⟩
  rw [← hback, hO.2 _ (isOrder_map e.symm hO') hle']

/-- `𝒪' = u 𝒪₃ u⁻¹`. -/
noncomputable def O' : Subring ℍ[ℚ] := Hur.map (conjU : ℍ[ℚ] →+* ℍ[ℚ])

theorem O'_isMaximalOrder : IsMaximalOrder O' := isMaximalOrder_map conjU item2.2.2.1

theorem qi_mem_Hur : qi ∈ Hur := ⟨0, 1, 0, 0, by ext <;> simp [qi]⟩

theorem α_mem_O' : α ∈ O' := ⟨qi, qi_mem_Hur, conj_i⟩

/-! ### (4) No order contains both `α` and `α*` -/

/-- `α + α* = 6j/5` is not integral over `ℤ` (its reduced norm is `36/25`). -/
theorem not_isIntegral_sum : ¬ IsIntegral ℤ (α + αs) := by
  intro h
  obtain ⟨-, ⟨z, hz⟩⟩ := quat_int _ h
  rw [Quaternion.normSq_def'] at hz
  simp [α, αs] at hz
  norm_num at hz
  have h1 : ((25 * z : ℤ) : ℚ) = 36 := by push_cast; rw [hz]; norm_num
  have h2 : (25 * z : ℤ) = 36 := by exact_mod_cast h1
  omega

/-- No order of `C₃` contains both `α` and `α* = (3j - 4k)/5`. -/
theorem not_mem_both (O : Subring ℍ[ℚ]) (hO : IsOrder O) (hα : α ∈ O) : αs ∉ O :=
  fun hs => not_isIntegral_sum (isIntegral_of_mem hO (O.add_mem hα hs))

/-! ### The final paragraph: `‾` always, `'` iff `*` -/

/-- Every order of `C₃` is closed under conjugation `v ↦ v̄` (`v̄ = trd(v) - v`, `trd(v) ∈ ℤ`). -/
theorem order_star_closed (O : Subring ℍ[ℚ]) (hO : IsOrder O) {v : ℍ[ℚ]} (hv : v ∈ O) :
    star v ∈ O := by
  obtain ⟨⟨t, ht⟩, -⟩ := quat_int v (isIntegral_of_mem hO hv)
  have e : star v = (t : ℍ[ℚ]) - v := by
    rw [Quaternion.star_eq_two_re_sub]
    congr 1
    rw [show ((t : ℍ[ℚ])) = ((t : ℚ) : ℍ[ℚ]) by norm_cast, ht]
    ext <;> simp
  rw [e]
  exact O.sub_mem (intCast_mem O t) hv

/-- An order of `C₃` is closed under `'` iff it is closed under `*` (as `v* = (v')‾`). -/
theorem par_closed_iff_rev_closed (O : Subring ℍ[ℚ]) (hO : IsOrder O) :
    (∀ v ∈ O, par v ∈ O) ↔ (∀ v ∈ O, rev v ∈ O) := by
  have hpp : ∀ v : ℍ[ℚ], par (star (rev v)) = v := fun v => by
    ext <;> simp [par, CasesSmall.rev]
  constructor
  · intro h v hv
    rw [rev_eq_star_par]; exact order_star_closed O hO (h v hv)
  · intro h v hv
    have : par v = star (rev v) := by ext <;> simp [par, CasesSmall.rev]
    rw [this]; exact order_star_closed O hO (h v hv)

/-- **`ex:orders-not-closed`** (auto tex L2295–2320, `C₃` part). In `C₃ = ℍ[ℚ]`:
1. the Hurwitz order `𝒪₃` is closed under reversion `*`, the parity involution `'` and
   conjugation `‾`;
2. `α = (3j+4k)/5` satisfies `α² = -1`, has minimal polynomial `x² + 1`, and `u i u⁻¹ = α` for the
   explicit `u = 5 - 4j + 3k ≠ 0` (Skolem–Noether witness; divergence: explicit);
3. `𝒪' = u 𝒪₃ u⁻¹` is a maximal order containing `α`;
4. no order contains both `α` and `α* = (3j-4k)/5`; in particular `α* ∉ 𝒪'`, and every maximal
   order containing `α` is closed neither under `*` nor under `'` (`α' = -α*`);
5. every order is closed under `‾`, and an order is closed under `'` iff it is closed under `*`.
-/
theorem ex_orders_not_closed :
    (∀ x ∈ Hur, rev x ∈ Hur ∧ par x ∈ Hur ∧ star x ∈ Hur) ∧
    (α * α = -1 ∧ minpoly ℚ α = X ^ 2 + 1 ∧ u ≠ 0 ∧ u * qi * u⁻¹ = α) ∧
    (IsMaximalOrder O' ∧ α ∈ O') ∧
    (rev α = αs ∧ (∀ O : Subring ℍ[ℚ], IsOrder O → α ∈ O → αs ∉ O) ∧ αs ∉ O' ∧
      ∀ O : Subring ℍ[ℚ], IsMaximalOrder O → α ∈ O →
        rev α ∉ O ∧ par α ∉ O) ∧
    (∀ O : Subring ℍ[ℚ], IsOrder O → (∀ v ∈ O, star v ∈ O) ∧
      ((∀ v ∈ O, par v ∈ O) ↔ (∀ v ∈ O, rev v ∈ O))) := by
  refine ⟨fun x hx => ⟨Hur_rev hx, Hur_par hx, Hur_star hx⟩,
    ⟨α_sq, minpoly_α, u_ne_zero, conj_i⟩, ⟨O'_isMaximalOrder, α_mem_O'⟩,
    ⟨rev_α, not_mem_both, not_mem_both O' O'_isMaximalOrder.1 α_mem_O', fun O hO hα => ?_⟩,
    fun O hO => ⟨fun v hv => order_star_closed O hO hv, par_closed_iff_rev_closed O hO⟩⟩
  refine ⟨rev_α ▸ not_mem_both O hO.1 hα, fun h => not_mem_both O hO.1 hα ?_⟩
  rw [par_α] at h
  simpa using O.neg_mem h

/-! ### The `C₄` sentences: `β = (3i₁ + 4i₁i₂)/5` -/

section C4

open CliffAuto.CasesO4.O4Euclidean (K e)
open CliffAuto.CasesSmall.Ex579 (πP πM πP_e0 πP_e1 πM_e0 πM_e1 Pi2 Pi2_injective integral_map)

/-- `β = (3i₁ + 4i₁i₂)/5 ∈ C₄`. -/
noncomputable def β : K := (1 / 5 : ℚ) • ((3 : ℚ) • e 0 + (4 : ℚ) • (e 0 * e 1))

/-- `β' = (-3i₁ + 4i₁i₂)/5`. -/
noncomputable def β' : K := (1 / 5 : ℚ) • ((-3 : ℚ) • e 0 + (4 : ℚ) • (e 0 * e 1))

theorem involute_e (j : Fin 3) : CliffordAlgebra.involute (e j) = -e j :=
  CliffordAlgebra.involute_ι _

theorem involute_β : CliffordAlgebra.involute β = β' := by
  simp only [β, β', map_smul, map_add, map_mul, involute_e, neg_mul_neg, smul_neg, neg_smul]

theorem πP_β : πP β = ⟨0, 3/5, 0, 4/5⟩ := by
  simp only [β, map_smul, map_add, map_mul, πP_e0, πP_e1]
  ext <;> simp [qi, qj] <;> norm_num

theorem πM_β : πM β = ⟨0, 3/5, 0, 4/5⟩ := by
  simp only [β, map_smul, map_add, map_mul, πM_e0, πM_e1]
  ext <;> simp [qi, qj] <;> norm_num

theorem πM_β' : πM β' = ⟨0, -3/5, 0, 4/5⟩ := by
  simp only [β', map_smul, map_add, map_mul, πM_e0, πM_e1]
  ext <;> simp [qi, qj] <;> norm_num

theorem β_sq : β * β = -1 := by
  apply Pi2_injective
  have h : ((⟨0, 3/5, 0, 4/5⟩ : ℍ[ℚ]) * ⟨0, 3/5, 0, 4/5⟩) = -1 := by
    ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> norm_num
  refine Prod.ext ?_ ?_
  · change πP (β * β) = πP (-1)
    rw [map_mul, πP_β, h, map_neg, map_one]
  · change πM (β * β) = πM (-1)
    rw [map_mul, πM_β, h, map_neg, map_one]

/-- No order of `C₄` contains both `β` and `β'` (`β + β' = 8 i₁i₂/5` is not integral). -/
theorem not_mem_both_C4 (O : Subring K) (hO : IsOrder O) (hβ : β ∈ O) : β' ∉ O := by
  intro hs
  have hint := integral_map πM (isIntegral_of_mem hO (O.add_mem hβ hs))
  rw [map_add, πM_β, πM_β'] at hint
  obtain ⟨-, ⟨z, hz⟩⟩ := quat_int _ hint
  rw [Quaternion.normSq_def'] at hz
  simp at hz
  norm_num at hz
  have h1 : ((25 * z : ℤ) : ℚ) = 64 := by push_cast; rw [hz]; norm_num
  have h2 : (25 * z : ℤ) = 64 := by exact_mod_cast h1
  omega

/-- **`ex:orders-not-closed`, `C₄` sentences** (auto tex L2316–2319): `β = (3i₁ + 4i₁i₂)/5`
satisfies `β² = -1`, `β' = (-3i₁ + 4i₁i₂)/5`, and no order of `C₄` contains both `β` and `β'`. -/
theorem ex_orders_not_closed_C4 :
    β * β = -1 ∧ CliffordAlgebra.involute β = β' ∧
      ∀ O : Subring K, IsOrder O → β ∈ O → CliffordAlgebra.involute β ∉ O :=
  ⟨β_sq, involute_β, fun O hO hβ => involute_β ▸ not_mem_both_C4 O hO hβ⟩

end C4


end CliffAuto.CasesSmall.ExOrdersNotClosed
