import CliffAuto.Cusps.Completable
import CliffAuto.Domains.Stabilizer
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Inverse

/-!
# `thm:finitely-many-cusp-classes`: cusps and the cuspidal class set

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`thm:finitely-many-cusp-classes` (L4891-4903), with `def:cuspidal-class-set` (L4847-4850),
`def:completable-cusp` (L4855-4858), the left ideal class set `Cl(O)` (L4801-4805), `χ_x`, `L_x`,
`L^∨` (L4843-4845) and `lem:completable` (L4861-4869, `CliffAuto.Cusps.Completable`).

Main declarations: `thm_finitely_many_cusp_classes` (items (1), (2) and the first sentence of
(3)) and `thm_finitely_many_cusp_classes_n2` (the second sentence of (3)).

## Proof

Item (1) is `lem:completable` (3). For the converse in (2) the printed proof forms
`σ = B' A⁻¹` and uses `σ ∈ SL_2(K)` from the group law of `SL_2(K)`. The workspace has the
group law only for `def:gl2` (`lem_gl_is_group`), not for the description `InSL2`
(`eqn:simple-defn`) used by `lem:completable`, so it is proved here for `InSL2 q ⊤`:
the columns of `g ∈ SL_2(K)` are `χ_p u`, `χ_{p'} u'` with `u, u' ∈ K^×` (`cols`, from
`lem:completable` (3)); a matrix of this shape with `Δ = 1` and `dc^* ∈ Vec` is in `SL_2(K)`
(`of_cols`); hence `SL_2(K)` is stable under left multiplication by `τ_v`, `S` and
`diag(c, c^{*-1})` (`tau_mul_mem`, `Smat_mul_mem`, `Dmat_mul_mem`), every element is a product
of these (`bruhat`), and `SL_2(K)` is closed under products and the Clifford adjugate
(`mul_mem_SL2`, `adj_mem_SL2`). The Möbius action is then compatible with products
(`moeb_mul`), so `Γ`-equivalence is an equivalence relation (`gammaRel_equivalence`).
The entries of `σ` are shown to lie in `O` as in the printed proof
(`gammaRel_of_cliffEquiv`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Cusps

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Domains

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-! ### Elementary matrices -/

/-- `S = (0 -1; 1 0)`. -/
def Smat : M₂ := !![0, -1; 1, 0]

/-- `diag(c, c^{*-1})`, with `c^{*-1} = (c⁻¹)^*`. -/
noncomputable def Dmat (c : Clf q) : M₂ := !![c, 0; 0, transpose q (Ring.inverse c)]

theorem chi_mem_Vec {p : Option (Clf q)} (hp : IsCusp q p) (i : Fin 2) : chi q p i ∈ Vec q := by
  cases p with
  | none => fin_cases i <;> simp [chi, one_mem_Vec, zero_mem]
  | some x => fin_cases i <;> simp [chi, one_mem_Vec]; exact hp

theorem tau_mul_apply (v : Clf q) (h : M₂) :
    tau q v * h = !![h 0 0 + v * h 1 0, h 0 1 + v * h 1 1; h 1 0, h 1 1] := by
  rw [Matrix.eta_fin_two h]
  simp [tau]

theorem Smat_mul_apply (h : M₂) : Smat q * h = !![-h 1 0, -h 1 1; h 0 0, h 0 1] := by
  rw [Matrix.eta_fin_two h]
  simp [Smat]

theorem Dmat_mul_apply (c : Clf q) (h : M₂) :
    Dmat q c * h = !![c * h 0 0, c * h 0 1;
      transpose q (Ring.inverse c) * h 1 0, transpose q (Ring.inverse c) * h 1 1] := by
  rw [Matrix.eta_fin_two h]
  simp [Dmat]

theorem transpose_eq_of_vec {v : Clf q} (hv : v ∈ Vec q) : transpose q v = v :=
  transpose_vec q hv

/-! ### `SL_2(K)`: columns and closure under the elementary matrices -/

section SL2

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]

/-- The columns of `g ∈ SL_2(K)` are `χ_p u`, `χ_{p'} u'` with `u, u' ∈ K^×`. -/
theorem cols (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {g : M₂} (hg : InSL2 q ⊤ g) :
    (∃ p, IsCusp q p ∧ ∃ u ∈ cliffordGroup q, g 0 0 = chi q p 0 * u ∧ g 1 0 = chi q p 1 * u) ∧
    (∃ p, IsCusp q p ∧ ∃ u ∈ cliffordGroup q, g 0 1 = chi q p 0 * u ∧ g 1 1 = chi q p 1 * u) := by
  constructor
  · obtain ⟨hp, u, hu, E0, E1⟩ := cocycle_exists q hU hg none trivial
    refine ⟨_, hp, u, hu, ?_, ?_⟩
    · simpa [chi] using E0
    · simpa [chi] using E1
  · obtain ⟨hp, u, hu, E0, E1⟩ := cocycle_exists q hU hg (some 0) (zero_mem _)
    refine ⟨_, hp, u, hu, ?_, ?_⟩
    · simpa [chi] using E0
    · simpa [chi] using E1

/-- A matrix whose columns are `χ_p u`, `χ_{p'} u'` (`u, u' ∈ K^×`), with `Δ = 1` and
`d c^* ∈ Vec`, lies in `SL_2(K)`. -/
theorem of_cols {g : M₂} {p p' : Option (Clf q)} (hp : IsCusp q p) (hp' : IsCusp q p')
    {u u' : Clf q} (hu : u ∈ cliffordGroup q) (hu' : u' ∈ cliffordGroup q)
    (h00 : g 0 0 = chi q p 0 * u) (h10 : g 1 0 = chi q p 1 * u)
    (h01 : g 0 1 = chi q p' 0 * u') (h11 : g 1 1 = chi q p' 1 * u')
    (hΔ : pseudodet q g = 1) (hdc : g 1 1 * transpose q (g 1 0) ∈ Vec q) :
    InSL2 q ⊤ g := by
  refine ⟨fun _ _ => Subring.mem_top _, fun i j => ?_, hΔ, ?_, hdc⟩
  · fin_cases i <;> fin_cases j
    · change g 0 0 ∈ _; rw [h00]
      exact mul_mem (vec_mem_monoid q (chi_mem_Vec q hp 0)) (group_mem_monoid q hu)
    · change g 0 1 ∈ _; rw [h01]
      exact mul_mem (vec_mem_monoid q (chi_mem_Vec q hp' 0)) (group_mem_monoid q hu')
    · change g 1 0 ∈ _; rw [h10]
      exact mul_mem (vec_mem_monoid q (chi_mem_Vec q hp 1)) (group_mem_monoid q hu)
    · change g 1 1 ∈ _; rw [h11]
      exact mul_mem (vec_mem_monoid q (chi_mem_Vec q hp' 1)) (group_mem_monoid q hu')
  · have hΔ' : g 0 0 * transpose q (g 1 1) - g 0 1 * transpose q (g 1 0) = 1 := hΔ
    cases p with
    | none =>
      cases p' with
      | none =>
        exfalso
        simp only [chi, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul] at h10 h11
        rw [h10, h11] at hΔ'
        simp at hΔ'
      | some w' =>
        change w' ∈ Vec q at hp'
        simp only [chi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zero_mul] at h00 h10 h01 h11
        rw [h00, h10, h11, map_zero, mul_zero, sub_zero] at hΔ'
        rw [h00, h01, transpose_mul, transpose_vec q hp', ← mul_assoc, hΔ', one_mul]
        exact hp'
    | some w =>
      change w ∈ Vec q at hp
      cases p' with
      | none =>
        simp only [chi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zero_mul] at h00 h10 h01 h11
        rw [h00, h10, h01, h11, map_zero, mul_zero, zero_sub] at hΔ'
        have e : u * transpose q u' = -1 := by
          have := congrArg (transpose q) hΔ'
          rw [map_neg, transpose_mul, transpose_transpose, transpose_one] at this
          rw [← this, neg_neg]
        rw [h00, h01, mul_assoc, e, mul_neg, mul_one]
        exact neg_mem hp
      | some w' =>
        change w' ∈ Vec q at hp'
        simp only [chi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul] at h00 h10 h01 h11
        rw [h11, h10] at hdc
        have hm : u * transpose q u' = u' * transpose q u := by
          have := transpose_vec q hdc
          rwa [transpose_mul, transpose_transpose] at this
        have hmV : u * transpose q u' ∈ Vec q := by rw [hm]; exact hdc
        rw [h00, h10, h01, h11] at hΔ'
        have h1 : (w - w') * (u * transpose q u') = 1 := by
          rw [← hΔ', sub_mul]
          conv_lhs => arg 2; rw [hm]
          simp only [mul_assoc]
        have h2 : (u * transpose q u') * (w - w') = 1 := mul_eq_one_symm_of_finite (R := F) h1
        rw [h00, h01, transpose_mul, transpose_vec q hp', ← mul_assoc, mul_assoc w u]
        have e : w * (u * transpose q u') * w' = w * (u * transpose q u') * w -
            w * ((u * transpose q u') * (w - w')) := by noncomm_ring
        rw [e, h2, mul_one]
        exact sub_mem (vec_mul_mul_vec q hp hmV) hp

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem pseudodet_transpose {g : M₂} (hΔ : pseudodet q g = 1) :
    g 1 1 * transpose q (g 0 0) - g 1 0 * transpose q (g 0 1) = 1 := by
  have := congrArg (transpose q) hΔ
  rwa [pseudodet, map_sub, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, transpose_one] at this

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem swap_vec {a b : Clf q} (h : a * transpose q b ∈ Vec q) :
    b * transpose q a ∈ Vec q ∧ b * transpose q a = a * transpose q b := by
  have e : transpose q (a * transpose q b) = b * transpose q a := by
    rw [transpose_mul, transpose_transpose]
  refine ⟨e ▸ transpose_mem_Vec q h, ?_⟩
  rw [← e, transpose_vec q h]

/-- `SL_2(K)` is closed under left multiplication by `τ_v`, `v ∈ Vec(K)`. -/
theorem tau_mul_mem (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {h : M₂}
    (hh : InSL2 q ⊤ h) {v : Clf q} (hv : v ∈ Vec q) : InSL2 q ⊤ (tau q v * h) := by
  obtain ⟨⟨p, hp, u, hu, h00, h10⟩, ⟨p', hp', u', hu', h01, h11⟩⟩ := cols q hU hh
  have hΔ := hh.2.2.1
  have hdc := hh.2.2.2.2
  have shift : ∀ (r : Option (Clf q)) (z : Clf q), IsCusp q r →
      IsCusp q (r.map (· + v)) ∧ chi q r 0 * z + v * (chi q r 1 * z) = chi q (r.map (· + v)) 0 * z ∧
      chi q r 1 * z = chi q (r.map (· + v)) 1 * z := by
    intro r z hr
    cases r with
    | none => exact ⟨trivial, by simp [chi], by simp [chi]⟩
    | some w =>
      refine ⟨add_mem hr hv, ?_, by simp [chi]⟩
      simp [chi, add_mul]
  obtain ⟨hs, e0, e1⟩ := shift p u hp
  obtain ⟨hs', e0', e1'⟩ := shift p' u' hp'
  rw [tau_mul_apply]
  refine of_cols q hs hs' hu hu' ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [h00, h10, e0]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [h10, e1]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [h01, h11, e0']
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [h11, e1']
  · have hcd := (swap_vec q hdc).2
    simp only [pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have hΔ' : h 0 0 * transpose q (h 1 1) - h 0 1 * transpose q (h 1 0) = 1 := hΔ
    calc (h 0 0 + v * h 1 0) * transpose q (h 1 1) - (h 0 1 + v * h 1 1) * transpose q (h 1 0)
        = (h 0 0 * transpose q (h 1 1) - h 0 1 * transpose q (h 1 0)) +
          v * (h 1 0 * transpose q (h 1 1) - h 1 1 * transpose q (h 1 0)) := by noncomm_ring
      _ = 1 := by rw [hΔ', hcd, sub_self, mul_zero, add_zero]
  · simpa using hdc

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
/-- `SL_2(K)` is closed under left multiplication by `S`. -/
theorem Smat_mul_mem {h : M₂} (hh : InSL2 q ⊤ h) : InSL2 q ⊤ (Smat q * h) := by
  obtain ⟨-, hm, hΔ, hab, hdc⟩ := hh
  rw [Smat_mul_apply]
  refine ⟨fun _ _ => Subring.mem_top _, fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [neg_mem_monoid, hm]
  · simp only [pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    have := pseudodet_transpose q hΔ
    rw [← this]; noncomm_ring
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_neg, neg_mul_neg]
    exact (swap_vec q hdc).1
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact (swap_vec q hab).1

theorem transpose_inverse_mem_monoid {c : Clf q} (hc : c ∈ cliffordGroup q) :
    transpose q (Ring.inverse c) ∈ cliffordMonoid q :=
  transpose_mem_monoid q (inverse_mem_monoid q (group_mem_monoid q hc) (group_isUnit q hc))
    (group_isUnit q hc).ringInverse

/-- `SL_2(K)` is closed under left multiplication by `diag(c, c^{*-1})`, `c ∈ K^×`. -/
theorem Dmat_mul_mem {h : M₂} (hh : InSL2 q ⊤ h) {c : Clf q} (hc : c ∈ cliffordGroup q) :
    InSL2 q ⊤ (Dmat q c * h) := by
  obtain ⟨-, hm, hΔ, hab, hdc⟩ := hh
  have hcm := group_mem_monoid q hc
  have hcu := group_isUnit q hc
  have hc' := transpose_inverse_mem_monoid q hc
  rw [Dmat_mul_apply]
  refine ⟨fun _ _ => Subring.mem_top _, fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact mul_mem hcm (hm 0 0)
    · exact mul_mem hcm (hm 0 1)
    · exact mul_mem hc' (hm 1 0)
    · exact mul_mem hc' (hm 1 1)
  · simp only [pseudodet, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, transpose_mul,
      transpose_transpose]
    have hΔ' : h 0 0 * transpose q (h 1 1) - h 0 1 * transpose q (h 1 0) = 1 := hΔ
    calc c * h 0 0 * (transpose q (h 1 1) * Ring.inverse c) -
          c * h 0 1 * (transpose q (h 1 0) * Ring.inverse c)
        = c * (h 0 0 * transpose q (h 1 1) - h 0 1 * transpose q (h 1 0)) * Ring.inverse c := by
          noncomm_ring
      _ = 1 := by rw [hΔ', mul_one, Ring.mul_inverse_cancel c hcu]
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, transpose_mul]
    have := hcm.2 _ hab
    simpa only [mul_assoc] using this
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, transpose_mul]
    have := hc'.2 _ hdc
    simpa only [mul_assoc] using this

/-- Bruhat decomposition: for `g ∈ SL_2(K)` with `c ≠ 0`, `g = τ_{ac⁻¹} S diag(c, c^{*-1}) τ_{c⁻¹d}`;
with `c = 0`, `g = diag(a, a^{*-1}) τ_{a⁻¹b}`. -/
theorem bruhat (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {g : M₂} (hg : InSL2 q ⊤ g) :
    (g 1 0 ≠ 0 ∧ g 1 0 ∈ cliffordGroup q ∧ g 0 0 * Ring.inverse (g 1 0) ∈ Vec q ∧
      Ring.inverse (g 1 0) * g 1 1 ∈ Vec q ∧
      g = tau q (g 0 0 * Ring.inverse (g 1 0)) *
        (Smat q * (Dmat q (g 1 0) * tau q (Ring.inverse (g 1 0) * g 1 1)))) ∨
    (g 1 0 = 0 ∧ g 0 0 ∈ cliffordGroup q ∧ Ring.inverse (g 0 0) * g 0 1 ∈ Vec q ∧
      g = Dmat q (g 0 0) * tau q (Ring.inverse (g 0 0) * g 0 1)) := by
  by_cases hc : g 1 0 = 0
  · right
    obtain ⟨-, hm, hΔ, hab, -⟩ := hg
    have had : g 0 0 * transpose q (g 1 1) = 1 := by
      simpa [pseudodet, hc] using hΔ
    have hda : transpose q (g 1 1) * g 0 0 = 1 := mul_eq_one_symm_of_finite (R := F) had
    have hau : IsUnit (g 0 0) := ⟨⟨_, _, had, hda⟩, rfl⟩
    have hinv : Ring.inverse (g 0 0) = transpose q (g 1 1) := inverse_eq_of_mul_eq_one q hau had
    have hai := inverse_mem_monoid q (hm 0 0) hau
    refine ⟨hc, mem_group q (hm 0 0) hau, ?_, ?_⟩
    · have e : Ring.inverse (g 0 0) * g 0 1 = Ring.inverse (g 0 0) *
          (g 0 1 * transpose q (g 0 0)) * transpose q (Ring.inverse (g 0 0)) := by
        rw [mul_assoc, mul_assoc, ← transpose_mul, Ring.inverse_mul_cancel _ hau, transpose_one,
          mul_one]
      rw [e]
      exact hai.2 _ (swap_vec q hab).1
    · rw [Dmat_mul_apply, hinv, transpose_transpose]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tau, hc, ← mul_assoc, had]
  · left
    obtain ⟨hcu, hw, h2, hac⟩ := c_ne_zero_facts q hU hg hc
    refine ⟨hc, mem_group q (hg.2.1 1 0) hcu, hac, hw, ?_⟩
    rw [Dmat_mul_apply, Smat_mul_apply, tau_mul_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tau]
    · rw [mul_assoc, Ring.inverse_mul_cancel _ hcu, mul_one]
    · rw [← mul_assoc (g 1 0), Ring.mul_inverse_cancel _ hcu, one_mul, ← h2]
      abel
    · rw [← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]

/-- `SL_2(K)` is closed under products. -/
theorem mul_mem_SL2 (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {g h : M₂}
    (hg : InSL2 q ⊤ g) (hh : InSL2 q ⊤ h) : InSL2 q ⊤ (g * h) := by
  rcases bruhat q hU hg with ⟨-, hcg, hw, hz, e⟩ | ⟨-, hag, hz, e⟩
  · rw [e]
    simp only [mul_assoc]
    exact tau_mul_mem q hU (Smat_mul_mem q (Dmat_mul_mem q (tau_mul_mem q hU hh hz) hcg)) hw
  · rw [e, mul_assoc]
    exact Dmat_mul_mem q (tau_mul_mem q hU hh hz) hag

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem tau_neg_mul (w : Clf q) (X : M₂) : tau q (-w) * (tau q w * X) = X := by
  rw [← mul_assoc, tau_mul_tau, neg_add_cancel, tau_zero, one_mul]

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem tau_neg_mul_self (w : Clf q) : tau q (-w) * tau q w = 1 := by
  rw [tau_mul_tau, neg_add_cancel, tau_zero]

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem Dmat_inv_mul {c : Clf q} (hc : IsUnit c) (X : M₂) :
    Dmat q (Ring.inverse c) * (Dmat q c * X) = X := by
  have hi : Ring.inverse (Ring.inverse c) = c :=
    inverse_eq_of_mul_eq_one q hc.ringInverse (Ring.inverse_mul_cancel c hc)
  have e : Dmat q (Ring.inverse c) * Dmat q c = 1 := by
    rw [Dmat_mul_apply, hi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dmat, Ring.inverse_mul_cancel c hc]
    rw [← transpose_mul, Ring.inverse_mul_cancel c hc, transpose_one]
  rw [← mul_assoc, e, one_mul]

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem Smat_inv_mul (X : M₂) : Smat q * (Dmat q (-1) * (Smat q * X)) = X := by
  have hi : Ring.inverse (-1 : Clf q) = -1 := inverse_eq_of_mul_eq_one q isUnit_one.neg (by simp)
  have e : Smat q * (Dmat q (-1) * Smat q) = 1 := by
    rw [Dmat_mul_apply, Smat_mul_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Smat, hi]
  rw [← mul_assoc (Dmat q (-1)), ← mul_assoc, e, one_mul]

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem neg_one_mem_group : (-1 : Clf q) ∈ cliffordGroup q :=
  mem_group q (neg_mem_monoid q (one_mem _)) isUnit_one.neg

theorem inverse_mem_group {c : Clf q} (hc : c ∈ cliffordGroup q) :
    Ring.inverse c ∈ cliffordGroup q :=
  mem_group q (inverse_mem_monoid q (group_mem_monoid q hc) (group_isUnit q hc))
    (group_isUnit q hc).ringInverse

/-- The Clifford adjugate of `g ∈ SL_2(K)` lies in `SL_2(K)`. -/
theorem adj_mem_SL2 (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {g : M₂}
    (hg : InSL2 q ⊤ g) : InSL2 q ⊤ (cliffordAdj q g) := by
  have hone := one_mem_SL2 q ⊤
  have key : ∀ P : M₂, InSL2 q ⊤ P → P * g = 1 → InSL2 q ⊤ (cliffordAdj q g) := by
    intro P hP hPg
    have : P = cliffordAdj q g := by
      calc P = P * (g * cliffordAdj q g) := by rw [sl2_mul_adj q hg, mul_one]
        _ = cliffordAdj q g := by rw [← mul_assoc, hPg, one_mul]
    exact this ▸ hP
  rcases bruhat q hU hg with ⟨-, hcg, hw, hz, e⟩ | ⟨-, hag, hz, e⟩
  · set c := g 1 0
    set w := g 0 0 * Ring.inverse c
    set z := Ring.inverse c * g 1 1
    refine key (tau q (-z) * (Dmat q (Ring.inverse c) * (Smat q * (Dmat q (-1) *
      (tau q (-w) * 1))))) ?_ ?_
    · exact tau_mul_mem q hU (Dmat_mul_mem q (Smat_mul_mem q (Dmat_mul_mem q
        (tau_mul_mem q hU hone (neg_mem hw)) (neg_one_mem_group q))) (inverse_mem_group q hcg))
        (neg_mem hz)
    · rw [e]
      simp only [mul_one, mul_assoc, tau_neg_mul, Smat_inv_mul, Dmat_inv_mul q (group_isUnit q hcg),
        tau_neg_mul_self]
  · set a := g 0 0
    set z := Ring.inverse a * g 0 1
    refine key (tau q (-z) * (Dmat q (Ring.inverse a) * 1)) ?_ ?_
    · exact tau_mul_mem q hU (Dmat_mul_mem q hone (inverse_mem_group q hag)) (neg_mem hz)
    · rw [e]
      simp only [mul_one, mul_assoc, Dmat_inv_mul q (group_isUnit q hag), tau_neg_mul_self]

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem InSL2_iff (O : Subring (Clf q)) (g : M₂) :
    InSL2 q O g ↔ (∀ i j, g i j ∈ O) ∧ InSL2 q ⊤ g :=
  ⟨fun h => ⟨h.1, fun _ _ => Subring.mem_top _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem mulVec_mul_right (γ : M₂) (v : Fin 2 → Clf q) (u : Clf q) :
    γ.mulVec (fun i => v i * u) = fun i => γ.mulVec v i * u := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, add_mul]

/-- If `γ χ_x = χ_y c` with `c` a unit, then `γ x = y`. -/
theorem moeb_eq_of_mulVec (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {γ : M₂}
    (hγ : InSL2 q ⊤ γ) {x y : Option (Clf q)} (hx : IsCusp q x) {c : Clf q} (hc : IsUnit c)
    (h : γ.mulVec (chi q x) = fun i => chi q y i * c) : moeb q γ x = y := by
  obtain ⟨-, u, hu, E0, E1⟩ := cocycle_exists q hU hγ x hx
  obtain ⟨F0, F1⟩ := (mulVec_eq_iff q _ _ _ _).1 h
  rw [F0] at E0
  rw [F1] at E1
  have huu := group_isUnit q hu
  generalize moeb q γ x = z at E0 E1 ⊢
  cases z with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      simp [chi] at E1
      exact absurd E1 hc.ne_zero
  | some z =>
    cases y with
    | none =>
      simp [chi] at E1
      exact absurd E1.symm huu.ne_zero
    | some y =>
      simp only [chi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul] at E0 E1
      rw [E1] at E0
      exact congrArg some (huu.mul_left_inj.1 E0).symm

omit [Module.Finite F (Clf q)] in
theorem moeb_one (x : Option (Clf q)) : moeb q 1 x = x := by
  cases x <;> simp [moeb]

/-- `(g h) x = g (h x)`. -/
theorem moeb_mul (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {g h : M₂}
    (hg : InSL2 q ⊤ g) (hh : InSL2 q ⊤ h) {x : Option (Clf q)} (hx : IsCusp q x) :
    moeb q (g * h) x = moeb q g (moeb q h x) := by
  obtain ⟨hy, u, hu, E0, E1⟩ := cocycle_exists q hU hh x hx
  obtain ⟨-, u', hu', E0', E1'⟩ := cocycle_exists q hU hg _ hy
  apply moeb_eq_of_mulVec q hU (mul_mem_SL2 q hU hg hh) hx
    ((group_isUnit q hu').mul (group_isUnit q hu))
  rw [← Matrix.mulVec_mulVec, (mulVec_eq_iff q _ _ _ _).2 ⟨E0, E1⟩, mulVec_mul_right,
    (mulVec_eq_iff q _ _ _ _).2 ⟨E0', E1'⟩]
  funext i
  rw [mul_assoc]

end SL2

/-! ### Cusps, `Γ`-equivalence and the class sets -/

/-- The cusps `\widehat V = Vec(K) ∪ {∞}`. -/
def Cusp := {x : Option (Clf q) // IsCusp q x}

/-- `Γ`-equivalence of cusps: `y = γ x` for some `γ ∈ SL_2(O)`. -/
def GammaRel (O : Subring (Clf q)) (x y : Cusp q) : Prop :=
  ∃ γ : M₂, InSL2 q O γ ∧ moeb q γ x.1 = y.1

/-- Clifford equivalence (`def:cuspidal-class-set`): `I = J c` for some `c ∈ K^×`. -/
def CliffEquiv (I J : Set (Clf q)) : Prop := ∃ c ∈ cliffordGroup q, I = (· * c) '' J

/-- The equivalence defining `Cl(O)`: `I = J a` for some `a ∈ U(K)`. -/
def UnitEquiv (I J : Set (Clf q)) : Prop := ∃ a : Clf q, IsUnit a ∧ I = (· * a) '' J

/-- The cuspidal class set `Cl^cusp(O)`: the Clifford equivalence classes of the `L_x`. -/
def ClCusp (O : Subring (Clf q)) : Type _ :=
  {C : Quot (CliffEquiv q) // ∃ x : Cusp q, C = Quot.mk _ (Lx q O x.1)}

/-- The left ideal class set `Cl(O)` (classes of left ideals up to right multiplication by
`U(K)`). -/
def Cl : Type _ := Quot (UnitEquiv q)

theorem image_mul_image (J : Set (Clf q)) (a b : Clf q) :
    (· * b) '' ((· * a) '' J) = (· * (a * b)) '' J := by
  rw [Set.image_image]
  simp only [mul_assoc]

theorem image_mul_one (J : Set (Clf q)) : (· * (1 : Clf q)) '' J = J := by simp

section Classes

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]

theorem cliffEquiv_equivalence : Equivalence (CliffEquiv q) where
  refl I := ⟨1, one_mem _, (image_mul_one q I).symm⟩
  symm := by
    rintro I J ⟨c, hc, rfl⟩
    refine ⟨Ring.inverse c, inverse_mem_group q hc, ?_⟩
    rw [image_mul_image, Ring.mul_inverse_cancel c (group_isUnit q hc), image_mul_one]
  trans := by
    rintro I J K ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨d * c, mul_mem hd hc, image_mul_image q K d c⟩

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem unitEquiv_equivalence : Equivalence (UnitEquiv q) where
  refl I := ⟨1, isUnit_one, (image_mul_one q I).symm⟩
  symm := by
    rintro I J ⟨c, hc, rfl⟩
    refine ⟨Ring.inverse c, hc.ringInverse, ?_⟩
    rw [image_mul_image, Ring.mul_inverse_cancel c hc, image_mul_one]
  trans := by
    rintro I J K ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨d * c, hd.mul hc, image_mul_image q K d c⟩

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem unitEquiv_of_cliffEquiv {I J : Set (Clf q)} (h : CliffEquiv q I J) : UnitEquiv q I J := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c, group_isUnit q hc, e⟩

theorem InSL2_mul {O : Subring (Clf q)} (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
    {g h : M₂} (hg : InSL2 q O g) (hh : InSL2 q O h) : InSL2 q O (g * h) := by
  rw [InSL2_iff] at hg hh ⊢
  refine ⟨fun i j => ?_, mul_mem_SL2 q hU hg.2 hh.2⟩
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (hg.1 _ _) (hh.1 _ _)) (mul_mem (hg.1 _ _) (hh.1 _ _))

theorem InSL2_adj {O : Subring (Clf q)} (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
    (hO : ∀ z ∈ O, transpose q z ∈ O) {g : M₂} (hg : InSL2 q O g) :
    InSL2 q O (cliffordAdj q g) := by
  rw [InSL2_iff] at hg ⊢
  refine ⟨fun i j => ?_, adj_mem_SL2 q hU hg.2⟩
  fin_cases i <;> fin_cases j <;> simp [cliffordAdj, hO _ (hg.1 _ _)]

/-- `Γ`-equivalence is an equivalence relation, so `Quot (GammaRel q O)` is `Γ \ \widehat V`. -/
theorem gammaRel_equivalence {O : Subring (Clf q)}
    (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) (hO : ∀ z ∈ O, transpose q z ∈ O) :
    Equivalence (GammaRel q O) where
  refl x := ⟨1, one_mem_SL2 q O, moeb_one q _⟩
  symm := by
    rintro x y ⟨γ, hγ, hxy⟩
    refine ⟨cliffordAdj q γ, InSL2_adj q hU hO hγ, ?_⟩
    rw [← hxy, ← moeb_mul q hU (adj_mem_SL2 q hU ((InSL2_iff q O γ).1 hγ).2)
      ((InSL2_iff q O γ).1 hγ).2 x.2, sl2_adj_mul q hγ, moeb_one]
  trans := by
    rintro x y z ⟨γ, hγ, hxy⟩ ⟨δ, hδ, hyz⟩
    refine ⟨δ * γ, InSL2_mul q hU hδ hγ, ?_⟩
    rw [moeb_mul q hU ((InSL2_iff q O δ).1 hδ).2 ((InSL2_iff q O γ).1 hγ).2 x.2, hxy, hyz]

/-- `thm:finitely-many-cusp-classes` (1), well-definedness: `L_{γx}` is Clifford equivalent
to `L_x`. -/
theorem cliffEquiv_of_gammaRel {O : Subring (Clf q)}
    (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) (hO : ∀ z ∈ O, transpose q z ∈ O)
    {x y : Cusp q} (h : GammaRel q O x y) : CliffEquiv q (Lx q O x.1) (Lx q O y.1) := by
  obtain ⟨γ, hγ, hxy⟩ := h
  obtain ⟨-, u, hu, E0, E1⟩ := cocycle_exists q hU hγ x.1 x.2
  rw [hxy] at E0 E1
  exact ⟨u, hu, Lcol_eq q hO hγ E0 E1⟩

end Classes

/-! ### Item (2): the converse direction -/

/-- The completing matrix `A` of `lem:completable` (2): `A_t` for `x ∈ Vec(K)`, `1` for `∞`. -/
def Mm : Option (Clf q) → Clf q → M₂
  | none, _ => 1
  | some x, t => At q x t

/-- Its inverse `A⁻¹`. -/
def Nm : Option (Clf q) → Clf q → M₂
  | none, _ => 1
  | some x, t => AtInv q x t

theorem dual_neg {O : Subring (Clf q)} {L : Set (Clf q)} {z : Clf q} (hz : z ∈ dual q O L) :
    -z ∈ dual q O L := fun l hl => by rw [mul_neg]; exact neg_mem (hz l hl)

theorem chi_mem_Lx (O : Subring (Clf q)) (x : Option (Clf q)) (i : Fin 2) :
    chi q x i ∈ Lx q O x := by
  fin_cases i
  · exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩

section Converse

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]

/-- The data of a completable cusp used in the proof of `thm:finitely-many-cusp-classes` (2). -/
theorem completable_data (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {O : Subring (Clf q)}
    (hO : ∀ z ∈ O, transpose q z ∈ O) {x : Option (Clf q)} (hx : IsCusp q x)
    (hc : Completable q O x) : ∃ t : Clf q,
    InSL2 q ⊤ (Mm q x t) ∧ InSL2 q ⊤ (Nm q x t) ∧
    (Nm q x t).mulVec (chi q x) = ![1, 0] ∧
    Mm q x t 0 0 = chi q x 0 ∧ Mm q x t 1 0 = chi q x 1 ∧
    Nm q x t 1 0 = -transpose q (chi q x 1) ∧ Nm q x t 1 1 = transpose q (chi q x 0) ∧
    transpose q (Mm q x t 1 1) ∈ dual q O (Lx q O x) ∧
    transpose q (Mm q x t 0 1) ∈ dual q O (Lx q O x) ∧
    Nm q x t 0 0 ∈ dual q O (Lx q O x) ∧ Nm q x t 0 1 ∈ dual q O (Lx q O x) := by
  cases x with
  | none =>
    have h1 : (1 : Clf q) ∈ dual q O (Lx q O none) := (mem_dual_none q O 1).2 (one_mem _)
    have h0 : (0 : Clf q) ∈ dual q O (Lx q O none) := (mem_dual_none q O 0).2 (zero_mem _)
    refine ⟨0, one_mem_SL2 q ⊤, one_mem_SL2 q ⊤, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Mm, Nm, chi, h1, h0]
  | some x =>
    change x ∈ Vec q at hx
    obtain ⟨t, ht, h1, h2⟩ := (completable_some_iff q hO hx).1 hc
    have hi : Ring.inverse (-1 : Clf q) = -1 :=
      inverse_eq_of_mul_eq_one q isUnit_one.neg (by simp)
    have hN : AtInv q x t = Dmat q (-1) * At q (-t) (-x) := by
      rw [Dmat_mul_apply, hi]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [AtInv, At]
    refine ⟨t, At_mem q hU hx ht, ?_, ?_, by simp [Mm, At, chi], by simp [Mm, At, chi], by
      simp [Nm, AtInv, chi], by simp [Nm, AtInv, chi, transpose_vec q hx], ?_, ?_,
      by simpa [Nm, AtInv] using h1, by simpa [Nm, AtInv] using h2⟩
    · have hx' : -x ∈ Vec q := neg_mem hx
      have ht' : -t ∈ Vec q := neg_mem ht
      have hA : InSL2 q ⊤ (At q (-t) (-x)) := At_mem q hU ht' hx'
      have := Dmat_mul_mem q hA (neg_one_mem_group q)
      rw [← hN] at this
      exact this
    · funext i
      fin_cases i <;> simp [Nm, AtInv, chi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [Mm, At, transpose_vec q ht] using h1
    · have e : transpose q (Mm q (some x) t 0 1) = -(1 - t * x) := by
        simp only [Mm, At, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
        rw [map_sub, transpose_mul, transpose_vec q hx, transpose_vec q ht, transpose_one]
        abel
      rw [e]
      exact dual_neg q h2

/-- `thm:finitely-many-cusp-classes` (2), converse direction: two completable cusps with
Clifford equivalent ideals are `Γ`-equivalent, via `σ = B' A⁻¹`, `B' = B diag(c, c^{*-1})`. -/
theorem gammaRel_of_cliffEquiv (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
    {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) {x y : Cusp q}
    (hx : Completable q O x.1) (hy : Completable q O y.1)
    (h : CliffEquiv q (Lx q O x.1) (Lx q O y.1)) : GammaRel q O x y := by
  obtain ⟨c, hc, hL⟩ := h
  obtain ⟨t, -, hNx, hNχ, -, -, hN10, hN11, -, -, hN00d, hN01d⟩ :=
    completable_data q hU hO x.2 hx
  obtain ⟨s, hMy, -, -, hM00, hM10, -, -, hT11, hT01, -, -⟩ := completable_data q hU hO y.2 hy
  have hcu := group_isUnit q hc
  set M := Mm q y.1 s
  set N := Nm q x.1 t
  have hσ : InSL2 q ⊤ (M * (Dmat q c * N)) := mul_mem_SL2 q hU hMy (Dmat_mul_mem q hNx hc)
  have hmv : (M * (Dmat q c * N)).mulVec (chi q x.1) = fun i => chi q y.1 i * c := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hNχ]
    funext i
    fin_cases i <;> simp [Dmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM10]
  refine ⟨M * (Dmat q c * N), (InSL2_iff q O _).2 ⟨fun i j => ?_, hσ⟩,
    moeb_eq_of_mulVec q hU hσ x.2 hcu hmv⟩
  have e : (M * (Dmat q c * N)) i j = M i 0 * c * N 0 j +
      M i 1 * transpose q (Ring.inverse c) * N 1 j := by
    rw [← mul_assoc]
    simp [Dmat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  have hMi0 : M i 0 = chi q y.1 i := by fin_cases i; exacts [hM00, hM10]
  have hTi : transpose q (M i 1) ∈ dual q O (Lx q O y.1) := by fin_cases i; exacts [hT01, hT11]
  have hNj : N 0 j ∈ dual q O (Lx q O x.1) := by fin_cases j; exacts [hN00d, hN01d]
  have hlx : ∀ l ∈ Lx q O y.1, l * c ∈ Lx q O x.1 := fun l hl => by rw [hL]; exact ⟨l, hl, rfl⟩
  refine add_mem ?_ ?_
  · rw [hMi0]
    exact hNj _ (hlx _ (chi_mem_Lx q O y.1 i))
  · have key : ∀ k, M i 1 * transpose q (Ring.inverse c) * transpose q (chi q x.1 k) ∈ O := by
      intro k
      have hk : chi q x.1 k * (Ring.inverse c * transpose q (M i 1)) ∈ O := by
        have hmem := chi_mem_Lx q O x.1 k
        rw [hL] at hmem
        obtain ⟨l, hl, hl'⟩ := hmem
        rw [← hl', mul_assoc, ← mul_assoc c, Ring.mul_inverse_cancel c hcu, one_mul]
        exact hTi l hl
      have := hO _ hk
      rwa [transpose_mul, transpose_mul, transpose_transpose] at this
    fin_cases j
    · simp only [Fin.zero_eta]
      rw [hN10, mul_neg]
      exact neg_mem (key 1)
    · simp only [Fin.mk_one]
      rw [hN11]
      exact key 0

end Converse

/-! ### The theorem -/

/-- `thm:finitely-many-cusp-classes` (`cliff-revised-revision-01-auto.tex`, L4891-4903), items
(1), (2) and the first sentence of (3):

"As before, suppose that `O` is an order closed under the Clifford conjugations inside
`(-d_1,…,-d_{n-1} / ℚ)`.
(1) The rule `x ↦ L_x` induces a well-defined surjective map `Γ\widehat V → Cl^cusp(O)`, and
hence a well-defined map `Γ\widehat V → Cl(O)`.
(2) The completable cusps form a union of `Γ`-orbits that contains `∞`, and two completable
cusps `x` and `y` are `Γ`-equivalent if and only if `L_x` and `L_y` are Clifford equivalent.
(3) If every cusp is completable, then `x ↦ L_x` induces a bijection
`Γ\widehat V → Cl^cusp(O)`. [...]"

Formalization (`Clf q = CliffordAlgebra (-q)`, the paper's `v² = -q(v)` convention):
* Cusps are `Cusp q` (`none = ∞`, `some x` with `x ∈ Vec(K)`); `χ_x`, `L_x`, `Completable`,
  `moeb` are those of `CliffAuto.Cusps.Completable`.
* `Γ\widehat V` is `Quot (GammaRel q O)`, where `GammaRel q O x y` is `∃ γ ∈ SL_2(O), γ x = y`;
  the first conjunct proves that this is an equivalence relation, so the quotient is the orbit
  set. Clifford equivalence (`CliffEquiv`, `I = J c`, `c ∈ K^×`) and the equivalence of
  `Cl(O)` (`UnitEquiv`, `I = J a`, `a ∈ U(K)`) are also proved to be equivalence relations.
* `Cl^cusp(O)` is `ClCusp q O`, the set of Clifford equivalence classes of the `L_x`;
  `Cl(O)` is `Cl q`.
* (1): well-definedness (`Γ`-equivalent cusps have Clifford equivalent `L_x`), a map
  `f : Γ\widehat V → Cl^cusp(O)` sending the orbit of `x` to the class of `L_x`, which is
  surjective, and the induced map to `Cl(O)`.
* (2): `∞` is completable; `γ x` is completable for `γ ∈ SL_2(O)` and completable `x`; the
  equivalence `Γ`-equivalent `↔` Clifford equivalent for completable `x, y`.
* (3), first sentence: if every cusp is completable, every map `f` as in (1) is bijective.

Divergences:
* As in `lem_completable`: `K = Clf(W,q)` over any field `F` with `Clf q` finite over `F`,
  strong anisotropy (via `ρ`, `ρ 1 = 1`) in place of a positive definite rational form;
  `O` is any subring closed under the three conjugations (`hO`), not necessarily an order;
  only closure under `*` is used. `SL_2(K)` and `SL_2(O)` are `InSL2 q ⊤` and `InSL2 q O`.
* `Γ = PSL_2(O)` is replaced by `SL_2(O)`; the orbits are the same, as `-1` acts trivially.
* Clifford equivalence and the equivalence defining `Cl(O)` are taken on all subsets of `K`,
  not only on fractional ideals; `Cl(O)` is the quotient of all subsets, which contains the
  paper's `Cl(O)` and the classes of all `L_x`. Only the existence of the map to `Cl(O)` is
  claimed, so this does not change the statement.
* The second sentence of (3) (`n = 2`) is `thm_finitely_many_cusp_classes_n2`.
* Out of scope: `rem:cusp-map-not-injective` (L4964), whose claim that every cusp is completable
  for the maximal orders of Table `tab:orders` rests on a computer check. The theorem here
  does not use it. -/
theorem thm_finitely_many_cusp_classes [Module.Finite F (Clf q)] (ρ : Clf q →ₗ[F] F)
    (hρ : ρ 1 = 1) (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ) (O : Subring (Clf q))
    (hO : ∀ z ∈ O, transpose q z ∈ O ∧ bar q z ∈ O ∧ parity q z ∈ O) :
    -- the three relations are equivalence relations
    (Equivalence (GammaRel q O) ∧ Equivalence (CliffEquiv q) ∧ Equivalence (UnitEquiv q)) ∧
    -- (1)
    ((∀ x y : Cusp q, GammaRel q O x y → CliffEquiv q (Lx q O x.1) (Lx q O y.1)) ∧
      (∃ f : Quot (GammaRel q O) → ClCusp q O,
        (∀ x : Cusp q, (f (Quot.mk _ x)).1 = Quot.mk _ (Lx q O x.1)) ∧ Function.Surjective f) ∧
      (∃ g : Quot (GammaRel q O) → Cl q,
        ∀ x : Cusp q, g (Quot.mk _ x) = Quot.mk _ (Lx q O x.1))) ∧
    -- (2)
    (Completable q O none ∧
      (∀ γ : M₂, InSL2 q O γ → ∀ x : Cusp q, Completable q O x.1 →
        Completable q O (moeb q γ x.1)) ∧
      (∀ x y : Cusp q, Completable q O x.1 → Completable q O y.1 →
        (GammaRel q O x y ↔ CliffEquiv q (Lx q O x.1) (Lx q O y.1)))) ∧
    -- (3), first sentence
    ((∀ x : Cusp q, Completable q O x.1) → ∀ f : Quot (GammaRel q O) → ClCusp q O,
      (∀ x : Cusp q, (f (Quot.mk _ x)).1 = Quot.mk _ (Lx q O x.1)) → Function.Bijective f) := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x := fun x hx hx0 =>
    isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0
  have hOt : ∀ z ∈ O, transpose q z ∈ O := fun z hz => (hO z hz).1
  have hG := gammaRel_equivalence q hU hOt
  have hC := cliffEquiv_equivalence q
  have hwd := fun x y (h : GammaRel q O x y) => cliffEquiv_of_gammaRel q hU hOt h
  have hiff : ∀ x y : Cusp q, Completable q O x.1 → Completable q O y.1 →
      (GammaRel q O x y ↔ CliffEquiv q (Lx q O x.1) (Lx q O y.1)) := fun x y hx hy =>
    ⟨hwd x y, gammaRel_of_cliffEquiv q hU hOt hx hy⟩
  refine ⟨⟨hG, hC, unitEquiv_equivalence q⟩, ⟨hwd, ?_, ?_⟩,
    ⟨trivial, fun γ hγ x hx => item_invariant q hU hOt hγ x.1 x.2 hx, hiff⟩, ?_⟩
  · refine ⟨Quot.lift (fun x => ⟨Quot.mk _ (Lx q O x.1), x, rfl⟩)
      (fun x y h => Subtype.ext (Quot.sound (hwd x y h))), fun x => rfl, ?_⟩
    rintro ⟨C, x, rfl⟩
    exact ⟨Quot.mk _ x, rfl⟩
  · exact ⟨Quot.lift (fun x => Quot.mk _ (Lx q O x.1))
      (fun x y h => Quot.sound (unitEquiv_of_cliffEquiv q (hwd x y h))), fun x => rfl⟩
  · intro hall f hf
    refine ⟨fun X Y hXY => ?_, ?_⟩
    · induction X using Quot.ind with | mk x => ?_
      induction Y using Quot.ind with | mk y => ?_
      have h1 := congrArg Subtype.val hXY
      rw [hf, hf] at h1
      exact Quot.sound ((hiff x y (hall x) (hall y)).2
        ((Equivalence.eqvGen_iff hC).1 (Quot.eqvGen_exact h1)))
    · rintro ⟨C, x, rfl⟩
      exact ⟨Quot.mk _ x, Subtype.ext (hf x)⟩

/-! ### Item (3), second sentence: `n = 2` -/

section N2

open NumberField

/-- The completability argument of the proof of `thm:finitely-many-cusp-classes` (3) for the
ring of integers of a number field: `1 ∈ L_x^∨ L_x` because `L_x` is invertible. -/
theorem n2_completable (K : Type*) [Field K] [NumberField K] (x : K) :
    ∃ t : 𝓞 K, (∃ a : 𝓞 K, (t : K) * x = a) ∧ ∃ b : 𝓞 K, x - x * t * x = b := by
  set I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    1 + FractionalIdeal.spanSingleton _ x with hI
  have h1I : (1 : K) ∈ I := by
    rw [← FractionalIdeal.mem_coe, hI, FractionalIdeal.coe_add, FractionalIdeal.coe_one]
    exact Submodule.mem_sup_left (Submodule.one_le.1 le_rfl)
  have hxI : x ∈ I := by
    rw [← FractionalIdeal.mem_coe, hI, FractionalIdeal.coe_add, FractionalIdeal.coe_spanSingleton]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hI0 : I ≠ 0 := fun h => by
    rw [h] at h1I
    simp at h1I
  have hone : (1 : K) ∈ ((I * I⁻¹ : FractionalIdeal _ K) : Submodule (𝓞 K) K) := by
    rw [mul_inv_cancel₀ hI0, FractionalIdeal.coe_one]
    exact Submodule.one_le.1 le_rfl
  rw [FractionalIdeal.coe_mul] at hone
  have key : ∃ a ∈ ((I⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K), ∃ b ∈ ((I⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K),
      (1 : K) = a * x + b := by
    refine Submodule.mul_induction_on (C := fun y => ∃ a ∈ ((I⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K),
      ∃ b ∈ ((I⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K), y = a * x + b)
      hone ?_ ?_
    · intro m hm n hn
      rw [hI, FractionalIdeal.coe_add, FractionalIdeal.coe_one,
        FractionalIdeal.coe_spanSingleton, Submodule.add_eq_sup, Submodule.mem_sup] at hm
      obtain ⟨u, hu, v, hv, rfl⟩ := hm
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hu
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
      refine ⟨s • n, Submodule.smul_mem _ s hn, r • n, Submodule.smul_mem _ r hn, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      ring
    · rintro y z ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
      exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by ring⟩
  obtain ⟨a, ha, b, hb, h1⟩ := key
  rw [FractionalIdeal.mem_coe, FractionalIdeal.mem_inv_iff hI0] at ha hb
  obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).1 (ha 1 h1I)
  obtain ⟨a', ha'⟩ := (FractionalIdeal.mem_one_iff _).1 (ha x hxI)
  obtain ⟨b', hb'⟩ := (FractionalIdeal.mem_one_iff _).1 (hb x hxI)
  rw [mul_one] at ht
  refine ⟨t, ⟨a', ?_⟩, b', ?_⟩
  · change (algebraMap (𝓞 K) K t) * x = algebraMap (𝓞 K) K a'
    rw [ht, ha']
  · change x - x * algebraMap (𝓞 K) K t * x = algebraMap (𝓞 K) K b'
    rw [ht, hb', mul_assoc, ← mul_one_sub, ← mul_comm, h1]
    ring

/-- Every nonzero fractional ideal of `𝓞 K` is `𝓞 α + 𝓞 β = L_{αβ⁻¹} β` with `β ≠ 0`. -/
theorem n2_two_gen (K : Type*) [Field K] [NumberField K]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hI : I ≠ 0) :
    ∃ x β : K, β ≠ 0 ∧ (I : Set K) = (· * β) '' (Submodule.span (𝓞 K) {x, 1} : Set K) := by
  obtain ⟨a, aI, ha, rfl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply hI
    rw [FractionalIdeal.coeIdeal_bot, mul_zero]
  obtain ⟨y0, hy0, hy00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot haI
  obtain ⟨y1, hspan⟩ := IsDedekindDomain.exists_eq_span_pair hy0 hy00
  set c := (algebraMap (𝓞 K) K a)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by simpa using ha)
  set β := c * algebraMap (𝓞 K) K y0
  have hβ : β ≠ 0 := mul_ne_zero hc (by simpa using hy00)
  refine ⟨c * algebraMap (𝓞 K) K y1 / β, β, hβ, ?_⟩
  have e1 : ((FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) c * (aI : FractionalIdeal _ K) :
      FractionalIdeal _ K) : Submodule (𝓞 K) K) = Submodule.span (𝓞 K) {β, c * algebraMap (𝓞 K) K y1} := by
    rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton, FractionalIdeal.coe_coeIdeal,
      hspan, IsLocalization.coeSubmodule_span, Submodule.span_mul_span]
    congr 1
    rw [Set.image_pair, Set.singleton_mul, Set.image_pair]
  have e2 : (· * β) '' (Submodule.span (𝓞 K) {c * algebraMap (𝓞 K) K y1 / β, 1} : Set K) =
      (Submodule.span (𝓞 K) {β, c * algebraMap (𝓞 K) K y1} : Set K) := by
    show ⇑(LinearMap.mulRight (𝓞 K) β) '' _ = _
    rw [← Submodule.map_coe, Submodule.map_span, Set.image_pair, LinearMap.mulRight_apply,
      LinearMap.mulRight_apply, div_mul_cancel₀ _ hβ, one_mul, Set.pair_comm]
  rw [e2, ← e1]
  rfl

/-- `thm:finitely-many-cusp-classes` (L4891-4903), second sentence of (3):

"This is the case if `n = 2` and `O` is the ring of integers of the imaginary quadratic field
`K`, and then `Cl^cusp(O) = Cl(O)` is the ideal class group of `K`."

Formalization: for `n = 2`, `Vec(K) = K`, `Vec(O) = O`, `K^× = K ∖ {0} = U(K)` and the
conjugation `*` is the identity (proof of item (3), L4950). The statement is formalized for a
number field `K` (Mathlib's `NumberField`) and `O = 𝓞 K`:
* every `x ∈ K` is completable, i.e. there is `t ∈ O` with `t x ∈ O` and `x - x t x ∈ O`
  (`def:completable-cusp` with `Vec(O) = O`);
* every nonzero fractional ideal `I` of `O` is `L_x β = (O x + O) β` for some `x ∈ K` and
  `β ≠ 0`. Since `K^× = U(K)`, Clifford equivalence and the equivalence of `Cl(O)` coincide,
  so this says that the classes of the `L_x` exhaust `Cl(O)`, i.e. `Cl^cusp(O) = Cl(O)`.

Divergences:
* The identification of `Clf(ℚ, q)` for a positive definite rank-one form `q` with an
  imaginary quadratic field, and of the Clifford notions there with the commutative ones listed
  above, is not formalized; the statement is made directly for a number field. It holds for
  every number field, not only imaginary quadratic ones.
* "`Cl(O)` is the ideal class group of `K`" is read as the definition of the class group (the
  nonzero fractional ideals modulo `K^×`); it is not linked to Mathlib's `ClassGroup`.
* Fractional ideals are Mathlib's `FractionalIdeal (𝓞 K)⁰ K`. -/
theorem thm_finitely_many_cusp_classes_n2 (K : Type*) [Field K] [NumberField K] :
    (∀ x : K, ∃ t : 𝓞 K, (∃ a : 𝓞 K, (t : K) * x = a) ∧ ∃ b : 𝓞 K, x - x * t * x = b) ∧
    (∀ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K, I ≠ 0 →
      ∃ x β : K, β ≠ 0 ∧ (I : Set K) = (· * β) '' (Submodule.span (𝓞 K) {x, 1} : Set K)) :=
  ⟨n2_completable K, n2_two_gen K⟩

end N2

end CliffAuto.Cusps

