import CliffAuto.Clifford.GLGroup
import CliffAuto.Clifford.JustNeedTwo

/-!
# `lem:completable`: completable cusps

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `lem:completable`
(L4861-4869) and the definitions it uses (L4843-4858). Main theorem: `lem_completable`.

The proof follows the printed proof. Auxiliary facts proved here: Clifford vectors lie in the
Clifford monoid (`vec_mem_monoid`); the inverse and the transpose of an invertible element of
the Clifford monoid lie in it (`inverse_mem_monoid`, the argument of `defn:CliffordGroup` L1498,
with finite-dimensionality in place of Nakayama; `transpose_mem_monoid`); for `γ ∈ SL_2` the
Clifford adjugate is a two-sided inverse (`sl2_adj_mul`); and `γ x ∈ Vec(K)` (`cocycle_exists`).
Item (4) is proved without the group law of `SL_2(K)`: the row `u (t, 1-tx) γ⁻¹` is checked to
complete `γ x` directly (`completable_of_row`), its first entry being `u t u^* - u c^*`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Cusps

open CliffordAlgebra CliffAuto.Clifford

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

/-! ### Clifford vectors -/

theorem transpose_vec {v : Clf q} (hv : v ∈ Vec q) : transpose q v = v := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q v).1 hv
  rw [map_add, transpose_algebraMap, transpose_ι]

theorem ι_conj_mem (p : W) {w : Clf q} (hw : w ∈ Vec q) :
    clfι q p * w * clfι q p ∈ Vec q ∧ w * clfι q p + clfι q p * w ∈ Vec q := by
  obtain ⟨s, n, rfl⟩ := (mem_Vec_iff q w).1 hw
  constructor
  · have h1 : clfι q p * (algebraMap F (Clf q) s + clfι q n) * clfι q p =
        s • (clfι q p * clfι q p) + clfι q p * clfι q n * clfι q p := by
      rw [mul_add, add_mul, mul_algebraMap_eq_smul, smul_mul_assoc]
    rw [h1, clfι_sq]
    refine add_mem (Submodule.smul_mem _ _ (neg_mem (algebraMap_mem_Vec q _))) ?_
    rw [clfι, ι_mul_ι_mul_ι]
    exact clfι_mem_Vec q _
  · have h2 : (algebraMap F (Clf q) s + clfι q n) * clfι q p +
        clfι q p * (algebraMap F (Clf q) s + clfι q n) =
        (2 * s) • clfι q p + (clfι q n * clfι q p + clfι q p * clfι q n) := by
      rw [add_mul, mul_add, algebraMap_mul_eq_smul, mul_algebraMap_eq_smul, two_mul, add_smul]
      abel
    rw [h2, clfι, ι_mul_ι_add_swap]
    exact add_mem (Submodule.smul_mem _ _ (clfι_mem_Vec q _)) (algebraMap_mem_Vec q _)

theorem vec_mul_mul_vec {v w : Clf q} (hv : v ∈ Vec q) (hw : w ∈ Vec q) :
    v * w * v ∈ Vec q := by
  obtain ⟨r, p, rfl⟩ := (mem_Vec_iff q v).1 hv
  have h : (algebraMap F (Clf q) r + clfι q p) * w * (algebraMap F (Clf q) r + clfι q p) =
      (r * r) • w + r • (w * clfι q p + clfι q p * w) + clfι q p * w * clfι q p := by
    simp only [add_mul, mul_add, algebraMap_mul_eq_smul, mul_algebraMap_eq_smul, smul_mul_assoc,
      smul_add, smul_smul]
    abel
  rw [h]
  obtain ⟨h1, h2⟩ := ι_conj_mem q p hw
  exact add_mem (add_mem (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ h2)) h1

theorem vec_mem_monoid {v : Clf q} (hv : v ∈ Vec q) : v ∈ cliffordMonoid q := by
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨r, p, rfl⟩ := (mem_Vec_iff q v).1 hv
    exact ⟨_, nrd_vec q r p⟩
  · rw [transpose_vec q hv]
    exact vec_mul_mul_vec q hv hw

theorem one_mem_Vec : (1 : Clf q) ∈ Vec q := by
  simpa using algebraMap_mem_Vec q 1

theorem neg_mem_monoid {g : Clf q} (hg : g ∈ cliffordMonoid q) : -g ∈ cliffordMonoid q := by
  have h1 : (-1 : Clf q) ∈ cliffordMonoid q := vec_mem_monoid q (neg_mem (one_mem_Vec q))
  simpa using mul_mem h1 hg


/-! ### Units of the Clifford monoid (over a field, `Clf q` finite) -/

theorem inverse_eq_of_mul_eq_one {g h : Clf q} (hu : IsUnit g) (h1 : g * h = 1) :
    Ring.inverse g = h := by
  calc Ring.inverse g = Ring.inverse g * (g * h) := by rw [h1, mul_one]
    _ = h := by rw [← mul_assoc, Ring.inverse_mul_cancel g hu, one_mul]

theorem transpose_inverse {g : Clf q} (hu : IsUnit g) :
    transpose q (Ring.inverse g) * transpose q g = 1 ∧
      transpose q g * transpose q (Ring.inverse g) = 1 := by
  constructor
  · rw [← transpose_mul, Ring.mul_inverse_cancel g hu]; exact reverse.map_one
  · rw [← transpose_mul, Ring.inverse_mul_cancel g hu]; exact reverse.map_one

theorem isUnit_transpose {g : Clf q} (hu : IsUnit g) : IsUnit (transpose q g) :=
  ⟨⟨_, _, (transpose_inverse q hu).2, (transpose_inverse q hu).1⟩, rfl⟩

theorem inverse_transpose {g : Clf q} (hu : IsUnit g) :
    Ring.inverse (transpose q g) = transpose q (Ring.inverse g) :=
  inverse_eq_of_mul_eq_one q (isUnit_transpose q hu) (transpose_inverse q hu).2

/-- `bar g = r • g⁻¹` when `g ḡ = r`. -/
theorem bar_eq_smul_inverse {g : Clf q} (hu : IsUnit g) {r : F}
    (hr : nrd q g = algebraMap F (Clf q) r) : bar q g = r • Ring.inverse g := by
  calc bar q g = Ring.inverse g * (g * bar q g) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel g hu, one_mul]
    _ = r • Ring.inverse g := by
        change Ring.inverse g * nrd q g = _
        rw [hr, mul_algebraMap_eq_smul]

theorem nrd_ne_zero [Nontrivial (Clf q)] {g : Clf q} (hu : IsUnit g) {r : F}
    (hr : nrd q g = algebraMap F (Clf q) r) : r ≠ 0 := by
  intro h0
  have hb := bar_eq_smul_inverse q hu hr
  rw [h0, zero_smul] at hb
  have : g = 0 := by rw [← bar_bar q g, hb, map_zero]
  exact hu.ne_zero this

/-- The paper's argument in `defn:CliffordGroup` (L1498): the inverse of an invertible element
of the Clifford monoid lies in the Clifford monoid. -/
theorem inverse_mem_monoid [Nontrivial (Clf q)] [Module.Finite F (Clf q)] {g : Clf q}
    (hg : g ∈ cliffordMonoid q) (hu : IsUnit g) : Ring.inverse g ∈ cliffordMonoid q := by
  obtain ⟨⟨r, hr⟩, hconj⟩ := hg
  have hr0 := nrd_ne_zero q hu hr
  have hb := bar_eq_smul_inverse q hu hr
  refine ⟨⟨r⁻¹, ?_⟩, fun v hv => ?_⟩
  · have h1 : bar q g * bar q (Ring.inverse g) = 1 := by
      rw [← bar_mul, Ring.inverse_mul_cancel g hu, bar_one]
    rw [hb, smul_mul_assoc] at h1
    change Ring.inverse g * bar q (Ring.inverse g) = _
    calc Ring.inverse g * bar q (Ring.inverse g)
        = r⁻¹ • (r • (Ring.inverse g * bar q (Ring.inverse g))) := by
          rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
      _ = _ := by rw [h1, Algebra.algebraMap_eq_smul_one]
  · let f : Clf q →ₗ[F] Clf q := LinearMap.mulLeft F g ∘ₗ LinearMap.mulRight F (transpose q g)
    have hf : ∀ x, f x = g * x * transpose q g := fun x => by simp [f, mul_assoc]
    let φ : Vec q →ₗ[F] Vec q := f.restrict (fun x hx => by rw [hf]; exact hconj x hx)
    have hφ : ∀ x : Vec q, (φ x : Clf q) = g * x * transpose q g := fun x => hf x
    have hT := (transpose_inverse q hu).2
    have hback : ∀ x : Clf q, Ring.inverse g * (g * x * transpose q g) *
        transpose q (Ring.inverse g) = x := fun x => by
      calc Ring.inverse g * (g * x * transpose q g) * transpose q (Ring.inverse g)
          = (Ring.inverse g * g) * x * (transpose q g * transpose q (Ring.inverse g)) := by
            simp only [mul_assoc]
        _ = x := by rw [Ring.inverse_mul_cancel g hu, hT, one_mul, mul_one]
    have hinj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      have := congrArg (fun z : Vec q => Ring.inverse g * (z : Clf q) *
        transpose q (Ring.inverse g)) hxy
      simpa only [hφ, hback] using this
    obtain ⟨v', hv'⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨v, hv⟩
    have e : g * (v' : Clf q) * transpose q g = v := by
      rw [← hφ, hv']
    rw [← e, hback]
    exact v'.2

/-- The transpose of an invertible element of the Clifford monoid lies in the Clifford
monoid. -/
theorem transpose_mem_monoid [Nontrivial (Clf q)] [Module.Finite F (Clf q)] {g : Clf q}
    (hg : g ∈ cliffordMonoid q) (hu : IsUnit g) : transpose q g ∈ cliffordMonoid q := by
  have hgi := inverse_mem_monoid q hg hu
  obtain ⟨⟨r, hr⟩, -⟩ := hg
  have hb := bar_eq_smul_inverse q hu hr
  refine ⟨⟨r, ?_⟩, fun v hv => ?_⟩
  · change transpose q g * bar q (transpose q g) = _
    rw [bar_transpose]
    have h1 : parity q g * transpose q g = algebraMap F (Clf q) r := by
      have := congrArg (parity q) hr
      rwa [nrd, map_mul, parity_bar, AlgHom.commutes] at this
    have hpu : IsUnit (parity q g) := hu.map (parity q)
    calc transpose q g * parity q g
        = Ring.inverse (parity q g) * (parity q g * transpose q g) * parity q g := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hpu, one_mul]
      _ = algebraMap F (Clf q) r := by
          rw [h1, mul_assoc, Algebra.commutes, ← mul_assoc,
            Ring.inverse_mul_cancel _ hpu, one_mul]
  · rw [transpose_transpose]
    have e : transpose q g * v * g =
        parity q (bar q g * parity q v * transpose q (bar q g)) := by
      rw [map_mul, map_mul, parity_bar, parity_parity, transpose_bar, parity_parity]
    rw [e, hb, map_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    exact parity_mem_Vec q (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (hgi.2 _ (parity_mem_Vec q hv))))

theorem inverse_mem_Vec [Nontrivial (Clf q)] {x : Clf q} (hx : x ∈ Vec q) (hu : IsUnit x) :
    Ring.inverse x ∈ Vec q := by
  obtain ⟨⟨r, hr⟩, -⟩ := vec_mem_monoid q hx
  have hr0 := nrd_ne_zero q hu hr
  have hb := bar_eq_smul_inverse q hu hr
  have : Ring.inverse x = r⁻¹ • bar q x := by rw [hb, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (bar_mem_Vec q hx)


theorem transpose_one : transpose q (1 : Clf q) = 1 := reverse.map_one

/-! ### Item (1): the matrices `A_t` -/

/-- `A_t = (x, xt - 1; 1, t)` (`lem:completable` (1)). -/
def At (x t : Clf q) : Matrix (Fin 2) (Fin 2) (Clf q) := !![x, x * t - 1; 1, t]

/-- The inverse `(t, 1 - tx; -1, x)` of `A_t`. -/
def AtInv (x t : Clf q) : Matrix (Fin 2) (Fin 2) (Clf q) := !![t, 1 - t * x; -1, x]

theorem At_mul_AtInv (x t : Clf q) : At q x t * AtInv q x t = 1 := by
  rw [At, AtInv, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1; all_goals noncomm_ring

theorem AtInv_mul_At (x t : Clf q) : AtInv q x t * At q x t = 1 := by
  rw [At, AtInv, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1; all_goals noncomm_ring

theorem At_mem [Nontrivial (Clf q)] (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
    {x t : Clf q} (hx : x ∈ Vec q) (ht : t ∈ Vec q) : InSL2 q ⊤ (At q x t) := by
  have hm : x * t - 1 ∈ cliffordMonoid q := by
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul, zero_sub]
      exact neg_mem_monoid q (one_mem _)
    · have hxu := hU x (vec_mem_monoid q hx) hx0
      have e : x * t - 1 = x * (t - Ring.inverse x) := by
        rw [mul_sub, Ring.mul_inverse_cancel x hxu]
      rw [e]
      exact mul_mem (vec_mem_monoid q hx)
        (vec_mem_monoid q (sub_mem ht (inverse_mem_Vec q hx hxu)))
  refine ⟨fun _ _ => Subring.mem_top _, fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact vec_mem_monoid q hx
    · exact hm
    · exact one_mem _
    · exact vec_mem_monoid q ht
  · simp only [pseudodet, At, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, transpose_one,
      transpose_vec q ht]
    noncomm_ring
  · simp only [At, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [map_sub, transpose_mul, transpose_vec q hx, transpose_vec q ht, transpose_one, mul_sub,
      mul_one, ← mul_assoc]
    exact sub_mem (vec_mul_mul_vec q hx ht) hx
  · simp only [At, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [transpose_one, mul_one]
    exact ht

theorem eq_At {O : Subring (Clf q)} {A : Matrix (Fin 2) (Fin 2) (Clf q)} (hA : InSL2 q O A)
    {x : Clf q} (h0 : A 0 0 = x) (h1 : A 1 0 = 1) :
    A 1 1 ∈ Vec q ∧ A = At q x (A 1 1) := by
  obtain ⟨-, -, hΔ, -, hdc⟩ := hA
  rw [h1, transpose_one, mul_one] at hdc
  refine ⟨hdc, ?_⟩
  have hb : A 0 1 = x * A 1 1 - 1 := by
    rw [pseudodet, h0, h1, transpose_one, mul_one, transpose_vec q hdc] at hΔ
    rw [← hΔ]; abel
  rw [Matrix.eta_fin_two A, At, h0, h1, hb]
  simp


/-! ### `SL_2`: the inverse is the Clifford adjugate -/

theorem sl2_mul_adj {O : Subring (Clf q)} {γ : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hγ : InSL2 q O γ) : γ * cliffordAdj q γ = 1 := by
  obtain ⟨-, -, hΔ, hab, hdc⟩ := hγ
  rw [glg_mul_adj, hΔ, transpose_one, Matrix.one_fin_two]
  have e1 : γ 0 1 * transpose q (γ 0 0) = γ 0 0 * transpose q (γ 0 1) := by
    have := transpose_vec q hab
    rwa [transpose_mul, transpose_transpose] at this
  have e2 : γ 1 0 * transpose q (γ 1 1) = γ 1 1 * transpose q (γ 1 0) := by
    have := transpose_vec q hdc
    rwa [transpose_mul, transpose_transpose] at this
  rw [e1, e2, sub_self, sub_self]

theorem sl2_adj_mul [Module.Finite F (Clf q)] {O : Subring (Clf q)}
    {γ : Matrix (Fin 2) (Fin 2) (Clf q)} (hγ : InSL2 q O γ) : cliffordAdj q γ * γ = 1 := by
  have : Module.Finite F (Matrix (Fin 2) (Fin 2) (Clf q)) :=
    inferInstanceAs (Module.Finite F (Fin 2 → Fin 2 → Clf q))
  exact mul_eq_one_symm_of_finite (R := F) (sl2_mul_adj q hγ)

/-- The four entries of `Adj(γ) γ = 1`. -/
theorem sl2_adj_mul_entries [Module.Finite F (Clf q)] {O : Subring (Clf q)}
    {γ : Matrix (Fin 2) (Fin 2) (Clf q)} (hγ : InSL2 q O γ) :
    transpose q (γ 1 1) * γ 0 0 - transpose q (γ 0 1) * γ 1 0 = 1 ∧
    transpose q (γ 1 1) * γ 0 1 - transpose q (γ 0 1) * γ 1 1 = 0 ∧
    transpose q (γ 0 0) * γ 1 0 - transpose q (γ 1 0) * γ 0 0 = 0 ∧
    transpose q (γ 0 0) * γ 1 1 - transpose q (γ 1 0) * γ 0 1 = 1 := by
  have h := sl2_adj_mul q hγ
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [cliffordAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), neg_mul] at h00 h01 h10 h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h00]; abel
  · rw [← h01]; abel
  · rw [← h10]; abel
  · rw [← h11]; abel

/-! ### Cusps, the ideals `L_x`, `L^∨`, completable cusps, the Möbius action -/

/-- `χ_x = (x; 1)` for `x ∈ Vec(K)` and `χ_∞ = (1; 0)`; `none` is the cusp `∞`. -/
def chi : Option (Clf q) → Fin 2 → Clf q
  | none => ![1, 0]
  | some x => ![x, 1]

/-- `x ∈ \widehat V = Vec(K) ∪ {∞}`. -/
def IsCusp : Option (Clf q) → Prop
  | none => True
  | some x => x ∈ Vec q

/-- The left `O`-ideal `O v₀ + O v₁` generated by the entries of a column `v`. -/
def Lcol (O : Subring (Clf q)) (v : Fin 2 → Clf q) : Set (Clf q) :=
  {z | ∃ o₁ ∈ O, ∃ o₂ ∈ O, z = o₁ * v 0 + o₂ * v 1}

/-- `L_x = O x + O`, `L_∞ = O`: the left ideal generated by the entries of `χ_x`. -/
def Lx (O : Subring (Clf q)) (x : Option (Clf q)) : Set (Clf q) := Lcol q O (chi q x)

/-- `L^∨ = {z ∈ K : L z ⊆ O}`. -/
def dual (O : Subring (Clf q)) (L : Set (Clf q)) : Set (Clf q) := {z | ∀ l ∈ L, l * z ∈ O}

/-- `def:completable-cusp`: `x ∈ Vec(K)` is completable if there is `t ∈ Vec(O) = O ∩ Vec(K)`
with `t x ∈ O` and `x - x t x ∈ O`; `∞` is completable. -/
def Completable (O : Subring (Clf q)) : Option (Clf q) → Prop
  | none => True
  | some x => ∃ t ∈ Vec q, t ∈ O ∧ t * x ∈ O ∧ x - x * t * x ∈ O

open scoped Classical in
/-- The Möbius action `γ x = (a x + b)(c x + d)⁻¹` on `\widehat V` (`def:moebius`), with
`γ x = ∞` when `c x + d = 0`, `γ ∞ = a c⁻¹` (`= ∞` when `c = 0`). Inverses are `Ring.inverse`. -/
noncomputable def moeb (γ : Matrix (Fin 2) (Fin 2) (Clf q)) : Option (Clf q) → Option (Clf q)
  | none => if γ 1 0 = 0 then none else some (γ 0 0 * Ring.inverse (γ 1 0))
  | some x => if γ 1 0 * x + γ 1 1 = 0 then none
      else some ((γ 0 0 * x + γ 0 1) * Ring.inverse (γ 1 0 * x + γ 1 1))

theorem mem_dual_some (O : Subring (Clf q)) (x z : Clf q) :
    z ∈ dual q O (Lx q O (some x)) ↔ z ∈ O ∧ x * z ∈ O := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 1 ⟨0, zero_mem _, 1, one_mem _, by simp [chi]⟩
    · exact h x ⟨1, one_mem _, 0, zero_mem _, by simp [chi]⟩
  · rintro ⟨hz, hxz⟩ l ⟨o₁, ho₁, o₂, ho₂, rfl⟩
    simp only [chi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      add_mul, mul_assoc]
    exact add_mem (mul_mem ho₁ hxz) (mul_mem ho₂ hz)

theorem mem_dual_none (O : Subring (Clf q)) (z : Clf q) :
    z ∈ dual q O (Lx q O none) ↔ z ∈ O := by
  constructor
  · intro h
    simpa using h 1 ⟨1, one_mem _, 0, zero_mem _, by simp [chi]⟩
  · rintro hz l ⟨o₁, ho₁, o₂, ho₂, rfl⟩
    simp only [chi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      mul_zero, add_zero]
    exact mul_mem ho₁ hz

theorem transpose_vec_mul {x t : Clf q} (hx : x ∈ Vec q) (ht : t ∈ Vec q) :
    transpose q (x * t) = t * x := by
  rw [transpose_mul, transpose_vec q hx, transpose_vec q ht]

/-- The proof of `lem:completable` (2): `x` is completable iff some `t ∈ Vec(K)` has
`t, 1 - t x ∈ L_x^∨`. -/
theorem completable_some_iff {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
    {x : Clf q} (hx : x ∈ Vec q) :
    Completable q O (some x) ↔
      ∃ t ∈ Vec q, t ∈ dual q O (Lx q O (some x)) ∧ 1 - t * x ∈ dual q O (Lx q O (some x)) := by
  simp only [Completable, mem_dual_some]
  constructor
  · rintro ⟨t, ht, htO, htx, hxtx⟩
    refine ⟨t, ht, ⟨htO, ?_⟩, sub_mem (one_mem _) htx, ?_⟩
    · rw [← transpose_vec_mul q ht hx]; exact hO _ htx
    · rw [mul_sub, mul_one, ← mul_assoc]; exact hxtx
  · rintro ⟨t, ht, ⟨htO, hxt⟩, -, h2⟩
    refine ⟨t, ht, htO, ?_, ?_⟩
    · rw [← transpose_vec_mul q hx ht]; exact hO _ hxt
    · rw [mul_sub, mul_one, ← mul_assoc] at h2; exact h2

theorem zero_mem_monoid : (0 : Clf q) ∈ cliffordMonoid q := vec_mem_monoid q (zero_mem _)

theorem one_mem_SL2 (O : Subring (Clf q)) : InSL2 q O 1 := by
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem]
  · fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem_monoid]
  · simp [pseudodet]
  · simp [zero_mem]
  · simp [zero_mem]

/-- `lem:completable` (2). -/
theorem item_completing [Nontrivial (Clf q)] (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
    {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) (x : Option (Clf q))
    (hx : IsCusp q x) :
    Completable q O x ↔ ∃ A B : Matrix (Fin 2) (Fin 2) (Clf q), InSL2 q ⊤ A ∧ A * B = 1 ∧
      B * A = 1 ∧ A 0 0 = chi q x 0 ∧ A 1 0 = chi q x 1 ∧
      B 0 0 ∈ dual q O (Lx q O x) ∧ B 0 1 ∈ dual q O (Lx q O x) := by
  cases x with
  | none =>
    simp only [Completable, true_iff, mem_dual_none]
    exact ⟨1, 1, one_mem_SL2 q ⊤, mul_one 1, mul_one 1, by simp [chi], by simp [chi],
      by simp [one_mem], by simp [zero_mem]⟩
  | some x =>
    change x ∈ Vec q at hx
    rw [completable_some_iff q hO hx]
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      exact ⟨At q x t, AtInv q x t, At_mem q hU hx ht, At_mul_AtInv q x t, AtInv_mul_At q x t,
        by simp [At, chi], by simp [At, chi], by simpa [AtInv] using h1,
        by simpa [AtInv] using h2⟩
    · rintro ⟨A, B, hA, hAB, hBA, h0, h1, hB0, hB1⟩
      obtain ⟨hd, hAe⟩ := eq_At q hA (x := x) (by simpa [chi] using h0) (by simpa [chi] using h1)
      have hBe : B = AtInv q x (A 1 1) := by
        calc B = B * (At q x (A 1 1) * AtInv q x (A 1 1)) := by rw [At_mul_AtInv, mul_one]
          _ = (B * A) * AtInv q x (A 1 1) := by rw [← hAe, mul_assoc]
          _ = _ := by rw [hBA, one_mul]
      rw [hBe] at hB0 hB1
      exact ⟨A 1 1, hd, by simpa [AtInv] using hB0, by simpa [AtInv] using hB1⟩


/-! ### Item (3): the cocycle `γ χ_x = χ_{γx} u` -/

theorem inverse_eq_of_mul_eq_one' {g h : Clf q} (hu : IsUnit g) (h1 : h * g = 1) :
    Ring.inverse g = h := by
  calc Ring.inverse g = (h * g) * Ring.inverse g := by rw [h1, one_mul]
    _ = h := by rw [mul_assoc, Ring.mul_inverse_cancel g hu, mul_one]

theorem mem_group {u : Clf q} (hm : u ∈ cliffordMonoid q) (hu : IsUnit u) :
    u ∈ cliffordGroup q :=
  Submonoid.mem_inf.2 ⟨hm, (IsUnit.mem_submonoid_iff u).2 hu⟩

theorem group_mem_monoid {u : Clf q} (hu : u ∈ cliffordGroup q) : u ∈ cliffordMonoid q :=
  (Submonoid.mem_inf.1 hu).1

theorem group_isUnit {u : Clf q} (hu : u ∈ cliffordGroup q) : IsUnit u :=
  (IsUnit.mem_submonoid_iff u).1 (Submonoid.mem_inf.1 hu).2

section Cocycle

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]
  (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x)
include hU

/-- For `γ ∈ SL_2` with `c ≠ 0` (proof of `lem:completable` (3)): `w = c⁻¹ d ∈ Vec(K)`,
`(a w - b) c^* = 1`, and `a c⁻¹ ∈ Vec(K)`. -/
theorem c_ne_zero_facts {O : Subring (Clf q)} {γ : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hγ : InSL2 q O γ) (hc0 : γ 1 0 ≠ 0) :
    IsUnit (γ 1 0) ∧ Ring.inverse (γ 1 0) * γ 1 1 ∈ Vec q ∧
      γ 0 0 * Ring.inverse (γ 1 0) * γ 1 1 - γ 0 1 = transpose q (Ring.inverse (γ 1 0)) ∧
      γ 0 0 * Ring.inverse (γ 1 0) ∈ Vec q := by
  obtain ⟨-, hm, hΔ, hab, hdc⟩ := hγ
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set d := γ 1 1
  have hcu : IsUnit c := hU c (hm 1 0) hc0
  set ci := Ring.inverse c
  have hci : ci ∈ cliffordMonoid q := inverse_mem_monoid q (hm 1 0) hcu
  have hT := transpose_inverse q hcu
  have hw : ci * d ∈ Vec q := by
    have e : ci * d = ci * (d * transpose q c) * transpose q ci := by
      rw [mul_assoc, mul_assoc, hT.2, mul_one]
    rw [e]
    exact hci.2 _ hdc
  have hd : d = c * (ci * d) := by rw [← mul_assoc, Ring.mul_inverse_cancel c hcu, one_mul]
  have hΔ' : a * transpose q d - b * transpose q c = 1 := hΔ
  have h2 : (a * (ci * d) - b) * transpose q c = 1 := by
    rw [← hΔ', sub_mul]
    congr 1
    conv_rhs => rw [hd]
    rw [transpose_mul, transpose_vec q hw, mul_assoc]
  have h2' : a * (ci * d) - b = transpose q ci := by
    rw [← inverse_transpose q hcu]
    exact (inverse_eq_of_mul_eq_one' q (isUnit_transpose q hcu) h2).symm
  refine ⟨hcu, hw, by rw [mul_assoc]; exact h2', ?_⟩
  have hb : b = a * (ci * d) - transpose q ci := by rw [← h2']; abel
  have e : a * ci = a * (ci * d) * transpose q a - a * transpose q b := by
    rw [hb, map_sub, transpose_transpose, transpose_mul, transpose_vec q hw]
    noncomm_ring
  rw [e]
  exact sub_mem ((hm 0 0).2 _ hw) hab

/-- `lem:completable` (3), existence part, in components. -/
theorem cocycle_exists {O : Subring (Clf q)} {γ : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hγ : InSL2 q O γ) (x : Option (Clf q)) (hx : IsCusp q x) :
    IsCusp q (moeb q γ x) ∧ ∃ u ∈ cliffordGroup q,
      γ 0 0 * chi q x 0 + γ 0 1 * chi q x 1 = chi q (moeb q γ x) 0 * u ∧
      γ 1 0 * chi q x 0 + γ 1 1 * chi q x 1 = chi q (moeb q γ x) 1 * u := by
  have hm := hγ.2.1
  have hΔ := hγ.2.2.1
  have hab := hγ.2.2.2.1
  cases x with
  | none =>
    simp only [moeb]
    split_ifs with hc
    · refine ⟨trivial, γ 0 0, mem_group q (hm 0 0) (hU _ (hm 0 0) ?_), by simp [chi],
        by simp [chi, hc]⟩
      intro ha
      rw [pseudodet, ha, hc] at hΔ
      simp at hΔ
    · obtain ⟨hcu, -, -, hac⟩ := c_ne_zero_facts q hU hγ hc
      refine ⟨hac, γ 1 0, mem_group q (hm 1 0) hcu, ?_, by simp [chi]⟩
      simp [chi, mul_assoc, Ring.inverse_mul_cancel _ hcu]
  | some x =>
    change x ∈ Vec q at hx
    simp only [moeb]
    split_ifs with h0
    · -- `c x + d = 0`, `γ x = ∞`, `u = a x + b = -(c^*)⁻¹`
      have hc : γ 1 0 ≠ 0 := by
        intro hc
        rw [hc, zero_mul, zero_add] at h0
        rw [pseudodet, hc, h0] at hΔ
        simp at hΔ
      obtain ⟨hcu, hw, h2, -⟩ := c_ne_zero_facts q hU hγ hc
      have hxw : x = -(Ring.inverse (γ 1 0) * γ 1 1) := by
        have : Ring.inverse (γ 1 0) * (γ 1 0 * x + γ 1 1) = 0 := by rw [h0, mul_zero]
        rw [mul_add, ← mul_assoc, Ring.inverse_mul_cancel _ hcu, one_mul] at this
        exact eq_neg_of_add_eq_zero_left this
      have hu : γ 0 0 * x + γ 0 1 = -transpose q (Ring.inverse (γ 1 0)) := by
        rw [← h2, hxw]; noncomm_ring
      have hci := inverse_mem_monoid q (hm 1 0) hcu
      have hciu : IsUnit (Ring.inverse (γ 1 0)) := hcu.ringInverse
      refine ⟨trivial, γ 0 0 * x + γ 0 1, ?_, by simp [chi], by simp [chi, h0]⟩
      rw [hu]
      exact mem_group q (neg_mem_monoid q (transpose_mem_monoid q hci hciu))
        (isUnit_transpose q hciu).neg
    · set u := γ 1 0 * x + γ 1 1 with hu_def
      have humon : u ∈ cliffordMonoid q := by
        by_cases hc : γ 1 0 = 0
        · rw [hu_def, hc, zero_mul, zero_add]; exact hm 1 1
        · obtain ⟨hcu, hw, -, -⟩ := c_ne_zero_facts q hU hγ hc
          have : u = γ 1 0 * (x + Ring.inverse (γ 1 0) * γ 1 1) := by
            rw [hu_def, mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
          rw [this]
          exact mul_mem (hm 1 0) (vec_mem_monoid q (add_mem hx hw))
      have huu : IsUnit u := hU u humon h0
      refine ⟨?_, u, mem_group q humon huu, ?_, by simp [chi, hu_def]⟩
      · change (γ 0 0 * x + γ 0 1) * Ring.inverse u ∈ Vec q
        by_cases hc : γ 1 0 = 0
        · have hud : u = γ 1 1 := by rw [hu_def, hc, zero_mul, zero_add]
          have had : γ 0 0 * transpose q (γ 1 1) = 1 := by
            rw [pseudodet, hc, map_zero, mul_zero, sub_zero] at hΔ; exact hΔ
          have hda : γ 1 1 * transpose q (γ 0 0) = 1 := by
            have := congrArg (transpose q) had
            rwa [transpose_mul, transpose_transpose, transpose_one] at this
          rw [hud, inverse_eq_of_mul_eq_one q (hud ▸ huu) hda, add_mul]
          refine add_mem ((hm 0 0).2 _ hx) ?_
          have := transpose_mem_Vec q hab
          rwa [transpose_mul, transpose_transpose] at this
        · obtain ⟨hcu, hw, h2, hac⟩ := c_ne_zero_facts q hU hγ hc
          set ci := Ring.inverse (γ 1 0)
          set w := ci * γ 1 1
          have hxw0 : x + w ≠ 0 := by
            intro h
            apply h0
            rw [hu_def, show γ 1 0 * x + γ 1 1 = γ 1 0 * (x + w) by
              rw [mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul], h, mul_zero]
          have hxwu : IsUnit (x + w) := hU _ (vec_mem_monoid q (add_mem hx hw)) hxw0
          set z := Ring.inverse (x + w)
          have hz : z ∈ Vec q := inverse_mem_Vec q (add_mem hx hw) hxwu
          have hinv : Ring.inverse u = z * ci := by
            apply inverse_eq_of_mul_eq_one q huu
            rw [hu_def, show γ 1 0 * x + γ 1 1 = γ 1 0 * (x + w) by
              rw [mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]]
            rw [mul_assoc, ← mul_assoc (x + w), Ring.mul_inverse_cancel _ hxwu, one_mul,
              Ring.mul_inverse_cancel _ hcu]
          have e : (γ 0 0 * x + γ 0 1) * Ring.inverse u =
              γ 0 0 * ci - transpose q ci * z * transpose q (transpose q ci) := by
            rw [hinv, transpose_transpose,
              show γ 0 0 * x + γ 0 1 = γ 0 0 * (x + w) - transpose q ci by
                rw [← h2]; noncomm_ring]
            rw [sub_mul, mul_assoc, ← mul_assoc (x + w), Ring.mul_inverse_cancel _ hxwu, one_mul,
              ← mul_assoc (transpose q ci)]
          rw [e]
          have hci := inverse_mem_monoid q (hm 1 0) hcu
          exact sub_mem hac
            ((transpose_mem_monoid q hci hcu.ringInverse).2 _ hz)
      · simp [chi, mul_assoc, Ring.inverse_mul_cancel _ huu]

end Cocycle

theorem mulVec_eq_iff (γ : Matrix (Fin 2) (Fin 2) (Clf q)) (v w : Fin 2 → Clf q) (u : Clf q) :
    Matrix.mulVec γ v = (fun i => w i * u) ↔
      γ 0 0 * v 0 + γ 0 1 * v 1 = w 0 * u ∧ γ 1 0 * v 0 + γ 1 1 * v 1 = w 1 * u := by
  constructor
  · intro h
    exact ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- `lem:completable` (3), second part: if `γ v = v' u` with `γ ∈ SL_2(O)`, then
`O v₀ + O v₁ = (O v'₀ + O v'₁) u`. -/
theorem Lcol_eq [Module.Finite F (Clf q)] {O : Subring (Clf q)}
    (hO : ∀ z ∈ O, transpose q z ∈ O) {γ : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hγ : InSL2 q O γ) {v v' : Fin 2 → Clf q} {u : Clf q}
    (E0 : γ 0 0 * v 0 + γ 0 1 * v 1 = v' 0 * u) (E1 : γ 1 0 * v 0 + γ 1 1 * v 1 = v' 1 * u) :
    Lcol q O v = (· * u) '' Lcol q O v' := by
  obtain ⟨e1, e2, e3, e4⟩ := sl2_adj_mul_entries q hγ
  have hO' := hγ.1
  ext z
  constructor
  · rintro ⟨o₁, ho₁, o₂, ho₂, rfl⟩
    have hv0 : v 0 = transpose q (γ 1 1) * (v' 0 * u) - transpose q (γ 0 1) * (v' 1 * u) := by
      rw [← E0, ← E1]
      calc v 0 = (transpose q (γ 1 1) * γ 0 0 - transpose q (γ 0 1) * γ 1 0) * v 0 +
            (transpose q (γ 1 1) * γ 0 1 - transpose q (γ 0 1) * γ 1 1) * v 1 := by
            rw [e1, e2, one_mul, zero_mul, add_zero]
        _ = _ := by noncomm_ring
    have hv1 : v 1 = transpose q (γ 0 0) * (v' 1 * u) - transpose q (γ 1 0) * (v' 0 * u) := by
      rw [← E0, ← E1]
      calc v 1 = (transpose q (γ 0 0) * γ 1 0 - transpose q (γ 1 0) * γ 0 0) * v 0 +
            (transpose q (γ 0 0) * γ 1 1 - transpose q (γ 1 0) * γ 0 1) * v 1 := by
            rw [e3, e4, one_mul, zero_mul, zero_add]
        _ = _ := by noncomm_ring
    refine ⟨(o₁ * transpose q (γ 1 1) - o₂ * transpose q (γ 1 0)) * v' 0 +
      (o₂ * transpose q (γ 0 0) - o₁ * transpose q (γ 0 1)) * v' 1,
      ⟨_, sub_mem (mul_mem ho₁ (hO _ (hO' 1 1))) (mul_mem ho₂ (hO _ (hO' 1 0))),
        _, sub_mem (mul_mem ho₂ (hO _ (hO' 0 0))) (mul_mem ho₁ (hO _ (hO' 0 1))), rfl⟩, ?_⟩
    simp only
    rw [hv0, hv1]
    noncomm_ring
  · rintro ⟨l, ⟨o₁, ho₁, o₂, ho₂, rfl⟩, rfl⟩
    refine ⟨o₁ * γ 0 0 + o₂ * γ 1 0, add_mem (mul_mem ho₁ (hO' 0 0)) (mul_mem ho₂ (hO' 1 0)),
      o₁ * γ 0 1 + o₂ * γ 1 1, add_mem (mul_mem ho₁ (hO' 0 1)) (mul_mem ho₂ (hO' 1 1)), ?_⟩
    calc (o₁ * v' 0 + o₂ * v' 1) * u = o₁ * (v' 0 * u) + o₂ * (v' 1 * u) := by noncomm_ring
      _ = _ := by rw [← E0, ← E1]; noncomm_ring

/-! ### Item (4): invariance of completability -/

/-- Core of `lem:completable` (4): from a row `(r₁, r₂)` with entries in `L_x^∨` and
`r₁ χ_x,₀ + r₂ χ_x,₁ = 1`, and the cocycle `γ χ_x = χ_y u`, the row
`u (r₁, r₂) Adj(γ)` completes `y`, provided its first entry is a vector. -/
theorem completable_of_row [Module.Finite F (Clf q)] {O : Subring (Clf q)}
    (hO : ∀ z ∈ O, transpose q z ∈ O) {γ : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hγ : InSL2 q O γ) {x : Option (Clf q)} {y : Clf q} (hy : y ∈ Vec q) {u : Clf q}
    (hu : IsUnit u)
    (E0 : γ 0 0 * chi q x 0 + γ 0 1 * chi q x 1 = chi q (some y) 0 * u)
    (E1 : γ 1 0 * chi q x 0 + γ 1 1 * chi q x 1 = chi q (some y) 1 * u)
    {r₁ r₂ : Clf q} (hr₁ : r₁ ∈ dual q O (Lx q O x)) (hr₂ : r₂ ∈ dual q O (Lx q O x))
    (hr : r₁ * chi q x 0 + r₂ * chi q x 1 = 1)
    (hvec : u * (r₁ * transpose q (γ 1 1) - r₂ * transpose q (γ 1 0)) ∈ Vec q) :
    Completable q O (some y) := by
  obtain ⟨e1, e2, e3, e4⟩ := sl2_adj_mul_entries q hγ
  have hO' := hγ.1
  have hL := Lcol_eq q hO hγ E0 E1
  set k := r₁ * transpose q (γ 1 1) - r₂ * transpose q (γ 1 0)
  set m := r₂ * transpose q (γ 0 0) - r₁ * transpose q (γ 0 1)
  have hdual : ∀ α β : Clf q, α ∈ O → β ∈ O →
      u * (r₁ * α + r₂ * β) ∈ dual q O (Lx q O (some y)) := by
    intro α β hα hβ l hl
    have hlu : l * u ∈ Lx q O x := by
      change l * u ∈ Lcol q O (chi q x)
      rw [hL]; exact ⟨l, hl, rfl⟩
    have e : l * (u * (r₁ * α + r₂ * β)) = (l * u * r₁) * α + (l * u * r₂) * β := by noncomm_ring
    rw [e]
    exact add_mem (mul_mem (hr₁ _ hlu) hα) (mul_mem (hr₂ _ hlu) hβ)
  have hk : u * k ∈ dual q O (Lx q O (some y)) := by
    have := hdual (transpose q (γ 1 1)) (-transpose q (γ 1 0)) (hO _ (hO' 1 1))
      (neg_mem (hO _ (hO' 1 0)))
    simpa [k, sub_eq_add_neg] using this
  have hm' : u * m ∈ dual q O (Lx q O (some y)) := by
    have := hdual (-transpose q (γ 0 1)) (transpose q (γ 0 0)) (neg_mem (hO _ (hO' 0 1)))
      (hO _ (hO' 0 0))
    have e : r₁ * -transpose q (γ 0 1) + r₂ * transpose q (γ 0 0) = m := by
      simp only [m, mul_neg]; abel
    rwa [e] at this
  have he : (k * y + m) * u = 1 := by
    have E0' : γ 0 0 * chi q x 0 + γ 0 1 * chi q x 1 = y * u := E0
    have E1' : γ 1 0 * chi q x 0 + γ 1 1 * chi q x 1 = u := by rw [E1]; exact one_mul u
    calc (k * y + m) * u = k * (y * u) + m * u := by noncomm_ring
      _ = k * (γ 0 0 * chi q x 0 + γ 0 1 * chi q x 1) +
          m * (γ 1 0 * chi q x 0 + γ 1 1 * chi q x 1) := by rw [E0', E1']
      _ = r₁ * ((transpose q (γ 1 1) * γ 0 0 - transpose q (γ 0 1) * γ 1 0) * chi q x 0 +
            (transpose q (γ 1 1) * γ 0 1 - transpose q (γ 0 1) * γ 1 1) * chi q x 1) +
          r₂ * ((transpose q (γ 0 0) * γ 1 0 - transpose q (γ 1 0) * γ 0 0) * chi q x 0 +
            (transpose q (γ 0 0) * γ 1 1 - transpose q (γ 1 0) * γ 0 1) * chi q x 1) := by
          simp only [k, m]; noncomm_ring
      _ = 1 := by
          rw [e1, e2, e3, e4]; simp only [one_mul, zero_mul, add_zero, zero_add]; exact hr
  have hinv : Ring.inverse u = k * y + m := inverse_eq_of_mul_eq_one' q hu he
  have hs : 1 - u * k * y = u * m := by
    have : u * (k * y + m) = 1 := by rw [← hinv]; exact Ring.mul_inverse_cancel u hu
    rw [← this]; noncomm_ring
  rw [completable_some_iff q hO hy]
  exact ⟨u * k, hvec, hk, by rw [hs]; exact hm'⟩

/-- `lem:completable` (4). -/
theorem item_invariant [Nontrivial (Clf q)] [Module.Finite F (Clf q)]
    (hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x) {O : Subring (Clf q)}
    (hO : ∀ z ∈ O, transpose q z ∈ O) {γ : Matrix (Fin 2) (Fin 2) (Clf q)}
    (hγ : InSL2 q O γ) (x : Option (Clf q)) (hx : IsCusp q x) (hc : Completable q O x) :
    Completable q O (moeb q γ x) := by
  obtain ⟨hy, u, hu, E0, E1⟩ := cocycle_exists q hU hγ x hx
  generalize moeb q γ x = y at hy E0 E1 ⊢
  cases y with
  | none => trivial
  | some y =>
    change y ∈ Vec q at hy
    have huu := group_isUnit q hu
    have hdc := hγ.2.2.2.2
    cases x with
    | none =>
      have hu' : u = γ 1 0 := by
        have : γ 1 0 * 1 + γ 1 1 * 0 = 1 * u := E1
        rw [mul_one, mul_zero, add_zero, one_mul] at this
        exact this.symm
      refine completable_of_row q hO hγ hy huu E0 E1 (r₁ := 1) (r₂ := 0)
        ((mem_dual_none q O 1).2 (one_mem _)) ((mem_dual_none q O 0).2 (zero_mem _))
        (by simp [chi]) ?_
      rw [one_mul, zero_mul, sub_zero, hu']
      have := transpose_mem_Vec q hdc
      rwa [transpose_mul, transpose_transpose] at this
    | some x =>
      change x ∈ Vec q at hx
      obtain ⟨t, ht, h1, h2⟩ := (completable_some_iff q hO hx).1 hc
      have hu' : u = γ 1 0 * x + γ 1 1 := by
        have : γ 1 0 * x + γ 1 1 * 1 = 1 * u := E1
        rw [mul_one, one_mul] at this
        exact this.symm
      refine completable_of_row q hO hγ hy huu E0 E1 h1 h2 (by simp [chi]) ?_
      have e : u * (t * transpose q (γ 1 1) - (1 - t * x) * transpose q (γ 1 0)) =
          u * t * transpose q u -
            (γ 1 0 * x * transpose q (γ 1 0) + γ 1 1 * transpose q (γ 1 0)) := by
        conv_rhs => rw [hu']
        rw [map_add, transpose_mul, transpose_vec q hx]
        conv_lhs => rw [hu']
        noncomm_ring
      rw [e]
      exact sub_mem ((group_mem_monoid q hu).2 _ ht)
        (add_mem ((hγ.2.1 1 0).2 _ hx) hdc)

/-- `lem:completable` (`cliff-revised-revision-01-auto.tex`, L4861-4869, in `sec:cusps`
(L4786), with `χ_x`, `L_x` at L4843, `L^∨` at L4844, the Clifford group `K^×` of
`def:cuspidal-class-set` (L4847-4850) and `def:completable-cusp` (L4855-4858)):

"Let `O` be closed under the Clifford conjugations.
(1) For `x, t ∈ Vec(K)` the matrix `A_t = (x, xt-1; 1, t)` lies in `SL_2(K)`, its inverse is
`(t, 1-tx; -1, x)`, and every element of `SL_2(K)` with first column `χ_x` is of this form.
(2) A cusp `x ∈ \widehat V` is completable if and only if there is `A ∈ SL_2(K)` with first
column `χ_x` such that the entries of the first row of `A⁻¹` lie in `L_x^∨`.
(3) For `γ ∈ SL_2(O)` and `x ∈ \widehat V` we have `γ χ_x = χ_{γx} u` for some `u ∈ K^×`, and
then `L_x = L_{γx} u`.
(4) If `x` is completable and `γ ∈ SL_2(O)`, then `γ x` is completable."

Formalization (`Clf q = CliffordAlgebra (-q)`, the paper's `v² = -q(v)` convention):
* `K = Clf(W,q)` over a field `F` with `Clf q` finite over `F`.
* Cusps are `Option (Clf q)` with `none = ∞` and `IsCusp` (`x ∈ Vec(K)`); `chi`, `Lx`, `dual`,
  `Completable` and the Möbius action `moeb` are as defined above. `Lx` and `dual` are subsets
  of `K` (the left `O`-ideal `O x + O` and `{z : L z ⊆ O}`).
* Statement (1) is the first two conjuncts; (2) the third, with `A⁻¹` a two-sided inverse `B`;
  (3) the fourth: `γ x` is again a cusp, a `u ∈ cliffordGroup q` (`defn:CliffordGroup`) exists,
  and `L_x = L_{γx} u` holds for every `u` with `γ χ_x = χ_{γx} u`; (4) the fifth.

Divergences:
* The paper's `K = Clf(q) ⊗ ℚ` for positive definite `q` is generalized to a field `F`; positive
  definiteness is replaced by strong anisotropy (`def:strongly-anisotropic`, via a functional
  `ρ` with `ρ 1 = 1`, as in `just_need_two`), used only to invert nonzero elements of the
  Clifford monoid (the paper's `prop:anisotropic`) and to get `1 ≠ 0`.
* `SL_2(K)` is `InSL2 q ⊤`, i.e. the description `eqn:simple-defn` of `thm:gl2-short` at
  `Δ = 1` (entries in `K^mon`, `Δ = 1`, `ab^*, dc^* ∈ Vec`), which is what the printed proof
  uses; `def:gl2` itself is not used. `SL_2(O)` is `InSL2 q O` (`SL_2(K) ∩ M_2(O)`, L464),
  taken directly rather than as `SL_2(ℂ_n) ∩ M_2(O)`.
* `O` is any subring of `K` (not necessarily an order); "closed under the Clifford
  conjugations" is `hO`; only closure under the transpose `*` is used.
* The Möbius action is the formula of `def:moebius`, `γ x = (ax+b)(cx+d)⁻¹` (`∞` when
  `cx+d = 0`), `γ∞ = ac⁻¹` (`∞` when `c = 0`), with `Ring.inverse`; that `γ x ∈ Vec(K)` is
  proved here (the paper takes it from §4).
* (3) is proved for `γ ∈ SL_2(O)`; `PSL_2` plays no role. -/
theorem lem_completable [Module.Finite F (Clf q)] (ρ : Clf q →ₗ[F] F) (hρ : ρ 1 = 1)
    (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ) (O : Subring (Clf q))
    (hO : ∀ z ∈ O, transpose q z ∈ O ∧ bar q z ∈ O ∧ parity q z ∈ O) :
    (∀ x ∈ Vec q, ∀ t ∈ Vec q, InSL2 q ⊤ (At q x t) ∧ At q x t * AtInv q x t = 1 ∧
      AtInv q x t * At q x t = 1) ∧
    (∀ x ∈ Vec q, ∀ A : Matrix (Fin 2) (Fin 2) (Clf q), InSL2 q ⊤ A → A 0 0 = x → A 1 0 = 1 →
      ∃ t ∈ Vec q, A = At q x t) ∧
    (∀ x : Option (Clf q), IsCusp q x →
      (Completable q O x ↔ ∃ A B : Matrix (Fin 2) (Fin 2) (Clf q), InSL2 q ⊤ A ∧ A * B = 1 ∧
        B * A = 1 ∧ A 0 0 = chi q x 0 ∧ A 1 0 = chi q x 1 ∧
        B 0 0 ∈ dual q O (Lx q O x) ∧ B 0 1 ∈ dual q O (Lx q O x))) ∧
    (∀ γ : Matrix (Fin 2) (Fin 2) (Clf q), InSL2 q O γ → ∀ x : Option (Clf q), IsCusp q x →
      IsCusp q (moeb q γ x) ∧
      (∃ u ∈ cliffordGroup q, Matrix.mulVec γ (chi q x) = fun i => chi q (moeb q γ x) i * u) ∧
      ∀ u : Clf q, Matrix.mulVec γ (chi q x) = (fun i => chi q (moeb q γ x) i * u) →
        Lx q O x = (· * u) '' Lx q O (moeb q γ x)) ∧
    (∀ γ : Matrix (Fin 2) (Fin 2) (Clf q), InSL2 q O γ → ∀ x : Option (Clf q), IsCusp q x →
      Completable q O x → Completable q O (moeb q γ x)) := by
  have : Nontrivial (Clf q) := ⟨⟨1, 0, fun h => by
    have := congrArg ρ h
    rw [hρ, map_zero] at this
    exact one_ne_zero this⟩⟩
  have hU : ∀ x ∈ cliffordMonoid q, x ≠ 0 → IsUnit x := fun x hx hx0 =>
    isUnit_of_mem_cliffordMonoid q ρ hρ hq hx hx0
  have hOt : ∀ z ∈ O, transpose q z ∈ O := fun z hz => (hO z hz).1
  refine ⟨fun x hx t ht => ⟨At_mem q hU hx ht, At_mul_AtInv q x t, AtInv_mul_At q x t⟩,
    fun x _ A hA h0 h1 => ?_, fun x hx => item_completing q hU hOt x hx,
    fun γ hγ x hx => ?_, fun γ hγ x hx hc => item_invariant q hU hOt hγ x hx hc⟩
  · obtain ⟨hd, he⟩ := eq_At q hA h0 h1
    exact ⟨_, hd, he⟩
  · obtain ⟨hy, u, hu, E0, E1⟩ := cocycle_exists q hU hγ x hx
    refine ⟨hy, ⟨u, hu, (mulVec_eq_iff q _ _ _ _).2 ⟨E0, E1⟩⟩, fun u' hu' => ?_⟩
    obtain ⟨F0, F1⟩ := (mulVec_eq_iff q _ _ _ _).1 hu'
    exact Lcol_eq q hOt hγ F0 F1

end CliffAuto.Cusps
