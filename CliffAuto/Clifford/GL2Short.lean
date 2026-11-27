import CliffAuto.Clifford.GLGroup
import CliffAuto.Clifford.L1863

/-!
# `thm:gl2-short`: the short description of the Clifford `GL_2`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:gl2-short` at lines 1878-1890 (proof at L1907-2019). Main declaration:
`CliffAuto.Clifford.thm_gl2_short`; the right-hand side of `eqn:simple-defn` is `gl2sShort`, and
`def:gl2` is `glgGL2` (`GLGroup.lean`).

## Structure

* Short ⇒ long (`gl2s_short_to_long`): items (1)-(6) of `def:gl2`. Items (5) and (6) use the
  algebraic cores `gl2_item5_core`, `gl2_item6_a_eq_zero_core`, `gl2_item6_core` (`GL2.lean`);
  `eqn:small` is `gl2s_small`; `c^* a, d^* b ∈ Vec(C)` are the steps `B1`, `B2`. Item (4) is
  derived directly from `eqn:small` applied to `(ā, c̄)` and `(b̄, d̄)`, which is what the
  paper's "apply `eqn:small` to `Y`" amounts to.
* Long ⇒ short (`gl2s_long_subset`): as in the paper, `g^{-1} = Δ^{-1} Adj(g) ∈ GL_2(C)`
  (`glg_inv_spec`, `lem:gl-is-group`) gives `nrd(a^*) ∈ R`, `b^* a', d^* c' ∈ Vec(C)`
  (`gl2s_inv_facts`); the identity of item (6) then gives `a ∈ C^mon` (`gl2s_mon_00`); `b, c, d`
  follow from `gS, Sg, SgS` with `S = (0 -1; 1 0) ∈ GL_2(C)`; finally `ab^*, dc^* ∈ Vec(C)`.
* The two-sided inverse is `glg_inv_spec`.

Cancellations: `Vec(C)` is saturated (`mem_Vec_of_smul_mem`, `L1863.lean`); `R = R·1 ⊆ C` is
saturated by `gl2s_mem_one_of_smul_mem`, through `y ∈ R ↔ y ∈ Vec(C) ∧ ȳ = y`, which uses
`2 ≠ 0`. Together these replace `lem:int-domain-module` with the direct summands `R`, `Vec(C)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W)

/-! ### Elementary facts on `Vec(C)`, `R ⊆ C` and the Clifford monoid -/

theorem gl2s_transpose_of_mem_Vec {v : Clf q} (hv : v ∈ Vec q) : transpose q v = v := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q v).mp hv
  simp only [map_add, transpose_algebraMap, transpose_ι]

theorem gl2s_neg_mem_mon {x : Clf q} (hx : x ∈ cliffordMonoid q) : -x ∈ cliffordMonoid q := by
  obtain ⟨⟨r, hr⟩, hv⟩ := hx
  refine ⟨⟨r, ?_⟩, fun v hv' => ?_⟩
  · change -x * bar q (-x) = _
    rw [map_neg, neg_mul_neg]; exact hr
  · rw [map_neg, neg_mul, neg_mul_neg]; exact hv v hv'

theorem gl2s_parity_mem_mon {x : Clf q} (hx : x ∈ cliffordMonoid q) :
    parity q x ∈ cliffordMonoid q := by
  obtain ⟨⟨r, hr⟩, hv⟩ := hx
  refine ⟨⟨r, ?_⟩, fun v hv' => ?_⟩
  · change parity q x * bar q (parity q x) = _
    rw [bar_parity, ← parity_bar, ← map_mul]
    change parity q (nrd q x) = _
    rw [hr, AlgHom.commutes]
  · have h := parity_mem_Vec q (hv _ (parity_mem_Vec q hv'))
    rwa [map_mul, map_mul, parity_parity, parity_transpose, ← transpose_parity] at h

section Domain

variable [IsDomain R] [Module.Free R W] [Module.Finite R W]

omit [Module.Finite R W] in
theorem gl2s_mem_one_iff (h2 : (2 : R) ≠ 0) (y : Clf q) :
    y ∈ (1 : Submodule R (Clf q)) ↔ y ∈ Vec q ∧ bar q y = y := by
  constructor
  · intro hy
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    exact ⟨algebraMap_mem_Vec q r, bar_algebraMap q r⟩
  · rintro ⟨hy, hb⟩
    obtain ⟨r, w, rfl⟩ := (mem_Vec_iff q y).mp hy
    rw [map_add, bar_algebraMap, bar_ι] at hb
    have h : (2 : R) • clfι q w = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp (add_left_cancel hb)
    rw [smul_eq_zero] at h
    rw [h.resolve_left h2, add_zero]
    exact Submodule.mem_one.mpr ⟨r, rfl⟩

theorem gl2s_mem_one_of_smul_mem (h2 : (2 : R) ≠ 0) {c : R} (hc : c ≠ 0) {y : Clf q}
    (h : c • y ∈ (1 : Submodule R (Clf q))) : y ∈ (1 : Submodule R (Clf q)) := by
  rw [gl2s_mem_one_iff q h2] at h ⊢
  refine ⟨mem_Vec_of_smul_mem q hc h.1, ?_⟩
  have e : c • (bar q y - y) = 0 := by rw [smul_sub, ← map_smul, h.2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hc)

end Domain

/-- Strong anisotropy: a nonzero element of `C^mon` has nonzero norm `nrd(x) ∈ R`. -/
theorem gl2s_nrd_ne_zero (ρ : Clf q →ₗ[R] R) (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
    {x : Clf q} (hx : x ∈ cliffordMonoid q) (hx0 : x ≠ 0) :
    ∃ n : R, n ≠ 0 ∧ nrd q x = algebraMap R (Clf q) n := by
  obtain ⟨⟨n, hn⟩, -⟩ := hx
  refine ⟨n, fun h0 => hx0 (hq _ ?_), hn⟩
  rw [CliffAuto.Orders.bigForm_apply]
  change ρ (nrd q x) = 0
  rw [hn, h0, map_zero, map_zero]

section Mon

variable [IsDomain R] [Module.Free R W] [Module.Finite R W] (h2 : (2 : R) ≠ 0)
  (ρ : Clf q →ₗ[R] R) (hρ : ρ 1 = 1) (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
include h2 hρ hq

theorem gl2s_transpose_mem_mon {x : Clf q} (hx : x ∈ cliffordMonoid q) :
    transpose q x ∈ cliffordMonoid q :=
  transpose_mem_cliffordMonoid q h2 ρ hρ hq hx

theorem gl2s_bar_mem_mon {x : Clf q} (hx : x ∈ cliffordMonoid q) :
    bar q x ∈ cliffordMonoid q :=
  gl2s_parity_mem_mon q (gl2s_transpose_mem_mon q h2 ρ hρ hq hx)

/-- `nrd(x^*) = x^* x' ∈ R` for `x ∈ C^mon`. -/
theorem gl2s_nrd_transpose {x : Clf q} (hx : x ∈ cliffordMonoid q) :
    ∃ n : R, transpose q x * parity q x = algebraMap R (Clf q) n := by
  obtain ⟨⟨n, hn⟩, -⟩ := gl2s_transpose_mem_mon q h2 ρ hρ hq hx
  exact ⟨n, by rw [← hn, nrd, bar_transpose]⟩

/-- `x̄ x ∈ R` for `x ∈ C^mon`. -/
theorem gl2s_bar_mul_self {x : Clf q} (hx : x ∈ cliffordMonoid q) :
    ∃ n : R, bar q x * x = algebraMap R (Clf q) n := by
  obtain ⟨n, hn⟩ := gl2s_nrd_transpose q h2 ρ hρ hq hx
  refine ⟨n, ?_⟩
  have := congrArg (parity q) hn
  rwa [map_mul, parity_transpose, parity_parity, AlgHom.commutes] at this

/-- `eqn:small`, in the form used twice in the proof: if `x, y ∈ C^mon` and `x y^* ∈ Vec(C)`,
then `x̄ y ∈ Vec(C)`. -/
theorem gl2s_small {x y : Clf q} (hy : y ∈ cliffordMonoid q)
    (hxy : x * transpose q y ∈ Vec q) : bar q x * y ∈ Vec q := by
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact (Vec q).zero_mem
  have hty := gl2s_transpose_mem_mon q h2 ρ hρ hq hy
  have hty0 : transpose q y ≠ 0 := fun h => hy0 (by
    rw [← transpose_transpose q y, h, map_zero])
  obtain ⟨n, hn0, hn⟩ := gl2s_nrd_ne_zero q ρ hq hty hty0
  have h := hty.2 _ (bar_mem_Vec q hxy)
  rw [bar_mul, bar_transpose, transpose_transpose] at h
  have e : transpose q y * (parity q y * bar q x) * y = n • (bar q x * y) := by
    rw [← algebraMap_mul_eq_smul, ← hn, nrd, bar_transpose]; simp only [mul_assoc]
  rw [e] at h
  exact mem_Vec_of_smul_mem q hn0 h

end Mon

theorem gl2s_unit_smul_mem_iff (P : Submodule R (Clf q)) (v : Rˣ) (y : Clf q) :
    (v : R) • y ∈ P ↔ y ∈ P := by
  have := Submodule.smul_mem_iff' P v (x := y)
  rwa [Units.smul_def] at this

theorem gl2s_mem_one_iff_isScalar (y : Clf q) :
    y ∈ (1 : Submodule R (Clf q)) ↔ IsScalar q y := by
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩

theorem gl2s_zero_mem_mon : (0 : Clf q) ∈ cliffordMonoid q :=
  ⟨⟨0, by simp [nrd]⟩, fun v _ => by simp⟩

/-! ### The short description implies `def:gl2` -/

section Forward

variable [IsDomain R] [Module.Free R W] [Module.Finite R W] (h2 : (2 : R) ≠ 0)
  (ρ : Clf q →ₗ[R] R) (hρ : ρ 1 = 1) (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
include h2 hρ hq

theorem gl2s_short_to_long {a b c d : Clf q} (ha : a ∈ cliffordMonoid q)
    (hb : b ∈ cliffordMonoid q) (hc : c ∈ cliffordMonoid q) (hd : d ∈ cliffordMonoid q)
    {u : Rˣ} (hΔ : a * transpose q d - b * transpose q c = algebraMap R (Clf q) (u : R))
    (hab : a * transpose q b ∈ Vec q) (hdc : d * transpose q c ∈ Vec q) :
    !![a, b; c, d] ∈ glgGL2 q := by
  -- item (2)
  have hab2 : a * transpose q b = b * transpose q a := by
    rw [← gl2s_transpose_of_mem_Vec q hab, transpose_mul, transpose_transpose]
  have hcd2 : c * transpose q d = d * transpose q c := by
    have := gl2s_transpose_of_mem_Vec q hdc
    rwa [transpose_mul, transpose_transpose] at this
  have hcdV : c * transpose q d ∈ Vec q := hcd2 ▸ hdc
  -- `eqn:small`: `ā b, d̄ c ∈ Vec(C)`
  have A1 : bar q a * b ∈ Vec q := gl2s_small q h2 ρ hρ hq hb hab
  have A2 : bar q d * c ∈ Vec q := gl2s_small q h2 ρ hρ hq hc hdc
  have A1' : bar q b * a ∈ Vec q := by
    have := bar_mem_Vec q A1; rwa [bar_mul, bar_bar] at this
  have A2' : bar q c * d ∈ Vec q := by
    have := bar_mem_Vec q A2; rwa [bar_mul, bar_bar] at this
  -- `Δ = Δ̄ = d' ā - c' b̄`
  have hΔ' : parity q d * bar q a - parity q c * bar q b = algebraMap R (Clf q) (u : R) := by
    have := congrArg (bar q) hΔ
    rwa [map_sub, bar_mul, bar_mul, bar_transpose, bar_transpose, bar_algebraMap] at this
  obtain ⟨na, hna⟩ := gl2s_bar_mul_self q h2 ρ hρ hq ha
  obtain ⟨nb, hnb⟩ := gl2s_bar_mul_self q h2 ρ hρ hq hb
  obtain ⟨nc, hnc⟩ := gl2s_nrd_transpose q h2 ρ hρ hq hc
  obtain ⟨nd, hnd⟩ := gl2s_nrd_transpose q h2 ρ hρ hq hd
  -- `c^* a, d^* b ∈ Vec(C)`
  have B1 : transpose q c * a ∈ Vec q := by
    have e : (u : R) • (transpose q c * a) =
        na • (transpose q c * parity q d) - nc • (bar q b * a) := by
      calc (u : R) • (transpose q c * a) = transpose q c * algebraMap R _ (u : R) * a := by
            rw [mul_algebraMap_eq_smul, smul_mul_assoc]
        _ = transpose q c * (parity q d * bar q a - parity q c * bar q b) * a := by rw [hΔ']
        _ = (transpose q c * parity q d) * (bar q a * a) -
            (transpose q c * parity q c) * (bar q b * a) := by
            simp only [mul_sub, sub_mul, mul_assoc]
        _ = _ := by rw [hna, hnc, mul_algebraMap_eq_smul, algebraMap_mul_eq_smul]
    rw [← gl2s_unit_smul_mem_iff q (Vec q) u, e]
    refine (Vec q).sub_mem ((Vec q).smul_mem _ ?_) ((Vec q).smul_mem _ A1')
    have := parity_mem_Vec q A2'
    rwa [map_mul, parity_bar] at this
  have B2 : transpose q d * b ∈ Vec q := by
    have e : (u : R) • (transpose q d * b) =
        nd • (bar q a * b) - nb • (transpose q d * parity q c) := by
      calc (u : R) • (transpose q d * b) = transpose q d * algebraMap R _ (u : R) * b := by
            rw [mul_algebraMap_eq_smul, smul_mul_assoc]
        _ = transpose q d * (parity q d * bar q a - parity q c * bar q b) * b := by rw [hΔ']
        _ = (transpose q d * parity q d) * (bar q a * b) -
            (transpose q d * parity q c) * (bar q b * b) := by
            simp only [mul_sub, sub_mul, mul_assoc]
        _ = _ := by rw [hnb, hnd, mul_algebraMap_eq_smul, algebraMap_mul_eq_smul]
    rw [← gl2s_unit_smul_mem_iff q (Vec q) u, e]
    refine (Vec q).sub_mem ((Vec q).smul_mem _ A1) ((Vec q).smul_mem _ ?_)
    have := parity_mem_Vec q A2
    rwa [map_mul, parity_bar] at this
  -- item (4)
  have hac : a * bar q c ∈ Vec q := by
    have h := gl2s_small q h2 ρ hρ hq (x := bar q a) (gl2s_bar_mem_mon q h2 ρ hρ hq hc) (by
      have := parity_mem_Vec q (transpose_mem_Vec q B1)
      rw [transpose_bar]
      rwa [transpose_mul, transpose_transpose, map_mul, parity_transpose] at this)
    rwa [bar_bar] at h
  have hbd : b * bar q d ∈ Vec q := by
    have h := gl2s_small q h2 ρ hρ hq (x := bar q b) (gl2s_bar_mem_mon q h2 ρ hρ hq hd) (by
      have := parity_mem_Vec q (transpose_mem_Vec q B2)
      rw [transpose_bar]
      rwa [transpose_mul, transpose_transpose, map_mul, parity_transpose] at this)
    rwa [bar_bar] at h
  -- nonvanishing of `nrd(x^*)` for `x ≠ 0`
  have hnrd : ∀ {x : Clf q}, x ∈ cliffordMonoid q → x ≠ 0 →
      ∃ n : R, n ≠ 0 ∧ nrd q (transpose q x) = algebraMap R (Clf q) n := fun {x} hx hx0 =>
    gl2s_nrd_ne_zero q ρ hq (gl2s_transpose_mem_mon q h2 ρ hρ hq hx) (fun h => hx0 (by
      rw [← transpose_transpose q x, h, map_zero]))
  -- item (5)
  have item5 : ∀ {x y : Clf q}, x * transpose q y ∈ Vec q → y ∈ cliffordMonoid q →
      ∀ z ∈ Vec q, x * z * bar q y + y * bar q z * bar q x ∈ (1 : Submodule R (Clf q)) := by
    intro x y hxy hy z hz
    by_cases hy0 : y = 0
    · rw [hy0]; simp
    obtain ⟨n, hn0, hn⟩ := hnrd hy hy0
    exact gl2s_mem_one_of_smul_mem q h2 hn0 (gl2_item5_core q hxy hy hn hz)
  -- item (6)
  have item6 : ∀ x ∈ Vec q, a * x * bar q d + b * bar q x * bar q c ∈ Vec q := by
    intro x hx
    by_cases ha0 : a = 0
    · subst ha0
      have hbc : b * transpose q c = algebraMap R (Clf q) (-(u : R)) := by
        rw [map_neg, ← hΔ]; simp
      have hb0 : b ≠ 0 := by
        rintro rfl
        have h0 : algebraMap R (Clf q) (u : R) = algebraMap R (Clf q) 0 := by
          rw [← hΔ]; simp
        exact u.ne_zero (glg_algebraMap_injective (Qm := -q) h0)
      obtain ⟨n, hn0, hn⟩ := hnrd hb hb0
      rw [zero_mul, zero_mul, zero_add]
      exact mem_Vec_of_smul_mem q hn0 (gl2_item6_a_eq_zero_core q hb hbc hn hx)
    · obtain ⟨n, hn0, hn⟩ := hnrd ha ha0
      have hab'' : transpose q a * parity q b ∈ Vec q := by
        have := parity_mem_Vec q A1; rwa [map_mul, parity_bar] at this
      exact mem_Vec_of_smul_mem q hn0
        ((gl2_item6_core q hab2 hn hΔ hac hab'' hx).mpr (ha.2 x hx))
  exact ⟨⟨u, hΔ⟩, ⟨hab2, hcd2⟩, ⟨(gl2s_mem_one_iff_isScalar q _).mpr ha.1,
    (gl2s_mem_one_iff_isScalar q _).mpr hb.1, (gl2s_mem_one_iff_isScalar q _).mpr hc.1,
    (gl2s_mem_one_iff_isScalar q _).mpr hd.1⟩, ⟨hac, hbd⟩,
    fun x hx => ⟨item5 hab hb x hx, item5 hcdV hd x hx⟩, item6⟩

end Forward

/-! ### `def:gl2` implies the short description -/

section Converse

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

variable [Module.Finite R W]

/-- Facts read off from `g^{-1} = Δ^{-1} Adj(g) ∈ GL_2(C)` (items (3) and (4) for `g^{-1}`):
`nrd(a^*) ∈ R`, `b^* a' ∈ Vec(C)` and `d^* c' ∈ Vec(C)`. -/
theorem gl2s_inv_facts {g : M₂} (hg : g ∈ glgGL2 q) :
    nrd q (transpose q (g 0 0)) ∈ (1 : Submodule R (Clf q)) ∧
      transpose q (g 0 1) * parity q (g 0 0) ∈ Vec q ∧
      transpose q (g 1 1) * parity q (g 1 0) ∈ Vec q := by
  obtain ⟨u, hu⟩ := hg.1
  obtain ⟨-, -, hY⟩ := glg_inv_spec q hg ((glg_cond_i q g u).2 ⟨hu, hg.2.1⟩)
  obtain ⟨-, -, ⟨-, -, -, h3⟩, ⟨h4a, h4b⟩, -⟩ := hY
  simp only [Matrix.smul_apply, cliffordAdj, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    nrd, map_smul, map_neg, smul_mul_smul_comm, smul_neg, neg_mul, mul_neg,
    bar_transpose] at h3 h4a h4b
  have hu2 : ∀ (P : Submodule R (Clf q)) (y : Clf q),
      ((↑u⁻¹ : R) * ↑u⁻¹) • y ∈ P ↔ y ∈ P :=
    fun P y => by rw [← Units.val_mul]; exact gl2s_unit_smul_mem_iff q P _ y
  refine ⟨?_, ?_, ?_⟩
  · rw [nrd, bar_transpose]; exact (hu2 _ _).1 h3
  · exact (hu2 _ _).1 ((Vec q).neg_mem_iff.1 h4b)
  · exact (hu2 _ _).1 ((Vec q).neg_mem_iff.1 h4a)

/-- The upper left entry of `g ∈ GL_2(C)` lies in `C^mon`. -/
theorem gl2s_mon_00 {g : M₂} (hg : g ∈ glgGL2 q) : g 0 0 ∈ cliffordMonoid q := by
  obtain ⟨hn, hba, -⟩ := gl2s_inv_facts q hg
  obtain ⟨u, hu⟩ := hg.1
  obtain ⟨n, hn⟩ := (gl2s_mem_one_iff_isScalar q _).mp hn
  have hab'' : transpose q (g 0 0) * parity q (g 0 1) ∈ Vec q := by
    have := bar_mem_Vec q hba
    rwa [bar_mul, bar_parity, bar_transpose] at this
  refine ⟨(gl2s_mem_one_iff_isScalar q _).mp hg.2.2.1.1, fun x hx => ?_⟩
  exact (gl2_item6_core q hg.2.1.1 hn hu hg.2.2.2.1.1 hab'' hx).mp
    ((Vec q).smul_mem n (hg.2.2.2.2.2 x hx))

end Converse

/-! ### The theorem -/

section Main

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- The right-hand side of `eqn:simple-defn`: matrices `(a b; c d)` with `a, b, c, d ∈ C^mon`,
`ad^* - bc^* ∈ R^×` and `ab^*, dc^* ∈ Vec(C)`. -/
def gl2sShort : Set M₂ := {g |
  (g 0 0 ∈ cliffordMonoid q ∧ g 0 1 ∈ cliffordMonoid q ∧ g 1 0 ∈ cliffordMonoid q ∧
    g 1 1 ∈ cliffordMonoid q) ∧
  IsScalarUnit q (pseudodet q g) ∧
  g 0 0 * transpose q (g 0 1) ∈ Vec q ∧ g 1 1 * transpose q (g 1 0) ∈ Vec q}

variable [IsDomain R] [Module.Free R W] [Module.Finite R W] (h2 : (2 : R) ≠ 0)
  (ρ : Clf q →ₗ[R] R) (hρ : ρ 1 = 1) (hq : CliffAuto.Orders.IsStronglyAnisotropic q ρ)
include h2 hρ hq

theorem gl2s_short_subset {g : M₂} (hg : g ∈ gl2sShort q) : g ∈ glgGL2 q := by
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨u, hu⟩, hab, hdc⟩ := hg
  rw [Matrix.eta_fin_two g]
  exact gl2s_short_to_long q h2 ρ hρ hq ha hb hc hd hu hab hdc

theorem gl2s_long_subset {g : M₂} (hg : g ∈ glgGL2 q) : g ∈ gl2sShort q := by
  set S : M₂ := !![0, -1; 1, 0] with hSdef
  have hS : S ∈ glgGL2 q := by
    refine gl2s_short_to_long q h2 ρ hρ hq (gl2s_zero_mem_mon q)
      (gl2s_neg_mem_mon q (cliffordMonoid q).one_mem) (cliffordMonoid q).one_mem
      (gl2s_zero_mem_mon q) (u := 1) ?_ ?_ ?_
    · simp
    · simp
    · simp
  have ha := gl2s_mon_00 q hg
  have hb : g 0 1 ∈ cliffordMonoid q := by
    have := gl2s_mon_00 q (glg_mul_mem q hg hS)
    simpa [hSdef, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hc : g 1 0 ∈ cliffordMonoid q := by
    have := gl2s_neg_mem_mon q (gl2s_mon_00 q (glg_mul_mem q hS hg))
    simpa [hSdef, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hd : g 1 1 ∈ cliffordMonoid q := by
    have := gl2s_neg_mem_mon q (gl2s_mon_00 q (glg_mul_mem q (glg_mul_mem q hS hg) hS))
    simpa [hSdef, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using this
  obtain ⟨-, hba, hdc⟩ := gl2s_inv_facts q hg
  have hab1 : bar q (g 0 0) * g 0 1 ∈ Vec q := by
    have := bar_mem_Vec q (parity_mem_Vec q hba)
    rwa [map_mul, parity_transpose, parity_parity, bar_mul, bar_bar] at this
  have hdc1 : bar q (g 1 1) * g 1 0 ∈ Vec q := by
    have := parity_mem_Vec q hdc
    rwa [map_mul, parity_transpose, parity_parity] at this
  -- `x (x̄ y) x^* = nrd(x) y x^*`, then cancel `nrd(x)`
  have key : ∀ {x y : Clf q}, x ∈ cliffordMonoid q → bar q x * y ∈ Vec q →
      x * transpose q y ∈ Vec q := by
    intro x y hx hxy
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul]; exact (Vec q).zero_mem
    obtain ⟨n, hn0, hn⟩ := gl2s_nrd_ne_zero q ρ hq hx hx0
    have h := hx.2 _ hxy
    have e : x * (bar q x * y) * transpose q x = n • (y * transpose q x) := by
      rw [← algebraMap_mul_eq_smul, ← hn, nrd]; simp only [mul_assoc]
    rw [e] at h
    have := transpose_mem_Vec q (mem_Vec_of_smul_mem q hn0 h)
    rwa [transpose_mul, transpose_transpose] at this
  exact ⟨⟨ha, hb, hc, hd⟩, hg.1, key ha hab1, key hd hdc1⟩

/-- `thm:gl2-short` (L1878-1890 of `cliff-revised-revision-01-auto.tex`):

> Let `R` be an integral domain of characteristic `≠ 2`, let `W` be a free `R`-module, and
> `(W,q)` a strongly anisotropic quadratic space. Then `GL_2(C)` is described by the formula
> `GL_2(C) = {(a b; c d) : a,b,c,d ∈ C^mon, ad^*-bc^* ∈ R^×, ab^*, dc^* ∈ Vec(C)}`
> (`eqn:simple-defn`). The matrix `(1/Δ)(d^* -b^*; -c^* a^*)` is a two-sided inverse of
> `(a b; c d)`.

Here `GL_2(C)` is `glgGL2 q` (`def:gl2`), the right-hand side is `gl2sShort q`, `C^mon` is
`cliffordMonoid q` and `(d^* -b^*; -c^* a^*)` is `cliffordAdj q g`. "`∈ R`" is membership in
`1 = R·1 ⊆ C`, "`∈ R^×`" is `IsScalarUnit`. Sign convention: `Clf(W,q)` is
`CliffordAlgebra (-q)`.

Divergences:
* Strong anisotropy (`def:strongly-anisotropic`) is `CliffAuto.Orders.IsStronglyAnisotropic q ρ`
  for an arbitrary `R`-linear `ρ : C → R` with `ρ 1 = 1` in place of the `γ_∅`-coordinate (as
  in `NoZeroDivisors.lean` and `L1863.lean`); the `γ_∅`-coordinate is such a `ρ`, so this is a
  generalization.
* `W` is free of finite rank (`[Module.Finite R W]`): the big form of `def:strongly-anisotropic`
  is defined from a finite basis of `W`, so this is the paper's setting.
* "`1/Δ`" is read as `u⁻¹` for the unit `u ∈ R^×` with `Δ = u·1`.
* The converse uses `lem:gl-is-group` (via `glg_inv_spec`), as the paper does. -/
theorem thm_gl2_short :
    glgGL2 q = gl2sShort q ∧
    ∀ g ∈ gl2sShort q, ∀ u : Rˣ, pseudodet q g = algebraMap R (Clf q) (u : R) →
      g * ((↑u⁻¹ : R) • cliffordAdj q g) = 1 ∧
        ((↑u⁻¹ : R) • cliffordAdj q g) * g = 1 := by
  refine ⟨Set.ext fun g =>
      ⟨gl2s_long_subset q h2 ρ hρ hq, gl2s_short_subset q h2 ρ hρ hq⟩,
    fun g hg u hu => ?_⟩
  have hg' := gl2s_short_subset q h2 ρ hρ hq hg
  obtain ⟨h1, h2', -⟩ := glg_inv_spec q hg' ((glg_cond_i q g u).2 ⟨hu, hg'.2.1⟩)
  exact ⟨h1, h2'⟩

end Main

end CliffAuto.Clifford
