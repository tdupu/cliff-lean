import CliffAuto.CasesLarge.Lemmas
import CliffAuto.Domains.FundamentalDomain

/-!
# `prop:fd-inf-oddball`: the fundamental domain of `Γ_∞` for the oddball order `𝒪_{5,!}`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`prop:fd-inf-oddball` (L7663-7673, proof L7675-7681), §`sec:c5-oddball` (L7646):

"The fundamental domain of `Γ_∞` is bounded by the following hyperplanes: (1) `x_i < 1/2` for
`0 ≤ i ≤ 4`; (2) `x_i > 0` for `0 ≤ i ≤ 3`; (3) `x_4 > -1/2`; (4) `x_i > x_{i+1}` for
`0 ≤ i ≤ 2`; (5) `x_2 > x_4, x_2 > -x_4`."

Also used: `defn:fundamentalDomain` (L5038-5044), `lem:stabilizer-of-infinity` (L4617-4622),
`defn:CliffordGroup` (L1490), and the description of `𝒪_{5,!}` in `sec:1-1-1-1` (L7572-7593).

Main declarations: `O5b` (`𝒪_{5,!}`), `gammaInf` (`Γ_∞`), `act` (its action on
`V ⊗ ℝ = ℝ⁵`), `Dodd` (the region (1)-(5)), `prop_fd_inf_oddball` (the proposition).

## Model and conventions

* The algebra `(-1,-1,-1,-1 / ℚ)` is the concrete model `CliffCases.Cl 4 (fun _ => -1)` of
  `CasesLarge/Model.lean` (coordinates on the 16 blades, bitmask order; `i_j` is the blade
  `2^(j-1)`). The paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`; the
  model is its explicit structure-constant version. `x*` is `Cl.rev`, `x'` is `Cl.par`, `x̄` is
  `Cl.conj`.
* `𝒪_{5,!}` is the explicit lattice `O5b = lat O5bB`; the basis `O5bB` and its inverse `O5bD`
  are copied from `CasesLarge/C1111.lean` (computed there as `v 𝒪_{5,0} v⁻¹`,
  `v = 1 + i₂ + i₁i₂ + i₂i₃i₄`, proof of `rem:not-invariant`). Here we prove that it is an order
  (`O5b_isOrder`), stable under `*` and `‾`, with `Vec(𝒪_{5,!}) ⊆ ℤ⁵` (`vec_int`; the reverse
  inclusion is `toV_int_mem`) and `𝒪_{5,!} ∩ ℚ = ℤ` (`scalar_int`). Its maximality is not
  re-proved here.
* `𝒪^×` is `cliffordUnits O5b` (`defn:CliffordGroup`: ring units `u` of `𝒪` with `u ū ∈ ℚ` and
  `u V u* ⊆ V`). We prove `u ū = ū u = 1` (`unit_norm`) and that `x ↦ u x u*` acts on `V` by a
  signed permutation matrix (`piM_SP`).
* `Γ_∞` (`gammaInf`) is the set of matrices `τ_w π_u = (u, w u'; 0, u')`, `w ∈ Vec(𝒪_{5,!})`,
  `u ∈ 𝒪^×`, where `π_u = diag(u, u')` is the paper's `σ_u = diag(u, u^{*-1})` (`u^{*-1} = u'`
  since `u* u' = 1`, `d_inv_eq`). This is the description of `SL₂(𝒪)_∞` in
  `lem:stabilizer-of-infinity` (there written `σ_a τ_{a⁻¹b}`; the two families agree since
  `x ↦ u x u*` preserves `Vec(𝒪)`).
* `V ⊗ ℝ = ℝ⁵` has coordinates `(x₀, …, x₄)` on `1, i₁, i₂, i₃, i₄`. The element
  `γ = (a, b; 0, d) ∈ Γ_∞` acts by `x ↦ (a x + b) d⁻¹ = a x a* + b a*` (`act`), with
  `x ↦ a x a*` extended `ℝ`-linearly (`actM`); for `γ = τ_w π_u` this is `x ↦ u x u* + w`
  (`act_tau_piU`).
* "Open fundamental domain" is `defn:fundamentalDomain` as formalized in
  `Domains/FundamentalDomain.lean` (`IsOpenFundamentalDomain`), with `E = V ⊗ ℝ`; "the
  fundamental domain is bounded by the hyperplanes" is read as: the open region `Dodd` cut out
  by (1)-(5) is an open fundamental domain. `e_Γ` is `γ = ±1` (`M2.IsPMOne`), i.e. `Γ` is
  read in `PSL₂`.

## Divergences

* `Γ_∞` is taken in the `τ_w σ_u` form of `lem:stabilizer-of-infinity` (as in
  `CasesSmall/L6466.lean`), not rederived in the model from "`g ∈ SL₂(𝒪)`, `g(∞) = ∞`".
* The action is given by the formula `a x a* + b a*` (valid on `Γ_∞`, where `c = 0` and
  `d⁻¹ = a*`) rather than by evaluating `(ax + b)(cx + d)⁻¹` in `Clf ⊗ ℝ`, which the rational
  model does not provide.
* The standing assumptions of `defn:fundamentalDomain` ("`E` contractible, discrete orbits")
  are not part of `IsOpenFundamentalDomain` and are not proved (as in
  `Domains/FundamentalDomain.lean`).
* The identification `𝒪_{5,!}^×/±1 ≅ W(D₅)^+` of §`sec:c5-oddball` (corrected by referee S15-01
  from `W(D₄)^+`) is not used as an input. The proof uses only: every `u ∈ 𝒪^×` acts on `V` by
  a signed permutation (`piM_SP`, from `|u x u*| = |x|` and integrality); six explicit units
  realize the moves of the printed proof (`gA`, …, `gF`); and no unit acts by one of the five
  signed permutations of `(x₃, x₄)` other than the identity (`case_N4`, `case_Spp`, `case_Smm`,
  `case_Smp`, `case_Spm`), while a unit acting trivially is `±1` (`case_I`).
* Proof route of the tiling. Instead of "sort by absolute values with an even permutation, then
  fix signs", a point `z` of the cube is moved to a maximizer of `3y₀ + 2y₁ + y₂` (then of
  `y₃`) on its finite `𝒪^×`-orbit; the six moves show that the maximizer lies in the closed
  region `Dcl ⊆ closure Dodd`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated; the explicit units and the case certificates were
computed by the agent with exact rational arithmetic in Python (`fractions`, `sympy`) and are
re-checked by the Lean kernel. The fidelity of the statements to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.CasesO5.FdInfOddball

open CliffCases Matrix

/-- The signature `(-1,-1,-1,-1)`. -/
abbrev G : Fin 4 → ℤ := fun _ => -1

/-- The paper's `(-1,-1,-1,-1 / ℚ)`, concrete model of `CasesLarge/Model.lean`. -/
abbrev A := Cl 4 G

/-- Blade indices (bitmasks). -/
abbrev I16 := Fin (2 ^ 4)

/-! ### Structure constants -/

-- Copied from `CasesLarge/C1111.lean` (`cocycle`, `mul_assoc'`).
theorem cocycle : cocycleCheck 4 G = true := by decide +kernel

theorem mul_assoc' (x y z : A) : x * (y * z) = x * y * z :=
  mul_assoc_of_cocycle cocycle x y z

/-- Signs of the reversion on blades. -/
def rs : I16 → ℚ := ![1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1]

/-- Signs of the main involution on blades. -/
def ps : I16 → ℚ := ![1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1]

theorem rs_if : ∀ k : I16,
    (if (grade 4 k.val * (grade 4 k.val - 1) / 2) % 2 = 0 then (1 : ℚ) else -1) = rs k := by
  decide +kernel

theorem ps_if : ∀ k : I16, (if grade 4 k.val % 2 = 0 then (1 : ℚ) else -1) = ps k := by
  decide +kernel

theorem rev_apply (x : A) (k : I16) : Cl.rev x k = rs k * x k := by
  rw [← rs_if]; unfold Cl.rev; split_ifs <;> ring

theorem par_apply (x : A) (k : I16) : Cl.par x k = ps k * x k := by
  rw [← ps_if]; unfold Cl.par; split_ifs <;> ring

theorem conj_apply (x : A) (k : I16) : Cl.conj x k = rs k * (ps k * x k) := by
  unfold Cl.conj; rw [rev_apply, par_apply]

theorem xx (a k : I16) : a ^^^ k ^^^ k = a := by revert a k; decide

/-- `a ↦ a xor k`. -/
def xe (k : I16) : I16 ≃ I16 := ⟨(· ^^^ k), (· ^^^ k), fun a => xx a k, fun a => xx a k⟩

theorem rev_check : ∀ a k : I16, rs k * bladeCoef 4 G a.val (a ^^^ k).val =
    rs (a ^^^ k) * rs a * bladeCoef 4 G (a ^^^ k).val (a ^^^ k ^^^ k).val := by
  decide +kernel

theorem par_check : ∀ a k : I16, ps k = ps a * ps (a ^^^ k) := by decide +kernel

theorem rev_mul (x y : A) : Cl.rev (x * y) = Cl.rev y * Cl.rev x := by
  funext k
  rw [rev_apply, Cl.mul_apply, Cl.mul_apply, Finset.mul_sum]
  simp only [rev_apply]
  refine (Fintype.sum_equiv (xe k) _ _ fun a => ?_)
  change _ = rs (a ^^^ k) * y (a ^^^ k) * (rs (a ^^^ k ^^^ k) * x (a ^^^ k ^^^ k)) *
    bladeCoef 4 G (a ^^^ k).val (a ^^^ k ^^^ k).val
  rw [xx]
  have := rev_check a k
  calc rs k * (x a * y (a ^^^ k) * bladeCoef 4 G a.val (a ^^^ k).val)
      = x a * y (a ^^^ k) * (rs k * bladeCoef 4 G a.val (a ^^^ k).val) := by ring
    _ = _ := by rw [this, xx]; ring

theorem par_mul (x y : A) : Cl.par (x * y) = Cl.par x * Cl.par y := by
  funext k
  rw [par_apply, Cl.mul_apply, Cl.mul_apply, Finset.mul_sum]
  simp only [par_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [par_check a k]; ring

theorem conj_mul (x y : A) : Cl.conj (x * y) = Cl.conj y * Cl.conj x := by
  unfold Cl.conj; rw [par_mul, rev_mul]

/-! ### Linear structure of `*`, `'` and `‾` -/

theorem rs_sq : ∀ k : I16, rs k * rs k = 1 := by decide +kernel
theorem ps_sq : ∀ k : I16, ps k * ps k = 1 := by decide +kernel

theorem rev_add (x y : A) : Cl.rev (x + y) = Cl.rev x + Cl.rev y := by
  funext k; simp only [rev_apply, Cl.add_apply]; ring
theorem rev_smul (c : ℚ) (x : A) : Cl.rev (c • x) = c • Cl.rev x := by
  funext k; simp only [rev_apply, Cl.smul_apply]; ring
theorem par_add (x y : A) : Cl.par (x + y) = Cl.par x + Cl.par y := by
  funext k; simp only [par_apply, Cl.add_apply]; ring
theorem par_smul (c : ℚ) (x : A) : Cl.par (c • x) = c • Cl.par x := by
  funext k; simp only [par_apply, Cl.smul_apply]; ring
theorem conj_add (x y : A) : Cl.conj (x + y) = Cl.conj x + Cl.conj y := by
  funext k; simp only [conj_apply, Cl.add_apply]; ring
theorem conj_smul (c : ℚ) (x : A) : Cl.conj (c • x) = c • Cl.conj x := by
  funext k; simp only [conj_apply, Cl.smul_apply]; ring
theorem conj_conj (x : A) : Cl.conj (Cl.conj x) = x := by
  funext k; simp only [conj_apply]
  linear_combination (ps k * ps k * x k) * rs_sq k + x k * ps_sq k
theorem rev_conj (x : A) : Cl.rev (Cl.conj x) = Cl.par x := by
  funext k; simp only [rev_apply, conj_apply, par_apply]
  linear_combination (ps k * x k) * rs_sq k
theorem conj_rev (x : A) : Cl.conj (Cl.rev x) = Cl.par x := by
  funext k; simp only [rev_apply, conj_apply, par_apply]
  linear_combination (ps k * x k) * rs_sq k

theorem one_apply (k : I16) : (1 : A) k = if k.val = 0 then 1 else 0 := rfl

theorem rev_one : Cl.rev (1 : A) = 1 := by
  funext k; rw [rev_apply, one_apply]; revert k; decide +kernel
theorem par_one : Cl.par (1 : A) = 1 := by
  funext k; rw [par_apply, one_apply]; revert k; decide +kernel
theorem conj_one : Cl.conj (1 : A) = 1 := by
  unfold Cl.conj; rw [par_one, rev_one]

/-- `x ↦ x*` as an additive map. -/
def revHom : A →+ A where
  toFun := Cl.rev
  map_zero' := by funext k; simp [rev_apply]
  map_add' := rev_add

/-- `x ↦ x̄` as an additive map. -/
def conjHom : A →+ A where
  toFun := Cl.conj
  map_zero' := by funext k; simp [conj_apply]
  map_add' := conj_add

/-! ### The oddball order `𝒪_{5,!}` -/

-- The basis matrix `O5bB` and its inverse `O5bD` are copied from `CasesLarge/C1111.lean`.
def O5bB : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4, 1/4;
    0, 1/2, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 1/2, 0, 0;
    0, 0, 1/2, 0, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 1/2, 0;
    0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 1/2, 0, 0, 0, 1/2;
    0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 1/2, 0;
    0, 0, 0, 0, 0, 1/2, 0, 1/2, 0, 0, 0, 0, 0, 1/2, 0, 1/2;
    0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 0, 0, 0, 0, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 0, 1/2, 0, 1/2, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, 1/2, 0, 1/2, 0, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 0, 0, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 1/2, 1/2, 1/2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def O5bD : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℚ :=
  !![4, -2, -2, -2, -2, -2, -2, 5, -2, -2, -2, 5, -2, 5, 5, 5;
    0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0;
    0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1;
    0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem O5b_inv : O5bB * O5bD = 1 ∧ O5bD * O5bB = 1 := by
  constructor <;> (apply eq_of_matBeq; decide +kernel)

/-- `𝒪_{5,!}`, the `ℤ`-span of the rows of `O5bB`. -/
def O5b : AddSubgroup A := lat O5bB

theorem mem_O5b_iff (x : A) : x ∈ O5b ↔ latCheck O5bD x = true :=
  (latCheck_iff O5bB O5bD O5b_inv.1 O5b_inv.2 x).symm

set_option maxHeartbeats 0 in
theorem O5b_isOrder : IsOrder O5b :=
  lat_isOrder O5bB O5bD O5b_inv.1 O5b_inv.2 (by decide +kernel) (by decide +kernel)

theorem O5b_mul_mem {x y : A} (hx : x ∈ O5b) (hy : y ∈ O5b) : x * y ∈ O5b :=
  O5b_isOrder.mul_mem x y hx hy

theorem rev_mem {x : A} (hx : x ∈ O5b) : Cl.rev x ∈ O5b := by
  have : O5b ≤ O5b.comap revHom := lat_le_of_rows O5bB _ fun i => by
    change Cl.rev _ ∈ O5b
    rw [mem_O5b_iff]; revert i; decide +kernel
  exact this hx

theorem conj_mem {x : A} (hx : x ∈ O5b) : Cl.conj x ∈ O5b := by
  have : O5b ≤ O5b.comap conjHom := lat_le_of_rows O5bB _ fun i => by
    change Cl.conj _ ∈ O5b
    rw [mem_O5b_iff]; revert i; decide +kernel
  exact this hx

/-! ### Clifford vectors `V = span(1, i₁, i₂, i₃, i₄)` -/

/-- Blade bitmasks of `1, i₁, i₂, i₃, i₄`. -/
def bV : Fin 5 → I16 := ![0, 1, 2, 4, 8]

/-- `w₀ + w₁ i₁ + w₂ i₂ + w₃ i₃ + w₄ i₄`. -/
def toV (w : Fin 5 → ℚ) : A :=
  Cl.mk ![w 0, w 1, w 2, 0, w 3, 0, 0, 0, w 4, 0, 0, 0, 0, 0, 0, 0]

/-- The coordinates of a Clifford vector on `1, i₁, …, i₄`. -/
def ofV (z : A) : Fin 5 → ℚ := fun c => z (bV c)

theorem ofV_toV (w : Fin 5 → ℚ) : ofV (toV w) = w := by
  funext c; fin_cases c <;> rfl

theorem toV_ofV {z : A} (hz : Cl.IsVec z) : toV (ofV z) = z := by
  funext k
  fin_cases k <;> first | rfl | exact (hz _ (by decide)).symm

theorem isVec_toV (w : Fin 5 → ℚ) : Cl.IsVec (toV w) := by
  intro k hk
  fin_cases k <;> first | rfl | exact absurd hk (by decide)

/-- `toV` as a `ℚ`-linear map. -/
def toVL : (Fin 5 → ℚ) →ₗ[ℚ] A where
  toFun := toV
  map_add' w w' := by funext k; rw [Cl.add_apply]; fin_cases k <;> simp [toV, Cl.mk]
  map_smul' c w := by
    funext k; rw [RingHom.id_apply, Cl.smul_apply]; fin_cases k <;> simp [toV, Cl.mk]

theorem toV_eq_sum (w : Fin 5 → ℚ) : toV w = ∑ c, w c • (Cl.blade (bV c).val : A) := by
  funext k
  rw [Cl.sum_apply]
  fin_cases k <;> simp [toV, Cl.mk, Fin.sum_univ_five, bV, Cl.blade]

theorem grade_bV : ∀ c : Fin 5, grade 4 (bV c).val ≤ 1 := by decide

theorem isVec_blade (c : Fin 5) : Cl.IsVec (Cl.blade (bV c).val : A) := by
  intro k hk
  change (if k.val = (bV c).val then (1 : ℚ) else 0) = 0
  rw [if_neg]
  intro h
  have := grade_bV c
  rw [← h] at this
  omega

theorem blade_mem (c : Fin 5) : (Cl.blade (bV c).val : A) ∈ O5b := by
  rw [mem_O5b_iff]; revert c; decide +kernel

theorem toV_int_mem (n : Fin 5 → ℤ) : toV (fun c => (n c : ℚ)) ∈ O5b := by
  rw [toV_eq_sum]
  refine AddSubgroup.sum_mem _ fun c _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (blade_mem c) _

theorem int_of_den {q : ℚ} (h : q.den = 1) : ∃ n : ℤ, q = n :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one h).symm⟩

/-- `Vec(𝒪_{5,!}) ⊆ ℤ⁵`. -/
theorem vec_int {z : A} (hz : Cl.IsVec z) (hO : z ∈ O5b) : ∀ c, ∃ n : ℤ, ofV z c = n := by
  rw [← toV_ofV hz] at hO
  set w := ofV z
  rw [O5b, mem_lat_iff O5bB O5bD O5b_inv.1 O5b_inv.2] at hO
  have hcol : ∀ i, vecMul (Cl.coords (toV w)) O5bD i = ∑ c, w c * O5bD (bV c) i := by
    intro i
    rw [toV_eq_sum]
    simp only [vecMul, dotProduct, Cl.coords, Cl.sum_apply, Cl.smul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ∑ k : I16, w c * (if k.val = (bV c).val then (1 : ℚ) else 0) * O5bD k i = _
    simp [Fin.val_inj]
  have hn : ∀ i, ∃ n : ℤ, ∑ c, w c * O5bD (bV c) i = n := fun i => by
    rw [← hcol]; exact int_of_den (hO i)
  obtain ⟨n0, h0⟩ := hn 0
  obtain ⟨n1, h1⟩ := hn 1
  obtain ⟨n2, h2⟩ := hn 2
  obtain ⟨n4, h4⟩ := hn 4
  obtain ⟨n8, h8⟩ := hn 8
  obtain ⟨n7, h7⟩ := hn 7
  obtain ⟨n11, h11⟩ := hn 11
  obtain ⟨n13, h13⟩ := hn 13
  obtain ⟨n14, h14⟩ := hn 14
  obtain ⟨n15, h15⟩ := hn 15
  simp [Fin.sum_univ_five, bV, O5bD] at h0 h1 h2 h4 h8 h7 h11 h13 h14 h15
  intro c
  fin_cases c
  · exact ⟨n15 - n0, by push_cast; linear_combination h15 - h0⟩
  · exact ⟨3 * (n15 - n0) - n7 - n11 - n13 + 2 * n14 - n1, by
      push_cast; linear_combination 3 * h15 - 3 * h0 - h7 - h11 - h13 + 2 * h14 - h1⟩
  · exact ⟨3 * (n15 - n0) - n7 - n11 - n14 + 2 * n13 - n2, by
      push_cast; linear_combination 3 * h15 - 3 * h0 - h7 - h11 - h14 + 2 * h13 - h2⟩
  · exact ⟨3 * (n15 - n0) - n7 - n13 - n14 + 2 * n11 - n4, by
      push_cast; linear_combination 3 * h15 - 3 * h0 - h7 - h13 - h14 + 2 * h11 - h4⟩
  · exact ⟨3 * (n15 - n0) - n11 - n13 - n14 + 2 * n7 - n8, by
      push_cast; linear_combination 3 * h15 - 3 * h0 - h11 - h13 - h14 + 2 * h7 - h8⟩

/-- `𝒪_{5,!} ∩ ℚ = ℤ`. -/
theorem scalar_int {q : ℚ} (h : q • (1 : A) ∈ O5b) : ∃ n : ℤ, q = n := by
  rw [O5b, mem_lat_iff O5bB O5bD O5b_inv.1 O5b_inv.2] at h
  have hcol : ∀ i, vecMul (Cl.coords (q • (1 : A))) O5bD i = q * O5bD 0 i := by
    intro i
    simp only [vecMul, dotProduct, Cl.coords, Cl.smul_apply, one_apply]
    rw [Finset.sum_eq_single (0 : I16)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  obtain ⟨a, ha⟩ := int_of_den (h 0)
  obtain ⟨b, hb⟩ := int_of_den (h 15)
  rw [hcol] at ha hb
  simp [O5bD] at ha hb
  exact ⟨b - a, by push_cast; linear_combination hb - ha⟩

theorem xor_zero' : ∀ a : I16, a ^^^ 0 = a := by decide

theorem norm_check : ∀ a : I16, rs a * ps a * bladeCoef 4 G a.val a.val = 1 := by decide +kernel

/-- The scalar part of `x x̄` is `∑ x_S²`. -/
theorem mul_conj_zero (x : A) : (x * Cl.conj x) 0 = ∑ a, x a ^ 2 := by
  rw [Cl.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [xor_zero', conj_apply]
  linear_combination (x a ^ 2) * norm_check a

theorem smul_one_zero (q : ℚ) : (q • (1 : A)) 0 = q := by simp [one_apply]

/-! ### Clifford units of `𝒪_{5,!}` have norm `1` -/

theorem unit_norm {u : A} (hu : u ∈ cliffordUnits O5b) :
    u * Cl.conj u = 1 ∧ Cl.conj u * u = 1 := by
  obtain ⟨⟨huO, y, hyO, huy, hyu⟩, ⟨q, hq⟩, -⟩ := hu
  have hcu : Cl.conj u = q • y := by
    calc Cl.conj u = y * u * Cl.conj u := by rw [hyu, Cl.one_mul]
      _ = y * (q • 1) := by rw [← mul_assoc', hq]
      _ = q • y := by rw [Cl.mul_smul, Cl.mul_one]
  have hq' : Cl.conj u * u = q • 1 := by rw [hcu, Cl.smul_mul, hyu]
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : Cl.conj u = 0 := by rw [hcu, zero_smul]
    have hu0 : u = 0 := by rw [← conj_conj u, this]; funext k; simp [conj_apply]
    rw [hu0, Cl.zero_mul] at huy
    have := congrFun huy 0
    simp [one_apply] at this
  obtain ⟨n, hn⟩ := scalar_int (q := q) (hq ▸ O5b_mul_mem huO (conj_mem huO))
  have hy : y = q⁻¹ • Cl.conj u := by rw [hcu, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have hyy : y * Cl.conj y = q⁻¹ • (1 : A) := by
    rw [hy, conj_smul, conj_conj, Cl.smul_mul, Cl.mul_smul, hq', smul_smul, smul_smul]
    congr 1; field_simp
  obtain ⟨n', hn'⟩ := scalar_int (q := q⁻¹) (hyy ▸ O5b_mul_mem hyO (conj_mem hyO))
  have hpos : 0 < q := by
    have h := mul_conj_zero u
    rw [hq, smul_one_zero] at h
    rw [h]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm ?_)
    rw [← h]; exact hq0
  have hq1 : q = 1 := by
    have h1 : (n : ℚ) * n' = 1 := by rw [← hn, ← hn', mul_inv_cancel₀ hq0]
    have h2 : n * n' = 1 := by exact_mod_cast h1
    have h3 : 0 < n := by exact_mod_cast hn ▸ hpos
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
    · rw [hn, h]; simp
    · omega
  rw [hq1, one_smul] at hq hq'
  exact ⟨hq, hq'⟩

theorem rev_par {u : A} (hu : u ∈ cliffordUnits O5b) : Cl.rev u * Cl.par u = 1 := by
  have := congrArg Cl.rev (unit_norm hu).2
  rwa [rev_mul, rev_conj, rev_one] at this

theorem par_rev {u : A} (hu : u ∈ cliffordUnits O5b) : Cl.par u * Cl.rev u = 1 := by
  have := congrArg Cl.rev (unit_norm hu).1
  rwa [rev_mul, rev_conj, rev_one] at this

/-! ### The action `x ↦ u x u*` of a Clifford unit on `V` -/

/-- The matrix of `x ↦ u x u*` on `V`, in the basis `1, i₁, i₂, i₃, i₄`. -/
def piM (u : A) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun r c => (u * Cl.blade (bV c).val * Cl.rev u : A) (bV r)

/-- `u V u* ⊆ V` (the last condition in `cliffordUnits`). -/
def VPres (u : A) : Prop := ∀ v : A, Cl.IsVec v → Cl.IsVec (u * v * Cl.rev u)

theorem isVec_sum_smul (f : Fin 5 → ℚ) (v : Fin 5 → A) (hv : ∀ c, Cl.IsVec (v c)) :
    Cl.IsVec (∑ c, f c • v c) := by
  intro k hk
  rw [Cl.sum_apply]
  exact Finset.sum_eq_zero fun c _ => by rw [Cl.smul_apply, hv c k hk, mul_zero]

theorem sandwich_eq_sum (u : A) (w : Fin 5 → ℚ) :
    u * toV w * Cl.rev u = ∑ c, w c • (u * Cl.blade (bV c).val * Cl.rev u) := by
  rw [toV_eq_sum, Cl.mul_sum_smul, Cl.sum_smul_mul]

theorem vpres_of_blades {u : A} (h : ∀ c, Cl.IsVec (u * Cl.blade (bV c).val * Cl.rev u)) :
    VPres u := by
  intro v hv
  rw [← toV_ofV hv, sandwich_eq_sum]
  exact isVec_sum_smul _ _ h

theorem toV_apply_bV (w : Fin 5 → ℚ) (r : Fin 5) : toV w (bV r) = w r :=
  congrFun (ofV_toV w) r

theorem sandwich_toV {u : A} (hu : VPres u) (w : Fin 5 → ℚ) :
    u * toV w * Cl.rev u = toV (piM u *ᵥ w) := by
  rw [sandwich_eq_sum]
  have hcol : ∀ c, u * Cl.blade (bV c).val * Cl.rev u = toVL (fun r => piM u r c) := fun c =>
    (toV_ofV (hu _ (isVec_blade c))).symm
  simp_rw [hcol, ← map_smul, ← map_sum]
  change toV _ = toV _
  congr 1
  funext r
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem piM_mul {u v : A} (hu : VPres u) (hv : VPres v) : piM (u * v) = piM u * piM v := by
  ext r c
  have e : u * v * Cl.blade (bV c).val * Cl.rev (u * v) =
      u * (v * Cl.blade (bV c).val * Cl.rev v) * Cl.rev u := by
    rw [rev_mul]; simp only [mul_assoc']
  change (u * v * Cl.blade (bV c).val * Cl.rev (u * v) : A) (bV r) = _
  rw [e, ← toV_ofV (hv _ (isVec_blade c)), sandwich_toV hu, toV_apply_bV]
  simp [mulVec, dotProduct, Matrix.mul_apply, piM, ofV]

theorem piM_one : piM 1 = 1 := by
  ext r c
  simp only [piM, Cl.one_mul, rev_one, Cl.mul_one, Matrix.one_apply]
  change (if (bV r).val = (bV c).val then (1 : ℚ) else 0) = _
  revert r c; decide

theorem vpres_one : VPres 1 := fun v hv => by rwa [Cl.one_mul, rev_one, Cl.mul_one]

theorem vpres_mul {u v : A} (hu : VPres u) (hv : VPres v) : VPres (u * v) := fun x hx => by
  have : u * v * x * Cl.rev (u * v) = u * (v * x * Cl.rev v) * Cl.rev u := by
    rw [rev_mul]; simp only [mul_assoc']
  rw [this]; exact hu _ (hv _ hx)

/-! ### `x x̄` on `V` -/

theorem blade_pair : ∀ c c' : Fin 5,
    (Cl.blade (bV c).val : A) * Cl.conj (Cl.blade (bV c').val) +
      Cl.blade (bV c').val * Cl.conj (Cl.blade (bV c).val) =
      if c = c' then (2 : ℚ) • (1 : A) else 0 := by
  decide +kernel

theorem conj_sum (f : Fin 5 → ℚ) (v : Fin 5 → A) :
    Cl.conj (∑ c, f c • v c) = ∑ c, f c • Cl.conj (v c) := by
  change conjHom _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => conj_smul _ _

/-- For `z = w₀ + w₁ i₁ + ⋯ + w₄ i₄`: `z z̄ = |w|²`. -/
theorem toV_norm (w : Fin 5 → ℚ) : toV w * Cl.conj (toV w) = (∑ c, w c ^ 2) • (1 : A) := by
  set b : Fin 5 → A := fun c => Cl.blade (bV c).val
  have hT : toV w * Cl.conj (toV w) = ∑ c, ∑ c', (w c * w c') • (b c * Cl.conj (b c')) := by
    rw [toV_eq_sum, conj_sum, Cl.sum_smul_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Cl.mul_sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c' _ => smul_smul _ _ _
  have hT' : toV w * Cl.conj (toV w) = ∑ c, ∑ c', (w c * w c') • (b c' * Cl.conj (b c)) := by
    rw [hT, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [mul_comm]
  have h2 : (2 : ℚ) • (toV w * Cl.conj (toV w)) = (2 : ℚ) • ((∑ c, w c ^ 2) • (1 : A)) := by
    calc (2 : ℚ) • (toV w * Cl.conj (toV w))
        = toV w * Cl.conj (toV w) + toV w * Cl.conj (toV w) := two_smul _ _
      _ = ∑ c, ∑ c', (w c * w c') • (b c * Cl.conj (b c') + b c' * Cl.conj (b c)) := by
          nth_rewrite 1 [hT]; rw [hT', ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c' _ => (smul_add _ _ _).symm
      _ = ∑ c, ∑ c', (w c * w c') • (if c = c' then (2 : ℚ) • (1 : A) else 0) := by
          simp only [b, blade_pair]
      _ = ∑ c, (w c ^ 2 * 2) • (1 : A) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · rw [if_pos rfl, smul_smul, sq]
          · intro c' _ hc'; rw [if_neg (Ne.symm hc'), smul_zero]
          · simp
      _ = _ := by rw [← Finset.sum_smul, smul_smul]; congr 1; rw [← Finset.sum_mul]; ring
  exact smul_right_injective A (two_ne_zero) h2

/-! ### Clifford units of `𝒪_{5,!}` act on `V` by signed permutations -/

/-- `|u x u*| = |x|` on `V`. -/
theorem iso {u : A} (hu : u ∈ cliffordUnits O5b) (w : Fin 5 → ℚ) :
    ∑ r, (piM u *ᵥ w) r ^ 2 = ∑ c, w c ^ 2 := by
  have hV : VPres u := hu.2.2
  have h1 := toV_norm (piM u *ᵥ w)
  rw [← sandwich_toV hV] at h1
  have h2 : u * toV w * Cl.rev u * Cl.conj (u * toV w * Cl.rev u) = (∑ c, w c ^ 2) • (1 : A) := by
    rw [conj_mul, conj_mul, conj_rev]
    calc u * toV w * Cl.rev u * (Cl.par u * (Cl.conj (toV w) * Cl.conj u))
        = u * toV w * (Cl.rev u * Cl.par u) * (Cl.conj (toV w) * Cl.conj u) := by
          simp only [mul_assoc']
      _ = u * (toV w * Cl.conj (toV w)) * Cl.conj u := by
          rw [rev_par hu, Cl.mul_one]; simp only [mul_assoc']
      _ = _ := by rw [toV_norm, Cl.mul_smul, Cl.mul_one, Cl.smul_mul, (unit_norm hu).1]
  rw [h1] at h2
  have := congrFun h2 0
  rwa [smul_one_zero, smul_one_zero] at this

theorem piM_int {u : A} (hu : u ∈ cliffordUnits O5b) (r c : Fin 5) : ∃ n : ℤ, piM u r c = n :=
  vec_int (hu.2.2 _ (isVec_blade c))
    (O5b_mul_mem (O5b_mul_mem hu.1.1 (blade_mem c)) (rev_mem hu.1.1)) r

theorem unit_vec5 (v : Fin 5 → ℚ) (hint : ∀ r, ∃ n : ℤ, v r = n) (h : ∑ r, v r ^ 2 = 1) :
    ∃ r, (v r = 1 ∨ v r = -1) ∧ ∀ r', r' ≠ r → v r' = 0 := by
  choose n hn using hint
  have hsum : ∑ r, n r ^ 2 = (1 : ℤ) := by
    have : ∑ r, ((n r : ℚ)) ^ 2 = 1 := by simpa [hn] using h
    exact_mod_cast this
  obtain ⟨t, ht⟩ : ∃ t, n t ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at hsum
  have hle : n t ^ 2 ≤ 1 := hsum ▸ Finset.single_le_sum (f := fun s => n s ^ 2)
    (fun s _ => sq_nonneg (n s)) (Finset.mem_univ t)
  have hpos : 0 < n t ^ 2 := by positivity
  have hnt : n t ^ 2 = 1 := by omega
  have hrest : ∀ s, s ≠ t → n s = 0 := by
    have e := Finset.add_sum_erase Finset.univ (fun s => n s ^ 2) (Finset.mem_univ t)
    rw [hsum, hnt] at e
    have h0 : ∑ s ∈ Finset.univ.erase t, n s ^ 2 = 0 := by omega
    intro s hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 s
      (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  refine ⟨t, ?_, fun s hs => by rw [hn, hrest s hs]; simp⟩
  rw [sq] at hnt
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnt with h1 | h1
  · left; rw [hn, h1]; simp
  · right; rw [hn, h1]; simp

/-- `M` is a signed permutation matrix: `M e_c = ε_c e_{σ c}`. -/
structure SP (M : Matrix (Fin 5) (Fin 5) ℚ) (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℚ) : Prop where
  eps : ∀ c, ε c = 1 ∨ ε c = -1
  ent : ∀ r c, M r c = if r = σ c then ε c else 0

theorem piM_SP {u : A} (hu : u ∈ cliffordUnits O5b) : ∃ σ ε, SP (piM u) σ ε := by
  have hcol : ∀ c, ∃ r, (piM u r c = 1 ∨ piM u r c = -1) ∧ ∀ r', r' ≠ r → piM u r' c = 0 :=
    fun c => unit_vec5 _ (fun r => piM_int hu r c) (by
      have := iso hu (Pi.single c 1)
      simpa [mulVec, dotProduct, Pi.single_apply] using this)
  choose σf hσ using hcol
  have hinj : Function.Injective σf := by
    intro c c' hcc
    by_contra hne
    have h := iso hu (Pi.single c (1 : ℚ) + Pi.single c' (1 : ℚ))
    have hrhs : ∑ k, (Pi.single c (1 : ℚ) + Pi.single c' (1 : ℚ) : Fin 5 → ℚ) k ^ 2 = 2 := by
      rw [Finset.sum_eq_add_of_mem c c' (Finset.mem_univ _) (Finset.mem_univ _) hne]
      · simp [hne, Ne.symm hne]; norm_num
      · intro k _ hk; simp [hk.1, hk.2]
    have hv : ∀ r, (piM u *ᵥ (Pi.single c (1 : ℚ) + Pi.single c' (1 : ℚ))) r =
        piM u r c + piM u r c' := by
      intro r; simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, mul_add]
    simp only [hv, hrhs] at h
    rw [Finset.sum_eq_single (σf c)] at h
    · rcases (hσ c).1 with h1 | h1 <;> rcases (hσ c').1 with h2 | h2 <;>
        rw [← hcc] at h2 <;> rw [h1, h2] at h <;> norm_num at h
    · intro r _ hr
      rw [(hσ c).2 r hr, (hσ c').2 r (hcc ▸ hr)]; norm_num
    · simp
  refine ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hinj),
    fun c => piM u (σf c) c, ⟨fun c => (hσ c).1, fun r c => ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  split_ifs with h
  · rw [h]
  · exact (hσ c).2 r h

/-! ### Closure properties of the Clifford units -/

theorem one_mem_CU : (1 : A) ∈ cliffordUnits O5b :=
  ⟨⟨O5b_isOrder.one_mem, 1, O5b_isOrder.one_mem, Cl.one_mul 1, Cl.one_mul 1⟩,
    ⟨1, by rw [conj_one, Cl.one_mul, one_smul]⟩, vpres_one⟩

theorem mul_mem_CU {u v : A} (hu : u ∈ cliffordUnits O5b) (hv : v ∈ cliffordUnits O5b) :
    u * v ∈ cliffordUnits O5b := by
  have e1 : u * v * (Cl.conj v * Cl.conj u) = 1 := by
    calc u * v * (Cl.conj v * Cl.conj u) = u * (v * Cl.conj v) * Cl.conj u := by
          simp only [mul_assoc']
      _ = 1 := by rw [(unit_norm hv).1, Cl.mul_one, (unit_norm hu).1]
  have e2 : Cl.conj v * Cl.conj u * (u * v) = 1 := by
    calc Cl.conj v * Cl.conj u * (u * v) = Cl.conj v * (Cl.conj u * u) * v := by
          simp only [mul_assoc']
      _ = 1 := by rw [(unit_norm hu).2, Cl.mul_one, (unit_norm hv).2]
  refine ⟨⟨O5b_mul_mem hu.1.1 hv.1.1, Cl.conj v * Cl.conj u,
    O5b_mul_mem (conj_mem hv.1.1) (conj_mem hu.1.1), e1, e2⟩, ⟨1, ?_⟩, vpres_mul hu.2.2 hv.2.2⟩
  rw [conj_mul, e1, one_smul]

theorem toV_single (s : Fin 5) (e : ℚ) :
    toV (fun r => if r = s then e else 0) = e • (Cl.blade (bV s).val : A) := by
  rw [toV_eq_sum, Finset.sum_eq_single s]
  · rw [if_pos rfl]
  · intro c _ hc; rw [if_neg hc, zero_smul]
  · simp

theorem sandwich_blade {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)}
    {ε : Fin 5 → ℚ} (hSP : SP (piM u) σ ε) (c : Fin 5) :
    u * Cl.blade (bV c).val * Cl.rev u = ε c • (Cl.blade (bV (σ c)).val : A) := by
  rw [← toV_ofV (hu.2.2 _ (isVec_blade c)), ← toV_single]
  congr 1
  funext r
  exact hSP.ent r c

theorem conj_mem_CU {u : A} (hu : u ∈ cliffordUnits O5b) : Cl.conj u ∈ cliffordUnits O5b := by
  obtain ⟨σ, ε, hSP⟩ := piM_SP hu
  refine ⟨⟨conj_mem hu.1.1, u, hu.1.1, (unit_norm hu).2, (unit_norm hu).1⟩,
    ⟨1, by rw [conj_conj, (unit_norm hu).2, one_smul]⟩, vpres_of_blades fun c => ?_⟩
  obtain ⟨c0, rfl⟩ := σ.surjective c
  have hb : (Cl.blade (bV (σ c0)).val : A) = ε c0 • (u * Cl.blade (bV c0).val * Cl.rev u) := by
    rw [sandwich_blade hu hSP, smul_smul]
    rcases hSP.eps c0 with h | h <;> rw [h] <;> norm_num
  have : Cl.conj u * Cl.blade (bV (σ c0)).val * Cl.rev (Cl.conj u) =
      ε c0 • (Cl.blade (bV c0).val : A) := by
    rw [hb, rev_conj, Cl.mul_smul, Cl.smul_mul]
    congr 1
    calc Cl.conj u * (u * Cl.blade (bV c0).val * Cl.rev u) * Cl.par u
        = Cl.conj u * u * Cl.blade (bV c0).val * (Cl.rev u * Cl.par u) := by
          simp only [mul_assoc']
      _ = _ := by rw [(unit_norm hu).2, rev_par hu, Cl.one_mul, Cl.mul_one]
  rw [this]
  intro k hk
  rw [Cl.smul_apply, isVec_blade c0 k hk, mul_zero]

/-! ### Coordinates of `u e_k` and `e_k u` -/

/-- The structure constants `e_a e_b = Ct a b • e_{a xor b}`. -/
def Ct : I16 → I16 → ℚ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1], ![1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1], ![1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1], ![1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1], ![1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1], ![1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1], ![1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1], ![1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1], ![1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1], ![1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1], ![1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1], ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1], ![1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1], ![1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1], ![1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1]]

theorem coef_eq : ∀ a b : I16, bladeCoef 4 G a.val b.val = Ct a b := by decide +kernel

theorem mul_blade_apply (x : A) (k j : I16) :
    (x * Cl.blade k.val : A) j = x (k ^^^ j) * Ct (k ^^^ j) k := by
  rw [Cl.mul_apply, Finset.sum_eq_single (k ^^^ j)]
  · change x (k ^^^ j) * (if (k ^^^ j ^^^ j).val = k.val then (1 : ℚ) else 0) *
      bladeCoef 4 G (k ^^^ j).val (k ^^^ j ^^^ j).val = _
    rw [xx, if_pos rfl, coef_eq]; ring
  · intro a _ ha
    change x a * (if (a ^^^ j).val = k.val then (1 : ℚ) else 0) * _ = 0
    rw [if_neg]
    · ring
    · intro h; apply ha
      have : a ^^^ j = k := Fin.ext h
      rw [← this, xx]
  · simp

theorem blade_mul_apply (k : I16) (x : A) (j : I16) :
    (Cl.blade k.val * x : A) j = Ct k (k ^^^ j) * x (k ^^^ j) := by
  rw [Cl.mul_apply, Finset.sum_eq_single k]
  · change (if k.val = k.val then (1 : ℚ) else 0) * _ * _ = _
    rw [if_pos rfl, coef_eq]; ring
  · intro a _ ha
    change (if a.val = k.val then (1 : ℚ) else 0) * _ * _ = 0
    rw [if_neg (fun h => ha (Fin.ext h))]; ring
  · simp

theorem mul_blade_eq {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)}
    {ε : Fin 5 → ℚ} (hSP : SP (piM u) σ ε) (c : Fin 5) :
    u * Cl.blade (bV c).val = ε c • (Cl.blade (bV (σ c)).val * Cl.par u) := by
  calc u * Cl.blade (bV c).val = u * Cl.blade (bV c).val * (Cl.rev u * Cl.par u) := by
        rw [rev_par hu, Cl.mul_one]
    _ = u * Cl.blade (bV c).val * Cl.rev u * Cl.par u := by simp only [mul_assoc']
    _ = _ := by rw [sandwich_blade hu hSP, Cl.smul_mul]

/-- The coordinate form of `u e_c = ε_c e_{σ c} u'`. -/
theorem rel_SP {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)}
    {ε : Fin 5 → ℚ} (hSP : SP (piM u) σ ε) (c : Fin 5) (j : I16) :
    u (bV c ^^^ j) * Ct (bV c ^^^ j) (bV c) =
      ε c * (Ct (bV (σ c)) (bV (σ c) ^^^ j) * (ps (bV (σ c) ^^^ j) * u (bV (σ c) ^^^ j))) := by
  have := congrFun (mul_blade_eq hu hSP c) j
  rwa [mul_blade_apply, Cl.smul_apply, blade_mul_apply, par_apply] at this

theorem sum16 (f : Fin 16 → ℚ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
    f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp [Fin.sum_univ_succ]; ring

theorem norm16 {u : A} (hu : u ∈ cliffordUnits O5b) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2 +
      u 9 ^ 2 + u 10 ^ 2 + u 11 ^ 2 + u 12 ^ 2 + u 13 ^ 2 + u 14 ^ 2 + u 15 ^ 2 = 1 := by
  have h := mul_conj_zero u
  rw [(unit_norm hu).1, show (1 : A) 0 = 1 from rfl] at h
  calc _ = ∑ a : I16, u a ^ 2 := (sum16 (fun a => u a ^ 2)).symm
    _ = 1 := h.symm

/-- `√2 ∉ ℚ`, in the form `2a² ≠ 1`. -/
theorem two_sq_ne_one (a : ℚ) : ¬ 2 * a ^ 2 = 1 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨|2 * a|⁻¹ * 2, ?_⟩
  have ha : a ≠ 0 := by rintro rfl; norm_num at h
  have h2 : ((2 * a : ℚ) : ℝ) ^ 2 = 2 := by
    have : ((2 * a ^ 2 : ℚ) : ℝ) = 1 := by exact_mod_cast h
    push_cast at this ⊢; nlinarith
  have hsq : Real.sqrt 2 = |((2 * a : ℚ) : ℝ)| := by
    rw [← h2, Real.sqrt_sq_eq_abs]
  rw [hsq]
  have hpos : (0 : ℝ) < |((2 * a : ℚ) : ℝ)| := by
    apply abs_pos.mpr; push_cast; simpa using ha
  have : |((2 * a : ℚ) : ℝ)| ^ 2 = 2 := by rw [sq_abs, h2]
  push_cast
  field_simp
  push_cast at this
  nlinarith [this]


/-- A Clifford unit of `𝒪_{5,!}` acting trivially on `V` is `±1`. -/
theorem case_I {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ}
    (hSP : SP (piM u) σ ε) (hs0 : σ 0 = 0) (hs1 : σ 1 = 1) (hs2 : σ 2 = 2) (hs3 : σ 3 = 3) (_hs4 : σ 4 = 4)
    (he0 : ε 0 = 1) (he1 : ε 1 = 1) (he2 : ε 2 = 1) (he3 : ε 3 = 1) (_he4 : ε 4 = 1) :
    u = 1 ∨ u = -1 := by
  have r0_1 : u 1 = (-1) * u 1 := by
    have h := rel_SP hu hSP 0 1
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_2 : u 2 = (-1) * u 2 := by
    have h := rel_SP hu hSP 0 2
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_4 : u 4 = (-1) * u 4 := by
    have h := rel_SP hu hSP 0 4
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_7 : u 7 = (-1) * u 7 := by
    have h := rel_SP hu hSP 0 7
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_8 : u 8 = (-1) * u 8 := by
    have h := rel_SP hu hSP 0 8
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_11 : u 11 = (-1) * u 11 := by
    have h := rel_SP hu hSP 0 11
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_13 : u 13 = (-1) * u 13 := by
    have h := rel_SP hu hSP 0 13
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_14 : u 14 = (-1) * u 14 := by
    have h := rel_SP hu hSP 0 14
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_2 : u 3 = (-1) * u 3 := by
    have h := rel_SP hu hSP 1 2
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_4 : u 5 = (-1) * u 5 := by
    have h := rel_SP hu hSP 1 4
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_8 : u 9 = (-1) * u 9 := by
    have h := rel_SP hu hSP 1 8
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_14 : u 15 = (-1) * u 15 := by
    have h := rel_SP hu hSP 1 14
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_4 : u 6 = (-1) * u 6 := by
    have h := rel_SP hu hSP 2 4
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_8 : u 10 = (-1) * u 10 := by
    have h := rel_SP hu hSP 2 8
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r3_8 : u 12 = (-1) * u 12 := by
    have h := rel_SP hu hSP 3 8
    rw [hs3, he3] at h
    simp [bV, Ct, ps] at h
    linarith
  have z1 : u 1 = 0 := by linear_combination (1/2) * r0_1
  have z2 : u 2 = 0 := by linear_combination (1/2) * r0_2
  have z3 : u 3 = 0 := by linear_combination (1/2) * r1_2
  have z4 : u 4 = 0 := by linear_combination (1/2) * r0_4
  have z5 : u 5 = 0 := by linear_combination (1/2) * r1_4
  have z6 : u 6 = 0 := by linear_combination (1/2) * r2_4
  have z7 : u 7 = 0 := by linear_combination (1/2) * r0_7
  have z8 : u 8 = 0 := by linear_combination (1/2) * r0_8
  have z9 : u 9 = 0 := by linear_combination (1/2) * r1_8
  have z10 : u 10 = 0 := by linear_combination (1/2) * r2_8
  have z11 : u 11 = 0 := by linear_combination (1/2) * r0_11
  have z12 : u 12 = 0 := by linear_combination (1/2) * r3_8
  have z13 : u 13 = 0 := by linear_combination (1/2) * r0_13
  have z14 : u 14 = 0 := by linear_combination (1/2) * r0_14
  have z15 : u 15 = 0 := by linear_combination (1/2) * r1_14
  have hn := norm16 hu
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15] at hn
  have h0 : u 0 = 1 ∨ u 0 = -1 := by
    have : (u 0 - 1) * (u 0 + 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h0 with h0 | h0
  · left; funext k; fin_cases k <;> simp [one_apply, h0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]
  · right; funext k; fin_cases k <;> simp [one_apply, h0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15]

/-- No Clifford unit of `𝒪_{5,!}` acts on `V` by `diag(1,1,1,1,-1)`. -/
theorem case_N4 {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ}
    (hSP : SP (piM u) σ ε) (hs0 : σ 0 = 0) (hs1 : σ 1 = 1) (hs2 : σ 2 = 2) (hs3 : σ 3 = 3) (hs4 : σ 4 = 4)
    (he0 : ε 0 = 1) (he1 : ε 1 = 1) (he2 : ε 2 = 1) (he3 : ε 3 = 1) (he4 : ε 4 = (-1)) :
    False := by
  have r0_1 : u 1 = (-1) * u 1 := by
    have h := rel_SP hu hSP 0 1
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_2 : u 2 = (-1) * u 2 := by
    have h := rel_SP hu hSP 0 2
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_4 : u 4 = (-1) * u 4 := by
    have h := rel_SP hu hSP 0 4
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_7 : u 7 = (-1) * u 7 := by
    have h := rel_SP hu hSP 0 7
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_8 : u 8 = (-1) * u 8 := by
    have h := rel_SP hu hSP 0 8
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_11 : u 11 = (-1) * u 11 := by
    have h := rel_SP hu hSP 0 11
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_13 : u 13 = (-1) * u 13 := by
    have h := rel_SP hu hSP 0 13
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_14 : u 14 = (-1) * u 14 := by
    have h := rel_SP hu hSP 0 14
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_2 : u 3 = (-1) * u 3 := by
    have h := rel_SP hu hSP 1 2
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_4 : u 5 = (-1) * u 5 := by
    have h := rel_SP hu hSP 1 4
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_8 : u 9 = (-1) * u 9 := by
    have h := rel_SP hu hSP 1 8
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_14 : u 15 = (-1) * u 15 := by
    have h := rel_SP hu hSP 1 14
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_4 : u 6 = (-1) * u 6 := by
    have h := rel_SP hu hSP 2 4
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_8 : u 10 = (-1) * u 10 := by
    have h := rel_SP hu hSP 2 8
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r3_8 : u 12 = (-1) * u 12 := by
    have h := rel_SP hu hSP 3 8
    rw [hs3, he3] at h
    simp [bV, Ct, ps] at h
    linarith
  have r4_8 : u 0 = (-1) * u 0 := by
    have h := rel_SP hu hSP 4 8
    rw [hs4, he4] at h
    simp [bV, Ct, ps] at h
    linarith
  have z0 : u 0 = 0 := by linear_combination (1/2) * r4_8
  have z1 : u 1 = 0 := by linear_combination (1/2) * r0_1
  have z2 : u 2 = 0 := by linear_combination (1/2) * r0_2
  have z3 : u 3 = 0 := by linear_combination (1/2) * r1_2
  have z4 : u 4 = 0 := by linear_combination (1/2) * r0_4
  have z5 : u 5 = 0 := by linear_combination (1/2) * r1_4
  have z6 : u 6 = 0 := by linear_combination (1/2) * r2_4
  have z7 : u 7 = 0 := by linear_combination (1/2) * r0_7
  have z8 : u 8 = 0 := by linear_combination (1/2) * r0_8
  have z9 : u 9 = 0 := by linear_combination (1/2) * r1_8
  have z10 : u 10 = 0 := by linear_combination (1/2) * r2_8
  have z11 : u 11 = 0 := by linear_combination (1/2) * r0_11
  have z12 : u 12 = 0 := by linear_combination (1/2) * r3_8
  have z13 : u 13 = 0 := by linear_combination (1/2) * r0_13
  have z14 : u 14 = 0 := by linear_combination (1/2) * r0_14
  have z15 : u 15 = 0 := by linear_combination (1/2) * r1_14
  have hn := norm16 hu
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15] at hn
  norm_num at hn

/-- No Clifford unit of `𝒪_{5,!}` acts on `V` by `e₃ ↦ e₄, e₄ ↦ e₃`. -/
theorem case_Spp {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ}
    (hSP : SP (piM u) σ ε) (hs0 : σ 0 = 0) (hs1 : σ 1 = 1) (hs2 : σ 2 = 2) (hs3 : σ 3 = 4) (hs4 : σ 4 = 3)
    (he0 : ε 0 = 1) (he1 : ε 1 = 1) (he2 : ε 2 = 1) (he3 : ε 3 = 1) (he4 : ε 4 = 1) :
    False := by
  have r0_1 : u 1 = (-1) * u 1 := by
    have h := rel_SP hu hSP 0 1
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_2 : u 2 = (-1) * u 2 := by
    have h := rel_SP hu hSP 0 2
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_4 : u 4 = (-1) * u 4 := by
    have h := rel_SP hu hSP 0 4
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_7 : u 7 = (-1) * u 7 := by
    have h := rel_SP hu hSP 0 7
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_8 : u 8 = (-1) * u 8 := by
    have h := rel_SP hu hSP 0 8
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_11 : u 11 = (-1) * u 11 := by
    have h := rel_SP hu hSP 0 11
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_13 : u 13 = (-1) * u 13 := by
    have h := rel_SP hu hSP 0 13
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_14 : u 14 = (-1) * u 14 := by
    have h := rel_SP hu hSP 0 14
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_2 : u 3 = (-1) * u 3 := by
    have h := rel_SP hu hSP 1 2
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_4 : u 5 = (-1) * u 5 := by
    have h := rel_SP hu hSP 1 4
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_8 : u 9 = (-1) * u 9 := by
    have h := rel_SP hu hSP 1 8
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_14 : u 15 = (-1) * u 15 := by
    have h := rel_SP hu hSP 1 14
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_4 : u 6 = (-1) * u 6 := by
    have h := rel_SP hu hSP 2 4
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_8 : u 10 = (-1) * u 10 := by
    have h := rel_SP hu hSP 2 8
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r3_4 : u 0 = 1 * u 12 := by
    have h := rel_SP hu hSP 3 4
    rw [hs3, he3] at h
    simp [bV, Ct, ps] at h
    linarith
  have r4_4 : u 12 = (-1) * u 0 := by
    have h := rel_SP hu hSP 4 4
    rw [hs4, he4] at h
    simp [bV, Ct, ps] at h
    linarith
  have z0 : u 0 = 0 := by linear_combination (1/2) * r3_4 + (1/2) * r4_4
  have z1 : u 1 = 0 := by linear_combination (1/2) * r0_1
  have z2 : u 2 = 0 := by linear_combination (1/2) * r0_2
  have z3 : u 3 = 0 := by linear_combination (1/2) * r1_2
  have z4 : u 4 = 0 := by linear_combination (1/2) * r0_4
  have z5 : u 5 = 0 := by linear_combination (1/2) * r1_4
  have z6 : u 6 = 0 := by linear_combination (1/2) * r2_4
  have z7 : u 7 = 0 := by linear_combination (1/2) * r0_7
  have z8 : u 8 = 0 := by linear_combination (1/2) * r0_8
  have z9 : u 9 = 0 := by linear_combination (1/2) * r1_8
  have z10 : u 10 = 0 := by linear_combination (1/2) * r2_8
  have z11 : u 11 = 0 := by linear_combination (1/2) * r0_11
  have z12 : u 12 = 0 := by linear_combination (-1/2) * r3_4 + (1/2) * r4_4
  have z13 : u 13 = 0 := by linear_combination (1/2) * r0_13
  have z14 : u 14 = 0 := by linear_combination (1/2) * r0_14
  have z15 : u 15 = 0 := by linear_combination (1/2) * r1_14
  have hn := norm16 hu
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15] at hn
  norm_num at hn

/-- No Clifford unit of `𝒪_{5,!}` acts on `V` by `e₃ ↦ -e₄, e₄ ↦ -e₃`. -/
theorem case_Smm {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ}
    (hSP : SP (piM u) σ ε) (hs0 : σ 0 = 0) (hs1 : σ 1 = 1) (hs2 : σ 2 = 2) (hs3 : σ 3 = 4) (hs4 : σ 4 = 3)
    (he0 : ε 0 = 1) (he1 : ε 1 = 1) (he2 : ε 2 = 1) (he3 : ε 3 = (-1)) (he4 : ε 4 = (-1)) :
    False := by
  have r0_1 : u 1 = (-1) * u 1 := by
    have h := rel_SP hu hSP 0 1
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_2 : u 2 = (-1) * u 2 := by
    have h := rel_SP hu hSP 0 2
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_4 : u 4 = (-1) * u 4 := by
    have h := rel_SP hu hSP 0 4
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_7 : u 7 = (-1) * u 7 := by
    have h := rel_SP hu hSP 0 7
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_8 : u 8 = (-1) * u 8 := by
    have h := rel_SP hu hSP 0 8
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_11 : u 11 = (-1) * u 11 := by
    have h := rel_SP hu hSP 0 11
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_13 : u 13 = (-1) * u 13 := by
    have h := rel_SP hu hSP 0 13
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_14 : u 14 = (-1) * u 14 := by
    have h := rel_SP hu hSP 0 14
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_2 : u 3 = (-1) * u 3 := by
    have h := rel_SP hu hSP 1 2
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_4 : u 5 = (-1) * u 5 := by
    have h := rel_SP hu hSP 1 4
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_8 : u 9 = (-1) * u 9 := by
    have h := rel_SP hu hSP 1 8
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_14 : u 15 = (-1) * u 15 := by
    have h := rel_SP hu hSP 1 14
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_4 : u 6 = (-1) * u 6 := by
    have h := rel_SP hu hSP 2 4
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_8 : u 10 = (-1) * u 10 := by
    have h := rel_SP hu hSP 2 8
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r3_4 : u 0 = (-1) * u 12 := by
    have h := rel_SP hu hSP 3 4
    rw [hs3, he3] at h
    simp [bV, Ct, ps] at h
    linarith
  have r4_4 : u 12 = 1 * u 0 := by
    have h := rel_SP hu hSP 4 4
    rw [hs4, he4] at h
    simp [bV, Ct, ps] at h
    linarith
  have z0 : u 0 = 0 := by linear_combination (1/2) * r3_4 + (-1/2) * r4_4
  have z1 : u 1 = 0 := by linear_combination (1/2) * r0_1
  have z2 : u 2 = 0 := by linear_combination (1/2) * r0_2
  have z3 : u 3 = 0 := by linear_combination (1/2) * r1_2
  have z4 : u 4 = 0 := by linear_combination (1/2) * r0_4
  have z5 : u 5 = 0 := by linear_combination (1/2) * r1_4
  have z6 : u 6 = 0 := by linear_combination (1/2) * r2_4
  have z7 : u 7 = 0 := by linear_combination (1/2) * r0_7
  have z8 : u 8 = 0 := by linear_combination (1/2) * r0_8
  have z9 : u 9 = 0 := by linear_combination (1/2) * r1_8
  have z10 : u 10 = 0 := by linear_combination (1/2) * r2_8
  have z11 : u 11 = 0 := by linear_combination (1/2) * r0_11
  have z12 : u 12 = 0 := by linear_combination (1/2) * r3_4 + (1/2) * r4_4
  have z13 : u 13 = 0 := by linear_combination (1/2) * r0_13
  have z14 : u 14 = 0 := by linear_combination (1/2) * r0_14
  have z15 : u 15 = 0 := by linear_combination (1/2) * r1_14
  have hn := norm16 hu
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15] at hn
  norm_num at hn

/-- No Clifford unit of `𝒪_{5,!}` acts on `V` by `e₃ ↦ -e₄, e₄ ↦ e₃`. -/
theorem case_Smp {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ}
    (hSP : SP (piM u) σ ε) (hs0 : σ 0 = 0) (hs1 : σ 1 = 1) (hs2 : σ 2 = 2) (hs3 : σ 3 = 4) (_hs4 : σ 4 = 3)
    (he0 : ε 0 = 1) (he1 : ε 1 = 1) (he2 : ε 2 = 1) (he3 : ε 3 = (-1)) (_he4 : ε 4 = 1) :
    False := by
  have r0_1 : u 1 = (-1) * u 1 := by
    have h := rel_SP hu hSP 0 1
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_2 : u 2 = (-1) * u 2 := by
    have h := rel_SP hu hSP 0 2
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_4 : u 4 = (-1) * u 4 := by
    have h := rel_SP hu hSP 0 4
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_7 : u 7 = (-1) * u 7 := by
    have h := rel_SP hu hSP 0 7
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_8 : u 8 = (-1) * u 8 := by
    have h := rel_SP hu hSP 0 8
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_11 : u 11 = (-1) * u 11 := by
    have h := rel_SP hu hSP 0 11
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_13 : u 13 = (-1) * u 13 := by
    have h := rel_SP hu hSP 0 13
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_14 : u 14 = (-1) * u 14 := by
    have h := rel_SP hu hSP 0 14
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_2 : u 3 = (-1) * u 3 := by
    have h := rel_SP hu hSP 1 2
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_4 : u 5 = (-1) * u 5 := by
    have h := rel_SP hu hSP 1 4
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_8 : u 9 = (-1) * u 9 := by
    have h := rel_SP hu hSP 1 8
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_14 : u 15 = (-1) * u 15 := by
    have h := rel_SP hu hSP 1 14
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_4 : u 6 = (-1) * u 6 := by
    have h := rel_SP hu hSP 2 4
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_8 : u 10 = (-1) * u 10 := by
    have h := rel_SP hu hSP 2 8
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r3_4 : u 0 = (-1) * u 12 := by
    have h := rel_SP hu hSP 3 4
    rw [hs3, he3] at h
    simp [bV, Ct, ps] at h
    linarith
  have z1 : u 1 = 0 := by linear_combination (1/2) * r0_1
  have z2 : u 2 = 0 := by linear_combination (1/2) * r0_2
  have z3 : u 3 = 0 := by linear_combination (1/2) * r1_2
  have z4 : u 4 = 0 := by linear_combination (1/2) * r0_4
  have z5 : u 5 = 0 := by linear_combination (1/2) * r1_4
  have z6 : u 6 = 0 := by linear_combination (1/2) * r2_4
  have z7 : u 7 = 0 := by linear_combination (1/2) * r0_7
  have z8 : u 8 = 0 := by linear_combination (1/2) * r0_8
  have z9 : u 9 = 0 := by linear_combination (1/2) * r1_8
  have z10 : u 10 = 0 := by linear_combination (1/2) * r2_8
  have z11 : u 11 = 0 := by linear_combination (1/2) * r0_11
  have z13 : u 13 = 0 := by linear_combination (1/2) * r0_13
  have z14 : u 14 = 0 := by linear_combination (1/2) * r0_14
  have z15 : u 15 = 0 := by linear_combination (1/2) * r1_14
  have z12 : u 12 = (-1) * u 0 := by linear_combination 1 * r3_4
  have hn := norm16 hu
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14, z15, z12] at hn
  exact two_sq_ne_one (u 0) (by linear_combination hn)

/-- No Clifford unit of `𝒪_{5,!}` acts on `V` by `e₃ ↦ e₄, e₄ ↦ -e₃`. -/
theorem case_Spm {u : A} (hu : u ∈ cliffordUnits O5b) {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ}
    (hSP : SP (piM u) σ ε) (hs0 : σ 0 = 0) (hs1 : σ 1 = 1) (hs2 : σ 2 = 2) (hs3 : σ 3 = 4) (_hs4 : σ 4 = 3)
    (he0 : ε 0 = 1) (he1 : ε 1 = 1) (he2 : ε 2 = 1) (he3 : ε 3 = 1) (_he4 : ε 4 = (-1)) :
    False := by
  have r0_1 : u 1 = (-1) * u 1 := by
    have h := rel_SP hu hSP 0 1
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_2 : u 2 = (-1) * u 2 := by
    have h := rel_SP hu hSP 0 2
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_4 : u 4 = (-1) * u 4 := by
    have h := rel_SP hu hSP 0 4
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_7 : u 7 = (-1) * u 7 := by
    have h := rel_SP hu hSP 0 7
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_8 : u 8 = (-1) * u 8 := by
    have h := rel_SP hu hSP 0 8
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_11 : u 11 = (-1) * u 11 := by
    have h := rel_SP hu hSP 0 11
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_13 : u 13 = (-1) * u 13 := by
    have h := rel_SP hu hSP 0 13
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r0_14 : u 14 = (-1) * u 14 := by
    have h := rel_SP hu hSP 0 14
    rw [hs0, he0] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_2 : u 3 = (-1) * u 3 := by
    have h := rel_SP hu hSP 1 2
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_4 : u 5 = (-1) * u 5 := by
    have h := rel_SP hu hSP 1 4
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_8 : u 9 = (-1) * u 9 := by
    have h := rel_SP hu hSP 1 8
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r1_14 : u 15 = (-1) * u 15 := by
    have h := rel_SP hu hSP 1 14
    rw [hs1, he1] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_4 : u 6 = (-1) * u 6 := by
    have h := rel_SP hu hSP 2 4
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r2_8 : u 10 = (-1) * u 10 := by
    have h := rel_SP hu hSP 2 8
    rw [hs2, he2] at h
    simp [bV, Ct, ps] at h
    linarith
  have r3_4 : u 0 = 1 * u 12 := by
    have h := rel_SP hu hSP 3 4
    rw [hs3, he3] at h
    simp [bV, Ct, ps] at h
    linarith
  have z1 : u 1 = 0 := by linear_combination (1/2) * r0_1
  have z2 : u 2 = 0 := by linear_combination (1/2) * r0_2
  have z3 : u 3 = 0 := by linear_combination (1/2) * r1_2
  have z4 : u 4 = 0 := by linear_combination (1/2) * r0_4
  have z5 : u 5 = 0 := by linear_combination (1/2) * r1_4
  have z6 : u 6 = 0 := by linear_combination (1/2) * r2_4
  have z7 : u 7 = 0 := by linear_combination (1/2) * r0_7
  have z8 : u 8 = 0 := by linear_combination (1/2) * r0_8
  have z9 : u 9 = 0 := by linear_combination (1/2) * r1_8
  have z10 : u 10 = 0 := by linear_combination (1/2) * r2_8
  have z11 : u 11 = 0 := by linear_combination (1/2) * r0_11
  have z13 : u 13 = 0 := by linear_combination (1/2) * r0_13
  have z14 : u 14 = 0 := by linear_combination (1/2) * r0_14
  have z15 : u 15 = 0 := by linear_combination (1/2) * r1_14
  have z12 : u 12 = 1 * u 0 := by linear_combination (-1) * r3_4
  have hn := norm16 hu
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z13, z14, z15, z12] at hn
  exact two_sq_ne_one (u 0) (by linear_combination hn)

/-! ### Six explicit Clifford units of `𝒪_{5,!}` -/

theorem mem_CU_of_check (g : A) (h1 : latCheck O5bD g = true)
    (h2 : latCheck O5bD (Cl.conj g) = true) (h3 : g * Cl.conj g = 1) (h4 : Cl.conj g * g = 1)
    (h5 : ∀ c, Cl.IsVec (g * Cl.blade (bV c).val * Cl.rev g)) : g ∈ cliffordUnits O5b :=
  ⟨⟨(mem_O5b_iff g).2 h1, Cl.conj g, (mem_O5b_iff _).2 h2, h3, h4⟩, ⟨1, by rw [h3, one_smul]⟩,
    vpres_of_blades h5⟩

/-- `x ↦ u x u*` on `V ⊗ ℝ = ℝ⁵` (the `ℝ`-linear extension of `piM u`). -/
def actM (u : A) (z : Fin 5 → ℝ) : Fin 5 → ℝ := fun r => ∑ c, (piM u r c : ℝ) * z c

/-- A Clifford unit acting on `V` by `(x₀, x₁, x₂, x₃, x₄) ↦ (x₁, x₀, x₂, x₄, x₃)`. -/
def gA : A := Cl.mk ![0, 0, 0, 0, 1/2, -1/2, 0, 0, -1/2, 1/2, 0, 0, 0, 0, 0, 0]

theorem gA_mem : gA ∈ cliffordUnits O5b :=
  mem_CU_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem piM_gA : piM gA = !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0] := by
  apply eq_of_matBeq; decide +kernel

theorem actM_gA (y : Fin 5 → ℝ) : actM gA y = ![y 1, y 0, y 2, y 4, y 3] := by
  funext r; fin_cases r <;> simp [actM, piM_gA, Fin.sum_univ_five]

/-- A Clifford unit acting on `V` by `(x₀, x₁, x₂, x₃, x₄) ↦ (x₀, x₂, x₁, x₄, x₃)`. -/
def gB : A := Cl.mk ![0, 0, 0, 0, 0, 1/2, -1/2, 0, 0, -1/2, 1/2, 0, 0, 0, 0, 0]

theorem gB_mem : gB ∈ cliffordUnits O5b :=
  mem_CU_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem piM_gB : piM gB = !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0] := by
  apply eq_of_matBeq; decide +kernel

theorem actM_gB (y : Fin 5 → ℝ) : actM gB y = ![y 0, y 2, y 1, y 4, y 3] := by
  funext r; fin_cases r <;> simp [actM, piM_gB, Fin.sum_univ_five]

/-- A Clifford unit acting on `V` by `(x₀, x₁, x₂, x₃, x₄) ↦ (x₀, x₁, x₃, x₄, x₂)`. -/
def gC : A := Cl.mk ![-1/2, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, -1/2, 0, 1/2, 0, 0, 0]

theorem gC_mem : gC ∈ cliffordUnits O5b :=
  mem_CU_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem piM_gC : piM gC = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0] := by
  apply eq_of_matBeq; decide +kernel

theorem actM_gC (y : Fin 5 → ℝ) : actM gC y = ![y 0, y 1, y 3, y 4, y 2] := by
  funext r; fin_cases r <;> simp [actM, piM_gC, Fin.sum_univ_five]

/-- A Clifford unit acting on `V` by `(x₀, x₁, x₂, x₃, x₄) ↦ (x₀, x₁, x₄, x₂, x₃)`. -/
def gD : A := Cl.mk ![1/2, 0, 0, 0, 0, 0, 1/2, 0, 0, 0, -1/2, 0, 1/2, 0, 0, 0]

theorem gD_mem : gD ∈ cliffordUnits O5b :=
  mem_CU_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem piM_gD : piM gD = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0] := by
  apply eq_of_matBeq; decide +kernel

theorem actM_gD (y : Fin 5 → ℝ) : actM gD y = ![y 0, y 1, y 4, y 2, y 3] := by
  funext r; fin_cases r <;> simp [actM, piM_gD, Fin.sum_univ_five]

/-- A Clifford unit acting on `V` by `(x₀, x₁, x₂, x₃, x₄) ↦ (x₀, x₁, -x₄, -x₂, x₃)`. -/
def gE : A := Cl.mk ![1/2, 0, 0, 0, 0, 0, -1/2, 0, 0, 0, 1/2, 0, 1/2, 0, 0, 0]

theorem gE_mem : gE ∈ cliffordUnits O5b :=
  mem_CU_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem piM_gE : piM gE = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, -1; 0, 0, -1, 0, 0; 0, 0, 0, 1, 0] := by
  apply eq_of_matBeq; decide +kernel

theorem actM_gE (y : Fin 5 → ℝ) : actM gE y = ![y 0, y 1, -y 4, -y 2, y 3] := by
  funext r; fin_cases r <;> simp [actM, piM_gE, Fin.sum_univ_five]

/-- A Clifford unit acting on `V` by `(x₀, x₁, x₂, x₃, x₄) ↦ (x₀, x₁, x₂, -x₃, -x₄)`. -/
def gF : A := Cl.mk ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

theorem gF_mem : gF ∈ cliffordUnits O5b :=
  mem_CU_of_check _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem piM_gF : piM gF = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1] := by
  apply eq_of_matBeq; decide +kernel

theorem actM_gF (y : Fin 5 → ℝ) : actM gF y = ![y 0, y 1, y 2, -y 3, -y 4] := by
  funext r; fin_cases r <;> simp [actM, piM_gF, Fin.sum_univ_five]

/-! ### The action of `Γ_∞` on `V ⊗ ℝ` -/

theorem actM_mul {u v : A} (hu : VPres u) (hv : VPres v) (z : Fin 5 → ℝ) :
    actM (u * v) z = actM u (actM v z) := by
  funext r
  simp only [actM, piM_mul hu hv, Matrix.mul_apply]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring

theorem actM_one (z : Fin 5 → ℝ) : actM 1 z = z := by
  funext r
  simp only [actM, piM_one, Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem actM_SP {u : A} {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ} (h : SP (piM u) σ ε)
    (z : Fin 5 → ℝ) (c : Fin 5) : actM u z (σ c) = ε c * z c := by
  simp only [actM, h.ent]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [if_neg (fun h' => hc' (σ.injective h').symm)]; simp
  · simp

theorem abs_actM_SP {u : A} {σ : Equiv.Perm (Fin 5)} {ε : Fin 5 → ℚ} (h : SP (piM u) σ ε)
    (z : Fin 5 → ℝ) (c : Fin 5) : |actM u z (σ c)| = |z c| := by
  rw [actM_SP h, abs_mul]
  rcases h.eps c with e | e <;> rw [e] <;> simp

/-- `τ_w π_u = (u, w u'; 0, u')` (with `π_u = diag(u, u')`, `u' = (u*)⁻¹` for `u ū = 1`). -/
theorem tau_mul_piU (u w : A) :
    M2.tau w * M2.piU u = ⟨u, w * Cl.par u, 0, Cl.par u⟩ := by
  show (⟨1 * u + w * 0, 1 * 0 + w * Cl.par u, 0 * u + 1 * 0, 0 * 0 + 1 * Cl.par u⟩ : M2 4 G) = _
  simp only [Cl.one_mul, Cl.mul_zero, Cl.zero_mul, add_zero, zero_add]

/-- `Γ_∞ ⊂ PSL₂(𝒪_{5,!})`, through its representing matrices `τ_w π_u`, `w ∈ Vec(𝒪_{5,!})`,
`u ∈ 𝒪_{5,!}^×` (`lem:stabilizer-of-infinity`). -/
def gammaInf : Set (M2 4 G) :=
  {γ | ∃ u ∈ cliffordUnits O5b, ∃ w : A, Cl.IsVec w ∧ w ∈ O5b ∧ γ = M2.tau w * M2.piU u}

/-- The action of `γ = (a b; 0 d) ∈ Γ_∞` on `V ⊗ ℝ = ℝ⁵`:
`x ↦ (a x + b) d⁻¹ = a x a* + b a*` (for `γ ∈ Γ_∞`, `d⁻¹ = a*`), with `x ↦ a x a*` extended
`ℝ`-linearly from `V` to `V ⊗ ℝ`. -/
noncomputable def act (γ : M2 4 G) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun r => ∑ c, (piM γ.a r c : ℝ) * x c + (ofV (γ.b * Cl.rev γ.a) r : ℝ)

theorem act_tau_piU {u : A} (hu : u ∈ cliffordUnits O5b) (w : A) (x : Fin 5 → ℝ) :
    act (M2.tau w * M2.piU u) x = fun r => actM u x r + (ofV w r : ℝ) := by
  rw [tau_mul_piU]
  funext r
  simp only [act, actM]
  rw [← mul_assoc', par_rev hu, Cl.mul_one]

/-- In `Γ_∞`, `d⁻¹ = a*`: here `d = u'`, `a* = u*`, and `u' u* = u* u' = 1`. -/
theorem d_inv_eq {u : A} (hu : u ∈ cliffordUnits O5b) :
    Cl.par u * Cl.rev u = 1 ∧ Cl.rev u * Cl.par u = 1 := ⟨par_rev hu, rev_par hu⟩

/-! ### The domain -/

/-- The open region of `prop:fd-inf-oddball`: (1) `x_i < 1/2` (`0 ≤ i ≤ 4`); (2) `x_i > 0`
(`0 ≤ i ≤ 3`); (3) `x₄ > -1/2`; (4) `x_i > x_{i+1}` (`0 ≤ i ≤ 2`); (5) `x₂ > x₄`, `x₂ > -x₄`. -/
def Dodd : Set (Fin 5 → ℝ) :=
  {x | (∀ i, x i < 1 / 2) ∧ (∀ i : Fin 5, i.val ≤ 3 → 0 < x i) ∧ -1 / 2 < x 4 ∧
    (x 1 < x 0 ∧ x 2 < x 1 ∧ x 3 < x 2) ∧ (x 4 < x 2 ∧ -x 4 < x 2)}

theorem mem_Dodd {x : Fin 5 → ℝ} : x ∈ Dodd ↔
    x 0 < 1 / 2 ∧ x 1 < 1 / 2 ∧ x 2 < 1 / 2 ∧ x 3 < 1 / 2 ∧ x 4 < 1 / 2 ∧
    0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 ∧ -1 / 2 < x 4 ∧
    x 1 < x 0 ∧ x 2 < x 1 ∧ x 3 < x 2 ∧ x 4 < x 2 ∧ -x 4 < x 2 := by
  constructor
  · rintro ⟨h1, h2, h3, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨h1 0, h1 1, h1 2, h1 3, h1 4, h2 0 (by decide), h2 1 (by decide), h2 2 (by decide),
      h2 3 (by decide), h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun i => ?_, fun i hi => ?_, h3, ⟨h4, h5, h6⟩, h7, h8⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> first | assumption | (simp at hi)

theorem isOpen_Dodd : IsOpen Dodd := by
  have e : Dodd = {x | x 0 < 1 / 2} ∩ {x | x 1 < 1 / 2} ∩ {x | x 2 < 1 / 2} ∩ {x | x 3 < 1 / 2} ∩
      {x | x 4 < 1 / 2} ∩ {x | 0 < x 0} ∩ {x | 0 < x 1} ∩ {x | 0 < x 2} ∩ {x | 0 < x 3} ∩
      {x | -1 / 2 < x 4} ∩ {x | x 1 < x 0} ∩ {x | x 2 < x 1} ∩ {x | x 3 < x 2} ∩
      {x | x 4 < x 2} ∩ {x | -x 4 < x 2} := by
    ext x; rw [mem_Dodd]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [e]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The closed region (all inequalities non-strict). -/
def Dcl : Set (Fin 5 → ℝ) :=
  {x | x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2 ∧ x 2 ≤ 1 / 2 ∧ x 3 ≤ 1 / 2 ∧ x 4 ≤ 1 / 2 ∧
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ -1 / 2 ≤ x 4 ∧
    x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ x 3 ≤ x 2 ∧ x 4 ≤ x 2 ∧ -x 4 ≤ x 2}

theorem Dcl_sub_closure {y : Fin 5 → ℝ} (hy : y ∈ Dcl) : y ∈ closure Dodd := by
  set p : Fin 5 → ℝ := ![2 / 5, 3 / 10, 1 / 5, 1 / 10, 0]
  have hseg : ∀ t : ℝ, 0 < t → t < 1 → y + t • (p - y) ∈ Dodd := by
    intro t ht0 ht1
    obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, c4, d1, d2, d3, e1, e2⟩ := hy
    have h1 : 0 ≤ 1 - t := by linarith
    rw [mem_Dodd]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 a0)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 a1)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 a2)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 a3)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 a4)]
    · nlinarith [mul_nonneg h1 b0]
    · nlinarith [mul_nonneg h1 b1]
    · nlinarith [mul_nonneg h1 b2]
    · nlinarith [mul_nonneg h1 b3]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 c4)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 d1)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 d2)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 d3)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 e1)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 e2)]
  have hc : Continuous fun t : ℝ => y + t • (p - y) := by fun_prop
  refine mem_closure_of_tendsto (f := fun t : ℝ => y + t • (p - y))
    (b := nhdsWithin (0 : ℝ) (Set.Ioi 0)) ?_ ?_
  · have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  · exact Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht => hseg t ht.1 ht.2

/-! ### Tiling -/

theorem tiling (x : Fin 5 → ℝ) :
    ∃ γ ∈ gammaInf, ∃ y ∈ closure Dodd ∩ Set.univ, act γ y = x := by
  set n : Fin 5 → ℤ := fun c => round (x c)
  set z : Fin 5 → ℝ := fun c => x c - n c
  have hz : ∀ c, |z c| ≤ 1 / 2 := fun c => abs_sub_round (x c)
  set T : Set (Fin 5 → ℝ) := {y | ∃ u ∈ cliffordUnits O5b, y = actM u z}
  have hTfin : T.Finite := by
    have hS : (Set.univ.pi fun _ : Fin 5 => Set.univ.pi fun _ : Fin 5 =>
        ({-1, 0, 1} : Set ℚ)).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.toFinite _
    refine (hS.image fun M => fun r => ∑ c, (M r c : ℝ) * z c).subset ?_
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨σ, ε, hSP⟩ := piM_SP hu
    refine ⟨piM u, ?_, rfl⟩
    intro r _ c _
    change piM u r c ∈ ({-1, 0, 1} : Set ℚ)
    rw [hSP.ent]
    split_ifs
    · rcases hSP.eps c with h | h <;> simp [h]
    · simp
  have hTne : T.Nonempty := ⟨actM 1 z, 1, one_mem_CU, rfl⟩
  set φ : (Fin 5 → ℝ) → ℝ := fun y => 3 * y 0 + 2 * y 1 + y 2
  obtain ⟨y1, hy1, hmax1⟩ := Set.exists_max_image T φ hTfin hTne
  obtain ⟨y, ⟨hyT, hyφ⟩, hmax2⟩ := Set.exists_max_image {y ∈ T | φ y = φ y1} (fun y => y 3)
    (hTfin.subset fun y hy => hy.1) ⟨y1, hy1, rfl⟩
  obtain ⟨u, hu, hyu⟩ := hyT
  have hmove : ∀ g ∈ cliffordUnits O5b, actM g y ∈ T := fun g hg =>
    ⟨g * u, mul_mem_CU hg hu, by rw [hyu, actM_mul hg.2.2 hu.2.2]⟩
  obtain ⟨σ, ε, hSP⟩ := piM_SP hu
  have hcube : ∀ r, |y r| ≤ 1 / 2 := by
    intro r; obtain ⟨c, rfl⟩ := σ.surjective r; rw [hyu, abs_actM_SP hSP]; exact hz c
  have hmx : ∀ g ∈ cliffordUnits O5b, φ (actM g y) ≤ φ y := fun g hg => by
    rw [hyφ]; exact hmax1 _ (hmove g hg)
  have i1 : y 1 ≤ y 0 := by
    have := hmx gA gA_mem; rw [actM_gA] at this; simp [φ] at this; linarith
  have i2 : y 2 ≤ y 1 := by
    have := hmx gB gB_mem; rw [actM_gB] at this; simp [φ] at this; linarith
  have i3 : y 3 ≤ y 2 := by
    have := hmx gC gC_mem; rw [actM_gC] at this; simp [φ] at this; linarith
  have i4 : y 4 ≤ y 2 := by
    have := hmx gD gD_mem; rw [actM_gD] at this; simp [φ] at this; linarith
  have i5 : -y 4 ≤ y 2 := by
    have := hmx gE gE_mem; rw [actM_gE] at this; simp [φ] at this; linarith
  have i6 : 0 ≤ y 3 := by
    by_contra h
    push Not at h
    have hmem : actM gF y ∈ {y ∈ T | φ y = φ y1} :=
      ⟨hmove gF gF_mem, by rw [actM_gF, ← hyφ]; simp [φ]⟩
    have := hmax2 _ hmem
    rw [actM_gF] at this; simp at this; linarith
  have hDcl : y ∈ Dcl := by
    have c0 := abs_le.1 (hcube 0); have c1 := abs_le.1 (hcube 1); have c2 := abs_le.1 (hcube 2)
    have c3 := abs_le.1 (hcube 3); have c4 := abs_le.1 (hcube 4)
    exact ⟨c0.2, c1.2, c2.2, c3.2, c4.2, by linarith, by linarith, by linarith, i6, by linarith [c4.1], i1, i2,
      i3, i4, i5⟩
  have hcu := conj_mem_CU hu
  refine ⟨M2.tau (toV fun c => (n c : ℚ)) * M2.piU (Cl.conj u),
    ⟨Cl.conj u, hcu, _, isVec_toV _, toV_int_mem n, rfl⟩, y, ⟨Dcl_sub_closure hDcl, Set.mem_univ _⟩,
    ?_⟩
  rw [act_tau_piU hcu, hyu, ← actM_mul hcu.2.2 hu.2.2, (unit_norm hu).2, actM_one, ofV_toV]
  funext c
  simp [z]

/-! ### Disjointness -/

theorem abs_lt_Dodd {x : Fin 5 → ℝ} (hx : x ∈ Dodd) :
    (∀ r, r ≠ 0 → |x r| < |x 0|) ∧ (∀ r, r ≠ 0 → r ≠ 1 → |x r| < |x 1|) ∧
      (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → |x r| < |x 2|) := by
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, c4, d1, d2, d3, e1, e2⟩ := mem_Dodd.1 hx
  have h4 : |x 4| < x 2 := abs_lt.2 ⟨by linarith, e1⟩
  rw [abs_of_pos b0, abs_of_pos b1, abs_of_pos b2]
  refine ⟨fun r hr => ?_, fun r hr hr' => ?_, fun r hr hr' hr'' => ?_⟩ <;>
    fin_cases r <;> simp_all [abs_of_pos] <;> linarith

theorem cube_Dodd {x : Fin 5 → ℝ} (hx : x ∈ Dodd) (r : Fin 5) : |x r| < 1 / 2 := by
  obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, c4, -⟩ := mem_Dodd.1 hx
  rw [abs_lt]
  fin_cases r <;> simp <;> constructor <;> linarith

theorem key5 : ∀ r : Fin 5, r ≠ 0 → r ≠ 1 → r ≠ 2 → r = 3 ∨ r = 4 := by decide

theorem eps_one {e d d' : ℝ} (he : e = 1 ∨ e = -1) (h : d' = e * d) (hd : 0 < d) (hd' : 0 < d') :
    e = 1 := by
  rcases he with he | he
  · exact he
  · rw [he] at h; linarith

theorem disjoint {γ : M2 4 G} (hγ : γ ∈ gammaInf) {d : Fin 5 → ℝ} (hd : d ∈ Dodd)
    (hγd : act γ d ∈ Dodd) : M2.IsPMOne γ := by
  obtain ⟨u, hu, w, hwV, hwO, rfl⟩ := hγ
  rw [act_tau_piU hu] at hγd
  obtain ⟨σ, ε, hSP⟩ := piM_SP hu
  choose n hn using vec_int hwV hwO
  have hn0 : ∀ r, n r = 0 := by
    intro r
    obtain ⟨c, rfl⟩ := σ.surjective r
    have h1 : |actM u d (σ c)| < 1 / 2 := by rw [abs_actM_SP hSP]; exact cube_Dodd hd c
    have h2 := cube_Dodd hγd (σ c)
    simp only [hn] at h2
    have h3 : |((n (σ c) : ℤ) : ℝ)| < 1 := by
      calc |((n (σ c) : ℤ) : ℝ)| = |(actM u d (σ c) + ((n (σ c) : ℚ) : ℝ)) - actM u d (σ c)| := by
            push_cast; ring_nf
        _ ≤ |actM u d (σ c) + ((n (σ c) : ℚ) : ℝ)| + |actM u d (σ c)| := abs_sub _ _
        _ < 1 := by linarith
    have h4 : |n (σ c)| < 1 := by exact_mod_cast h3
    rw [abs_lt] at h4; omega
  have hw0 : w = 0 := by
    rw [← toV_ofV hwV]
    have : ofV w = 0 := by funext c; rw [hn, hn0]; simp
    rw [this]; exact map_zero toVL
  subst hw0
  have hd' : actM u d ∈ Dodd := by
    convert hγd using 1; funext r; simp [ofV, Cl.zero_apply]
  set d' := actM u d with hd'def
  have habs : ∀ c, |d' (σ c)| = |d c| := abs_actM_SP hSP d
  obtain ⟨m0, m1, m2⟩ := abs_lt_Dodd hd
  obtain ⟨m0', m1', m2'⟩ := abs_lt_Dodd hd'
  have s0 : σ 0 = 0 := by
    by_contra h
    obtain ⟨c, hc⟩ := σ.surjective 0
    have hc0 : c ≠ 0 := by rintro rfl; exact h hc
    have := m0 c hc0; have := m0' (σ 0) h
    rw [← hc, habs, habs] at *; linarith
  have s1 : σ 1 = 1 := by
    by_contra h
    obtain ⟨c, hc⟩ := σ.surjective 1
    have hc0 : c ≠ 0 := by rintro rfl; rw [s0] at hc; exact absurd hc (by decide)
    have hc1 : c ≠ 1 := by rintro rfl; exact h hc
    have h10 : σ 1 ≠ 0 := by rw [← s0]; exact fun e => absurd (σ.injective e) (by decide)
    have := m1 c hc0 hc1; have := m1' (σ 1) h10 h
    rw [← hc, habs, habs] at *; linarith
  have s2 : σ 2 = 2 := by
    by_contra h
    obtain ⟨c, hc⟩ := σ.surjective 2
    have hc0 : c ≠ 0 := by rintro rfl; rw [s0] at hc; exact absurd hc (by decide)
    have hc1 : c ≠ 1 := by rintro rfl; rw [s1] at hc; exact absurd hc (by decide)
    have hc2 : c ≠ 2 := by rintro rfl; exact h hc
    have h20 : σ 2 ≠ 0 := by rw [← s0]; exact fun e => absurd (σ.injective e) (by decide)
    have h21 : σ 2 ≠ 1 := by rw [← s1]; exact fun e => absurd (σ.injective e) (by decide)
    have := m2 c hc0 hc1 hc2; have := m2' (σ 2) h20 h21 h
    rw [← hc, habs, habs] at *; linarith
  have hne : ∀ c, c ≠ 0 → c ≠ 1 → c ≠ 2 → σ c ≠ 0 ∧ σ c ≠ 1 ∧ σ c ≠ 2 := by
    intro c h0 h1 h2
    refine ⟨fun e => h0 (σ.injective (e.trans s0.symm)), fun e => h1 (σ.injective (e.trans s1.symm)),
      fun e => h2 (σ.injective (e.trans s2.symm))⟩
  obtain ⟨a0, -, -, -, -, b0, b1, b2, b3, -⟩ := mem_Dodd.1 hd
  obtain ⟨-, -, -, -, -, b0', b1', b2', b3', -⟩ := mem_Dodd.1 hd'
  have hSPv := actM_SP hSP d
  have e0 : ε 0 = 1 := by
    have h := hSPv 0; rw [s0] at h
    have := eps_one (by rcases hSP.eps 0 with e | e <;> simp [e]) h b0 b0'
    exact_mod_cast this
  have e1 : ε 1 = 1 := by
    have h := hSPv 1; rw [s1] at h
    have := eps_one (by rcases hSP.eps 1 with e | e <;> simp [e]) h b1 b1'
    exact_mod_cast this
  have e2 : ε 2 = 1 := by
    have h := hSPv 2; rw [s2] at h
    have := eps_one (by rcases hSP.eps 2 with e | e <;> simp [e]) h b2 b2'
    exact_mod_cast this
  have hu1 : u = 1 ∨ u = -1 := by
    obtain ⟨n30, n31, n32⟩ := hne 3 (by decide) (by decide) (by decide)
    obtain ⟨n40, n41, n42⟩ := hne 4 (by decide) (by decide) (by decide)
    have h34 : σ 3 ≠ σ 4 := fun e => absurd (σ.injective e) (by decide)
    rcases key5 _ n30 n31 n32 with t3 | t3 <;> rcases key5 _ n40 n41 n42 with t4 | t4
    · exact absurd (t3.trans t4.symm) h34
    · have e3 : ε 3 = 1 := by
        have h := hSPv 3; rw [t3] at h
        have := eps_one (by rcases hSP.eps 3 with e | e <;> simp [e]) h b3 b3'
        exact_mod_cast this
      rcases hSP.eps 4 with e4 | e4
      · exact case_I hu hSP s0 s1 s2 t3 t4 e0 e1 e2 e3 e4
      · exact (case_N4 hu hSP s0 s1 s2 t3 t4 e0 e1 e2 e3 e4).elim
    · rcases hSP.eps 3 with e3 | e3 <;> rcases hSP.eps 4 with e4 | e4
      · exact (case_Spp hu hSP s0 s1 s2 t3 t4 e0 e1 e2 e3 e4).elim
      · exact (case_Spm hu hSP s0 s1 s2 t3 t4 e0 e1 e2 e3 e4).elim
      · exact (case_Smp hu hSP s0 s1 s2 t3 t4 e0 e1 e2 e3 e4).elim
      · exact (case_Smm hu hSP s0 s1 s2 t3 t4 e0 e1 e2 e3 e4).elim
    · exact absurd (t3.trans t4.symm) h34
  rw [tau_mul_piU]
  rcases hu1 with rfl | rfl
  · left
    show (⟨1, 0 * Cl.par 1, 0, Cl.par 1⟩ : M2 4 G) = ⟨1, 0, 0, 1⟩
    rw [par_one, Cl.zero_mul]
  · right
    show (⟨-1, 0 * Cl.par (-1), 0, Cl.par (-1)⟩ : M2 4 G) = ⟨-1, -0, -0, -1⟩
    have : Cl.par (-1 : A) = -1 := by funext k; simp [par_apply, one_apply]; revert k; decide
    rw [this, Cl.zero_mul, neg_zero]

/-! ### `prop:fd-inf-oddball` -/

/-- **`prop:fd-inf-oddball`** (auto tex, L7663-7673): "The fundamental domain of `Γ_∞` is
bounded by the following hyperplanes: (1) `x_i < 1/2` for `0 ≤ i ≤ 4`; (2) `x_i > 0` for
`0 ≤ i ≤ 3`; (3) `x_4 > -1/2`; (4) `x_i > x_{i+1}` for `0 ≤ i ≤ 2`; (5) `x_2 > x_4, x_2 > -x_4`."

Formalization: the open region `Dodd` cut out by (1)-(5) is an open fundamental domain
(`defn:fundamentalDomain`, `IsOpenFundamentalDomain`) for `Γ_∞ ⊂ PSL₂(𝒪_{5,!})` (`gammaInf`,
matrices `τ_w σ_u` of `lem:stabilizer-of-infinity`) acting on `V ⊗ ℝ = ℝ⁵` by
`x ↦ a x a* + b a*` (`act`); `e_Γ` is `γ = ±1`.

Divergences (details in the module docstring): `Γ_∞` in the `τ_w σ_u` form; the action by the
formula `a x a* + b a*` on `Γ_∞`; the standing assumptions of `defn:fundamentalDomain` are not
included. -/
theorem prop_fd_inf_oddball :
    CliffAuto.Domains.FundamentalDomain.IsOpenFundamentalDomain (Set.univ : Set (Fin 5 → ℝ))
      gammaInf act M2.IsPMOne Dodd :=
  ⟨isOpen_Dodd, Set.subset_univ _, fun _ _ _ _ => Set.mem_univ _, fun x _ => tiling x,
    fun _ hγ _ hd hγd => disjoint hγ hd hγd⟩

end CliffAuto.CasesO5.FdInfOddball
