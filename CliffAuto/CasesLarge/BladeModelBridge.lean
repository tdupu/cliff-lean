import CliffAuto.CasesLarge.BladeRing
import CliffAuto.Clifford.NormsOverQ
import CliffAuto.Clifford.CharPolyVec

/-!
# The blade model `Cl m g` is the paper's `Clf (wSumSq d)`, for every `m` and `g`

`CasesLarge/Model.lean` models the rational Clifford algebra on `m` anticommuting
generators `e_j` with `e_j² = g j` as `Cl m g = ℚ^(2^m)` (blade coordinates). With the
general `Ring`/`Algebra ℚ` instances of `BladeRing.lean` we build an algebra equivalence
`bladeEquiv g d hd : Cl m g ≃ₐ[ℚ] Clf (wSumSq d)` for **every** `m` and `g`.

**Sign convention.** The paper's `Clf(W, q)` has `v² = -q(v)` (`defn:CliffordAlgebra`,
auto-tex L1036–1045) and is Mathlib's `CliffordAlgebra (-q)`. In
`Clf (wSumSq d)` the generator `γ_j = ι(Pi.single j 1)` has `γ_j² = -d j`. So the model
with `e_j² = g j` matches `d j = -(g j)`; this is the hypothesis
`hd : ∀ j, (g j : ℚ) = -d j`. The paper's `(-1,-1,-1 / ℚ)` (C111), `(-1,-1,-1,-1 / ℚ)`
(C1111, orders `𝒪_{5,0}`, `𝒪_{5,!}`) and `(-1,-1,-3 / ℚ)` (C113) are `g = -1, -1, -3`,
i.e. `d = 1, 1, 3` (`equivNegOne`, `equivC113`).

The equivalence sends `Cl.gen j ↦ γ_j` and each blade `e_S` to the ordered product
`γ_{s₁} ⋯ γ_{s_k}` (`bladeEquiv_blade`); `bladeBasis` is the image of the blade basis.

Proof: `CliffordAlgebra.lift` on `γ_j ↦ e_j` (Clifford relations `gen_mul_self`,
`gen_anticomm`), surjective because blades are products of generators
(`blade_eq_prod_gen`), bijective by dimension (`2^m`, via `clfBasis`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, in Claude Code) working for
Taylor Dupuy, 2026-11-13 (NIGHT-QUEUE item 16(a)). No human has reviewed this file yet.
-/

namespace CliffCases.BladeModelBridge

open CliffAuto.Clifford CliffCases Finset Module

variable {m : ℕ} (g : Fin m → ℤ) (d : Fin m → ℚ)

/-- `w ↦ ∑ⱼ wⱼ e_j` (bit `j` ↔ `Cl.gen j`). -/
def fvec : (Fin m → ℚ) →ₗ[ℚ] Cl m g where
  toFun w := ∑ j, w j • (Cl.gen j.val : Cl m g)
  map_add' x y := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum,
    RingHom.id_apply]

theorem anticomm (i j : Fin m) :
    (Cl.gen i.val : Cl m g) * Cl.gen j.val + Cl.gen j.val * Cl.gen i.val =
      (if i = j then (2 * g i : ℚ) else 0) • (1 : Cl m g) := by
  by_cases h : i = j
  · subst h; rw [if_pos rfl, Cl.gen_mul_self, ← add_smul]; congr 1; ring
  · rw [if_neg h, Cl.gen_anticomm i j h, zero_smul, neg_add_cancel]

variable {g d}

theorem fvec_sq (hd : ∀ j, (g j : ℚ) = -d j) (w : Fin m → ℚ) :
    fvec g w * fvec g w = algebraMap ℚ (Cl m g) ((-(wSumSq d)) w) := by
  have hT : fvec g w * fvec g w =
      ∑ i, ∑ j, (w i * w j) • ((Cl.gen i.val : Cl m g) * Cl.gen j.val) := by
    simp only [fvec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
      smul_mul_smul_comm]
    exact Finset.sum_comm
  have hq : (-(wSumSq d)) w = ∑ i, (w i * w i * g i : ℚ) := by
    rw [QuadraticMap.neg_apply, QuadraticMap.weightedSumSquares_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd, smul_eq_mul]; ring
  apply smul_right_injective (Cl m g) (two_ne_zero (α := ℚ))
  simp only
  rw [hT, two_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have h : ∀ i j : Fin m, (w i * w j) • ((Cl.gen i.val : Cl m g) * Cl.gen j.val) +
      (w j * w i) • ((Cl.gen j.val : Cl m g) * Cl.gen i.val) =
      (w i * w j) • (if i = j then (2 * g i : ℚ) else 0) • (1 : Cl m g) := by
    intro i j; rw [mul_comm (w j), ← smul_add, anticomm]
  simp_rw [h, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [hq, Cl.algebraMap_eq, smul_smul, Finset.mul_sum, Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1; ring

/-- The algebra map `Clf (wSumSq d) → Cl m g`, `γ_j ↦ e_j`. -/
noncomputable def Φh (hd : ∀ j, (g j : ℚ) = -d j) : Clf (wSumSq d) →ₐ[ℚ] Cl m g :=
  CliffordAlgebra.lift (-(wSumSq d)) ⟨fvec g, fvec_sq hd⟩

theorem Φh_ι (hd : ∀ j, (g j : ℚ) = -d j) (w : Fin m → ℚ) :
    Φh hd (clfι (wSumSq d) w) = fvec g w := by
  simp [Φh, clfι]

theorem fvec_single (j : Fin m) : fvec g (Pi.single j 1) = Cl.gen j.val := by
  simp [fvec, Pi.single_apply]

theorem Φh_γ (hd : ∀ j, (g j : ℚ) = -d j) (j : Fin m) :
    Φh hd (clfι (wSumSq d) (Pi.single j 1)) = Cl.gen j.val := by
  rw [Φh_ι, fvec_single]

theorem Φh_surjective (hd : ∀ j, (g j : ℚ) = -d j) : Function.Surjective (Φh hd) := by
  intro x
  have hb : ∀ k : Fin (2 ^ m), (Cl.blade k.val : Cl m g) ∈ (Φh hd).range := by
    intro k
    rw [Cl.blade_eq_prod_gen]
    apply Subalgebra.list_prod_mem
    intro y hy
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hy
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hy
    exact ⟨_, Φh_γ hd ⟨j, hj⟩⟩
  have : x ∈ (Φh hd).range := by
    rw [Cl.eq_sum_blade x]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hb k) _
  exact this

instance : FiniteDimensional ℚ (Cl m g) :=
  inferInstanceAs (FiniteDimensional ℚ (Fin (2 ^ m) → ℚ))

theorem finrank_Cl : finrank ℚ (Cl m g) = 2 ^ m :=
  show finrank ℚ (Fin (2 ^ m) → ℚ) = 2 ^ m by simp

instance : FiniteDimensional ℚ (Clf (wSumSq d)) :=
  Module.Basis.finiteDimensional_of_finite (clfBasis (wSumSq d) (Pi.basisFun ℚ (Fin m)))

theorem finrank_Clf : finrank ℚ (Clf (wSumSq d)) = 2 ^ m := by
  rw [Module.finrank_eq_card_basis (clfBasis (wSumSq d) (Pi.basisFun ℚ (Fin m)))]
  simp [Fintype.card_finset]

theorem Φh_bijective (hd : ∀ j, (g j : ℚ) = -d j) : Function.Bijective (Φh hd) :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_Clf.trans finrank_Cl.symm) (f := (Φh hd).toLinearMap)).2 (Φh_surjective hd),
    Φh_surjective hd⟩

variable (g d)

/-- **The blade model is the paper's Clifford algebra**, for every `m` and `g`:
`Cl m g ≃ₐ[ℚ] Clf (wSumSq d)` when `g j = -d j` (sign convention `v² = -q(v)`,
`defn:CliffordAlgebra`, auto-tex L1036–1045: `e_j² = g j = -d j = γ_j²`).
Sends `e_j ↦ γ_j = ι(Pi.single j 1)`. -/
noncomputable def bladeEquiv (hd : ∀ j, (g j : ℚ) = -d j) : Cl m g ≃ₐ[ℚ] Clf (wSumSq d) :=
  (AlgEquiv.ofBijective (Φh hd) (Φh_bijective hd)).symm

variable {g d}

@[simp] theorem bladeEquiv_symm_clfι (hd : ∀ j, (g j : ℚ) = -d j) (w : Fin m → ℚ) :
    (bladeEquiv g d hd).symm (clfι (wSumSq d) w) = ∑ j, w j • (Cl.gen j.val : Cl m g) := by
  simp only [bladeEquiv, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply, Φh_ι]
  rfl

@[simp] theorem bladeEquiv_symm_γ (hd : ∀ j, (g j : ℚ) = -d j) (j : Fin m) :
    (bladeEquiv g d hd).symm (clfι (wSumSq d) (Pi.single j 1)) = Cl.gen j.val := by
  simp only [bladeEquiv, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply, Φh_γ]

@[simp] theorem bladeEquiv_gen (hd : ∀ j, (g j : ℚ) = -d j) (j : Fin m) :
    bladeEquiv g d hd (Cl.gen j.val) = clfι (wSumSq d) (Pi.single j 1) := by
  rw [← bladeEquiv_symm_γ hd j, AlgEquiv.apply_symm_apply]

/-- The generator `γ_j` of `Clf (wSumSq d)` indexed by `j : ℕ` (`0` for `j ≥ m`). -/
noncomputable def γN (d : Fin m → ℚ) (j : ℕ) : Clf (wSumSq d) :=
  if h : j < m then clfι (wSumSq d) (Pi.single ⟨j, h⟩ 1) else 0

/-- The blade `e_S` goes to the ordered product `γ_{s₁} ⋯ γ_{s_k}` (`s₁ < ⋯ < s_k` the set
bits of `k`). -/
@[simp] theorem bladeEquiv_blade (hd : ∀ j, (g j : ℚ) = -d j) (k : Fin (2 ^ m)) :
    bladeEquiv g d hd (Cl.blade k.val) =
      (((List.range m).filter fun j => k.val.testBit j).map (γN d)).prod := by
  rw [Cl.blade_eq_prod_gen, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_filter, List.mem_range] at hj
  simp only [Function.comp_apply, γN, dif_pos hj.1]
  exact bladeEquiv_gen hd ⟨j, hj.1⟩

/-- Coordinates: `bladeEquiv x = ∑ₖ xₖ · bladeEquiv (e_k)`. -/
theorem bladeEquiv_eq_sum (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) :
    bladeEquiv g d hd x = ∑ k : Fin (2 ^ m), Cl.coords x k • bladeEquiv g d hd (Cl.blade k.val) := by
  conv_lhs => rw [Cl.eq_sum_blade x]
  rw [map_sum]
  simp only [map_smul]

/-- Blade coordinates as a linear equivalence `Cl m g ≃ₗ[ℚ] ℚ^(2^m)`. -/
def coordEquiv : Cl m g ≃ₗ[ℚ] (Fin (2 ^ m) → ℚ) where
  toFun := Cl.coords
  invFun := Cl.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (g) in
/-- The blade basis `(e_k)ₖ` of `Cl m g`. -/
noncomputable def bladeBasisCl : Basis (Fin (2 ^ m)) ℚ (Cl m g) :=
  Basis.ofRepr ((coordEquiv (g := g)).trans (Finsupp.linearEquivFunOnFinite ℚ ℚ _).symm)

@[simp] theorem bladeBasisCl_repr (x : Cl m g) (k : Fin (2 ^ m)) :
    (bladeBasisCl g).repr x k = Cl.coords x k := by
  simp [bladeBasisCl, coordEquiv]
  rfl

@[simp] theorem bladeBasisCl_apply (k : Fin (2 ^ m)) :
    bladeBasisCl g k = (Cl.blade k.val : Cl m g) := by
  funext j
  simp only [bladeBasisCl, Basis.coe_ofRepr, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_single]
  change (Pi.single k (1 : ℚ) : Fin (2 ^ m) → ℚ) j = if j.val = k.val then 1 else 0
  simp only [Pi.single_apply, Fin.val_inj]

variable (g d) in
/-- The image of the blade basis: a `ℚ`-basis of `Clf (wSumSq d)` indexed by bitmasks. -/
noncomputable def bladeBasis (hd : ∀ j, (g j : ℚ) = -d j) :
    Basis (Fin (2 ^ m)) ℚ (Clf (wSumSq d)) :=
  (bladeBasisCl g).map (bladeEquiv g d hd).toLinearEquiv

@[simp] theorem bladeBasis_apply (hd : ∀ j, (g j : ℚ) = -d j) (k : Fin (2 ^ m)) :
    bladeBasis g d hd k = bladeEquiv g d hd (Cl.blade k.val) := by
  rw [bladeBasis, Basis.map_apply, bladeBasisCl_apply]
  rfl

@[simp] theorem bladeBasis_repr (hd : ∀ j, (g j : ℚ) = -d j) (x : Cl m g) (k : Fin (2 ^ m)) :
    (bladeBasis g d hd).repr (bladeEquiv g d hd x) k = Cl.coords x k := by
  rw [bladeBasis, Basis.map_repr, LinearEquiv.trans_apply]
  have : (bladeEquiv g d hd).toLinearEquiv.symm (bladeEquiv g d hd x) = x :=
    (bladeEquiv g d hd).symm_apply_apply x
  rw [this, bladeBasisCl_repr]

/-! ### The concrete signatures of §§13–15 -/

/-- `g = (-1, …, -1)`: the paper's `(-1, …, -1 / ℚ)` with `d = (1, …, 1)`. Covers C111
(`m = 3`) and C1111, `𝒪_{5,0}`, `𝒪_{5,!}` (`m = 4`). -/
theorem hd_negOne (m : ℕ) : ∀ j : Fin m, (((fun _ => -1) : Fin m → ℤ) j : ℚ) = -(1 : ℚ) := by
  intro j; simp

/-- `Cl m (-1, …, -1) ≃ₐ[ℚ] Clf (x₁² + ⋯ + x_m²)`. -/
noncomputable def equivNegOne (m : ℕ) :
    Cl m (fun _ => -1) ≃ₐ[ℚ] Clf (wSumSq (fun _ : Fin m => (1 : ℚ))) :=
  bladeEquiv _ _ (hd_negOne m)

/-- C113: `g = (-1, -1, -3)`, `d = (1, 1, 3)`. -/
theorem hd_C113 : ∀ j : Fin 3, ((![-1, -1, -3] : Fin 3 → ℤ) j : ℚ) = -(![1, 1, 3] : Fin 3 → ℚ) j := by
  intro j; fin_cases j <;> simp

/-- `Cl 3 (-1, -1, -3) ≃ₐ[ℚ] Clf (x₁² + x₂² + 3x₃²)`, the paper's `(-1,-1,-3 / ℚ)`. -/
noncomputable def equivC113 :
    Cl 3 ![-1, -1, -3] ≃ₐ[ℚ] Clf (wSumSq (![1, 1, 3] : Fin 3 → ℚ)) :=
  bladeEquiv _ _ hd_C113


end CliffCases.BladeModelBridge
