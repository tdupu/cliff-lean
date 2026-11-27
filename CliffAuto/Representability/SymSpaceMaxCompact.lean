import CliffAuto.Representability.SymSpace

/-!
# `SU_2(CC_n)` is a maximal compact subgroup of `SL_2(CC_n)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:symmetric-space`, the sentence at line 3968 ("The groups `SU_2(CC_n)` and `PSU_2(CC_n)`
are maximal compact subgroups of `SL_2(CC_n)` and `PSL_2(CC_n)`, respectively"), used in the
proof of `T:symmetric-space-clifford` (label at line 3973). Only the `SU_2 ⊂ SL_2` clause is
formalized.

Main declarations: `SU2_maximal_compact` (bundle), `isCompact_SU2`,
`le_SU2_of_isCompact_image`; supporting: the local topologies `topC` (on `CC_n`) and `topSL2`
(on `SL_2(CC_n)`), `isClosed_glgSL2`, `image_SU2`, `isCompact_image_SU2`, `re_mul_bar`.

Reused: `SL2`, `SU2`, `IsSU2`, `mat`, `upper`, `upper_smul`, `stabilizer_iN`, `unitary_iff`,
`isSU2_iff_dagger` (`Representability/SymSpace.lean`); `normSq`, `re`, `iBasis`
(`Domains/HermitianForm.lean`); `bigForm_rho_eq_sum` (`Clifford/BigForm.lean`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-15, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684 CliffAuto.Representability.SymSpace

noncomputable section

namespace CliffAuto.Representability.SymSpaceMaxCompact

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)

/-! ### The topology on `CC_n` and on `M_2(CC_n)` -/

/-- The topology of `CC_n`: the module topology of the finite-dimensional real vector space
`C p` (the unique Hausdorff vector-space topology). -/
@[reducible] def topC (p : ℕ) : TopologicalSpace (C p) := moduleTopology ℝ (C p)

attribute [local instance] topC

theorem isModuleTopology_C : IsModuleTopology ℝ (C p) := ⟨rfl⟩

attribute [local instance] isModuleTopology_C

theorem isTopologicalRing_C : IsTopologicalRing (C p) :=
  IsModuleTopology.isTopologicalRing ℝ (C p)

attribute [local instance] isTopologicalRing_C

theorem continuous_linear (f : C p →ₗ[ℝ] C p) : Continuous f :=
  IsModuleTopology.continuous_of_linearMap f

theorem continuous_linear_real (f : C p →ₗ[ℝ] ℝ) : Continuous f :=
  IsModuleTopology.continuous_of_linearMap f

/-- `C p` is homeomorphic to `ℝ^N` through coordinates. -/
def coordHomeo (p : ℕ) : C p ≃ₜ (Fin (Module.finrank ℝ (C p)) → ℝ) where
  toEquiv := (Module.finBasis ℝ (C p)).equivFun.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    (Module.finBasis ℝ (C p)).equivFun.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap
    (Module.finBasis ℝ (C p)).equivFun.symm.toLinearMap

theorem t2Space_C : T2Space (C p) := (coordHomeo p).symm.t2Space

attribute [local instance] t2Space_C

theorem isClosed_submodule (S : Submodule ℝ (C p)) : IsClosed (S : Set (C p)) :=
  S.closed_of_finiteDimensional

@[fun_prop] theorem continuous_bar : Continuous (bar (Q p)) := continuous_linear _
@[fun_prop] theorem continuous_transpose : Continuous (transpose (Q p)) := continuous_linear _
@[fun_prop] theorem continuous_parity : Continuous (parity (Q p)) :=
  continuous_linear (parity (Q p)).toLinearMap
@[fun_prop] theorem continuous_nrd : Continuous (nrd (Q p)) := by
  unfold nrd; fun_prop
theorem continuous_entry (i j : Fin 2) : Continuous fun M : M₂ => M i j :=
  continuous_id.matrix_elem i j

theorem continuous_re : Continuous fun x : C p => CliffAuto.Domains.re (ι := Fin p) x :=
  continuous_linear_real (rho (sumSq (Fin p)) (Pi.basisFun ℝ (Fin p)))

theorem continuous_normSq : Continuous fun x : C p => CliffAuto.Domains.normSq (ι := Fin p) x := by
  unfold CliffAuto.Domains.normSq
  refine continuous_finsetSum _ fun s _ => ?_
  exact (continuous_linear_real ((iBasis (Fin p)).coord s)).pow 2


/-! ### `SL_2(CC_n)` is closed in `M_2(CC_n)` -/

theorem isClosed_mem {f : M₂ → C p} (hf : Continuous f) (S : Submodule ℝ (C p)) :
    IsClosed {g : M₂ | f g ∈ S} :=
  (isClosed_submodule S).preimage hf

theorem isClosed_forall_vec {f : C p → M₂ → C p} (hf : ∀ x, Continuous (f x))
    (S : Submodule ℝ (C p)) :
    IsClosed {g : M₂ | ∀ x ∈ Vec (Q p), f x g ∈ S} := by
  have : {g : M₂ | ∀ x ∈ Vec (Q p), f x g ∈ S} =
      ⋂ x ∈ (Vec (Q p) : Set (C p)), {g | f x g ∈ S} := by ext; simp
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_mem (hf x) S

theorem isScalarUnit_one : IsScalarUnit (Q p) 1 := ⟨1, by simp⟩

theorem isClosed_glgSL2 : IsClosed (glgSL2 (Q p)) := by
  let q := Q p
  have key : glgSL2 q =
      {g : M₂ | g 0 0 * transpose q (g 0 1) = g 0 1 * transpose q (g 0 0)} ∩
      {g : M₂ | g 1 0 * transpose q (g 1 1) = g 1 1 * transpose q (g 1 0)} ∩
      {g : M₂ | nrd q (g 0 0) ∈ (1 : Submodule ℝ (C p))} ∩
      {g : M₂ | nrd q (g 0 1) ∈ (1 : Submodule ℝ (C p))} ∩
      {g : M₂ | nrd q (g 1 0) ∈ (1 : Submodule ℝ (C p))} ∩
      {g : M₂ | nrd q (g 1 1) ∈ (1 : Submodule ℝ (C p))} ∩
      {g : M₂ | g 0 0 * bar q (g 1 0) ∈ Vec q} ∩
      {g : M₂ | g 0 1 * bar q (g 1 1) ∈ Vec q} ∩
      {g : M₂ | ∀ x ∈ Vec q, g 0 0 * x * bar q (g 0 1) + g 0 1 * bar q x * bar q (g 0 0) ∈
        (1 : Submodule ℝ (C p))} ∩
      {g : M₂ | ∀ x ∈ Vec q, g 1 0 * x * bar q (g 1 1) + g 1 1 * bar q x * bar q (g 1 0) ∈
        (1 : Submodule ℝ (C p))} ∩
      {g : M₂ | ∀ x ∈ Vec q, g 0 0 * x * bar q (g 1 1) + g 0 1 * bar q x * bar q (g 1 0) ∈
        Vec q} ∩
      {g : M₂ | pseudodet q g = 1} := by
    ext g
    simp only [glgSL2, glgGL2, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨-, ⟨h1, h2⟩, ⟨h3, h4, h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩, h11⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, fun x hx => (h9 x hx).1⟩,
        fun x hx => (h9 x hx).2⟩, h10⟩, h11⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9a⟩, h9b⟩, h10⟩, h11⟩
      exact ⟨⟨by rw [h11]; exact isScalarUnit_one, ⟨h1, h2⟩, ⟨h3, h4, h5, h6⟩, ⟨h7, h8⟩,
        fun x hx => ⟨h9a x hx, h9b x hx⟩, h10⟩, h11⟩
  rw [key]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_mem (by fun_prop) _
  · exact isClosed_mem (by fun_prop) _
  · exact isClosed_mem (by fun_prop) _
  · exact isClosed_mem (by fun_prop) _
  · exact isClosed_mem (by fun_prop) _
  · exact isClosed_mem (by fun_prop) _
  · exact isClosed_forall_vec (fun x => by fun_prop) _
  · exact isClosed_forall_vec (fun x => by fun_prop) _
  · exact isClosed_forall_vec (fun x => by fun_prop) _
  · exact isClosed_eq (by unfold pseudodet; fun_prop) continuous_const

/-! ### The image of `SU_2(CC_n)` in `M_2(CC_n)` -/

/-- The image of `SU_2(CC_n)` in `M_2(CC_n)` is `{M ∈ SL_2(CC_n) : M = (a b; -b' a')}`. -/
theorem image_SU2 :
    mat '' (SU2 p : Set (SL2 p)) = {M : M₂ | M ∈ glgSL2 (Q p) ∧ IsSU2 M} := by
  ext M
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨mat_mem g, hg⟩
  · rintro ⟨hM, hS⟩
    exact ⟨⟨⟨M, hM.1⟩, (glgSL2Subgroup_mem_iff _).2 hM⟩, hS, rfl⟩

theorem isClosed_image_SU2 : IsClosed (mat '' (SU2 p : Set (SL2 p))) := by
  rw [image_SU2, Set.ofPred_and]
  refine isClosed_glgSL2.inter ?_
  simp only [IsSU2, Set.ofPred_and]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- `Re(x \bar x) = |x|²` for every `x ∈ CC_n` (Euclidean norm in the basis `i_S`). -/
theorem re_mul_bar (x : C p) :
    CliffAuto.Domains.re (ι := Fin p) (x * bar (Q p) x) = CliffAuto.Domains.normSq (ι := Fin p) x := by
  have h := CliffAuto.Clifford.BigForm.bigForm_rho_eq_sum (q := sumSq (Fin p))
    (b := Pi.basisFun ℝ (Fin p)) two_ne_zero (isOrthoBasis_basisFun (Fin p)) x
  simp only [sumSq_basisFun, Finset.prod_const_one, mul_one] at h
  calc CliffAuto.Domains.re (ι := Fin p) (x * bar (Q p) x)
      = CliffAuto.Orders.bigForm (sumSq (Fin p)) (rho (sumSq (Fin p)) (Pi.basisFun ℝ (Fin p))) x :=
        (CliffAuto.Orders.bigForm_apply _ _ x).symm
    _ = _ := h

theorem normSq_entries_le {M : M₂} (hM : M ∈ glgSL2 (Q p)) (hS : IsSU2 M) (i j : Fin 2) :
    CliffAuto.Domains.normSq (ι := Fin p) (M i j) ≤ 1 := by
  have hU : M * dagger (Q p) M = 1 := (unitary_iff hM).2 ((isSU2_iff_dagger M).1 hS)
  have key : ∀ i : Fin 2, CliffAuto.Domains.normSq (ι := Fin p) (M i 0) +
      CliffAuto.Domains.normSq (ι := Fin p) (M i 1) = 1 := by
    intro i
    have h := congrArg (CliffAuto.Domains.re (ι := Fin p)) (congrFun (congrFun hU i) i)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, dagger, Matrix.of_apply,
      Matrix.one_apply_eq] at h
    rw [show CliffAuto.Domains.re (ι := Fin p) (M i 0 * bar (Q p) (M i 0) +
        M i 1 * bar (Q p) (M i 1)) = CliffAuto.Domains.re (ι := Fin p) (M i 0 * bar (Q p) (M i 0)) +
        CliffAuto.Domains.re (ι := Fin p) (M i 1 * bar (Q p) (M i 1)) from map_add _ _ _] at h
    rw [re_mul_bar, re_mul_bar] at h
    rw [h]
    have h1 := rho_algebraMap (q := sumSq (Fin p)) (b := Pi.basisFun ℝ (Fin p)) (1 : ℝ)
    rw [map_one] at h1
    exact h1
  have h0 := CliffAuto.Domains.normSq_nonneg (ι := Fin p) (M i 0)
  have h1 := CliffAuto.Domains.normSq_nonneg (ι := Fin p) (M i 1)
  match j with
  | 0 => linarith [key i]
  | 1 => linarith [key i]

/-! ### `SU_2(CC_n)` is compact -/

variable (p) in
/-- Coordinates of `CC_n` in the basis `i_S`. -/
def eC : C p ≃ₗ[ℝ] (Finset (Fin p) → ℝ) := (iBasis (Fin p)).equivFun

theorem eC_apply (x : C p) (s : Finset (Fin p)) : eC p x s = (iBasis (Fin p)).repr x s :=
  by unfold eC; exact congrFun ((iBasis (Fin p)).equivFun_apply x) s

variable (p) in
/-- The matrix with given coordinates of its entries in the basis `i_S`. -/
def coordsInv : (Fin 2 → Fin 2 → Finset (Fin p) → ℝ) → M₂ :=
  fun c => Matrix.of fun i j => (eC p).symm (c i j)

theorem continuous_coordsInv : Continuous (coordsInv p) := by
  have h : Continuous (eC p).symm :=
    IsModuleTopology.continuous_of_linearMap (eC p).symm.toLinearMap
  exact continuous_pi fun i => continuous_pi fun j =>
    h.comp ((continuous_apply j).comp (continuous_apply i))

theorem isCompact_image_SU2 : IsCompact (mat '' (SU2 p : Set (SL2 p))) := by
  let B : Set (Fin 2 → Fin 2 → Finset (Fin p) → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc
  refine (hB.image continuous_coordsInv).of_isClosed_subset isClosed_image_SU2 ?_
  rw [image_SU2]
  rintro M ⟨hM, hS⟩
  refine ⟨fun i j => eC p (M i j), ?_, ?_⟩
  · intro i _ j _ s _
    have hle := normSq_entries_le hM hS i j
    have hs : ((iBasis (Fin p)).repr (M i j) s) ^ 2 ≤ CliffAuto.Domains.normSq (ι := Fin p) (M i j) :=
      Finset.single_le_sum (f := fun t => ((iBasis (Fin p)).repr (M i j) t) ^ 2)
        (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    have habs : |(iBasis (Fin p)).repr (M i j) s| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; linarith
    show eC p (M i j) s ∈ Set.Icc (-1 : ℝ) 1
    rw [eC_apply]
    exact abs_le.mp habs
  · ext i j
    simp [coordsInv]


/-! ### The topology of `SL_2(CC_n)` -/

variable (p) in
/-- The topology on `SL_2(CC_n)` induced by `g ↦ mat g ∈ M_2(CC_n)`. -/
@[reducible] def topSL2 : TopologicalSpace (SL2 p) := TopologicalSpace.induced mat inferInstance

attribute [local instance] topSL2

theorem isCompact_iff_image {S : Set (SL2 p)} : IsCompact S ↔ IsCompact (mat '' S) :=
  (Topology.IsInducing.induced mat).isCompact_iff

/-- `SU_2(CC_n)` is compact. -/
theorem isCompact_SU2 : IsCompact (SU2 p : Set (SL2 p)) :=
  isCompact_iff_image.2 isCompact_image_SU2

/-! ### Maximality -/

theorem mat_pow (g : SL2 p) (m : ℕ) : mat (g ^ m) = mat g ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, mat_mul, ih]

/-- If `SU_2 ≤ K` and `g ∈ K` then the upper triangular `upper (g i_n)` lies in `K`. -/
theorem upper_mem_of_le {K : Subgroup (SL2 p)} (hle : SU2 p ≤ K) {g : SL2 p} (hg : g ∈ K) :
    upper (g • (iN : Hyp p)) ∈ K := by
  have h : g⁻¹ * upper (g • (iN : Hyp p)) ∈ SU2 p := by
    rw [← stabilizer_iN, MulAction.mem_stabilizer_iff, mul_smul, upper_smul, inv_smul_smul]
  simpa using K.mul_mem hg (hle h)

theorem pow_upper_tri (a b : ℝ) (w : C p) (m : ℕ) :
    ((!![algebraMap ℝ (C p) a, w; 0, algebraMap ℝ (C p) b] : M₂) ^ m) 0 0 =
        algebraMap ℝ (C p) (a ^ m) ∧
      ((!![algebraMap ℝ (C p) a, w; 0, algebraMap ℝ (C p) b] : M₂) ^ m) 1 0 = 0 ∧
      ((!![algebraMap ℝ (C p) a, w; 0, algebraMap ℝ (C p) b] : M₂) ^ m) 1 1 =
        algebraMap ℝ (C p) (b ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [pow_succ _ m, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2]

theorem pow_unip (w : C p) (m : ℕ) :
    ((!![1, w; 0, 1] : M₂) ^ m) 0 0 = 1 ∧ ((!![1, w; 0, 1] : M₂) ^ m) 0 1 = (m : ℝ) • w ∧
      ((!![1, w; 0, 1] : M₂) ^ m) 1 0 = 0 ∧ ((!![1, w; 0, 1] : M₂) ^ m) 1 1 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [pow_succ _ m, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2, h3, add_smul, add_comm]

theorem re_algebraMap (r : ℝ) : CliffAuto.Domains.re (ι := Fin p) (algebraMap ℝ (C p) r) = r :=
  rho_algebraMap (q := sumSq (Fin p)) (b := Pi.basisFun ℝ (Fin p)) r

/-- A subgroup of `SL_2(CC_n)` with compact image in `M_2(CC_n)` containing `SU_2(CC_n)` is
contained in `SU_2(CC_n)`. -/
theorem le_SU2_of_isCompact_image {K : Subgroup (SL2 p)}
    (hK : IsCompact (mat '' (K : Set (SL2 p)))) (hle : SU2 p ≤ K) : K ≤ SU2 p := by
  intro g hg
  set x : Hyp p := g • iN with hx
  set u := upper x with hu
  have huK : u ∈ K := upper_mem_of_le hle hg
  have hpow : ∀ m : ℕ, mat u ^ m ∈ mat '' (K : Set (SL2 p)) :=
    fun m => ⟨u ^ m, K.pow_mem huK m, mat_pow u m⟩
  obtain ⟨B0, hB0⟩ := (hK.image (continuous_re.comp (continuous_entry 0 0))).bddAbove
  obtain ⟨B1, hB1⟩ := (hK.image (continuous_re.comp (continuous_entry 1 1))).bddAbove
  obtain ⟨B2, hB2⟩ := (hK.image (continuous_normSq.comp (continuous_entry 0 1))).bddAbove
  have hb0 : ∀ m : ℕ, CliffAuto.Domains.re (ι := Fin p) ((mat u ^ m) 0 0) ≤ B0 :=
    fun m => hB0 ⟨_, hpow m, rfl⟩
  have hb1 : ∀ m : ℕ, CliffAuto.Domains.re (ι := Fin p) ((mat u ^ m) 1 1) ≤ B1 :=
    fun m => hB1 ⟨_, hpow m, rfl⟩
  have hb2 : ∀ m : ℕ, CliffAuto.Domains.normSq (ι := Fin p) ((mat u ^ m) 0 1) ≤ B2 :=
    fun m => hB2 ⟨_, hpow m, rfl⟩
  set s := Real.sqrt (ht x.1) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 x.2
  have hmat : mat u = !![algebraMap ℝ (C p) s, s⁻¹ • zpart x.1; 0, algebraMap ℝ (C p) s⁻¹] :=
    rfl
  have hle1 : s ≤ 1 := by
    by_contra h
    replace h := not_le.mp h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B0 h
    have := hb0 n
    rw [hmat, (pow_upper_tri s s⁻¹ _ n).1, re_algebraMap] at this
    linarith
  have hle2 : s⁻¹ ≤ 1 := by
    by_contra h
    replace h := not_le.mp h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B1 h
    have := hb1 n
    rw [hmat, (pow_upper_tri s s⁻¹ _ n).2.2, re_algebraMap] at this
    linarith
  have hs1 : s = 1 := le_antisymm hle1 ((inv_le_one₀ hs0).1 hle2)
  have hmat1 : mat u = (!![1, zpart x.1; 0, 1] : M₂) := by
    rw [hmat, hs1]; simp
  have hz : zpart x.1 = 0 := by
    by_contra hz
    have hpos : 0 < CliffAuto.Domains.normSq (ι := Fin p) (zpart x.1) :=
      lt_of_le_of_ne (CliffAuto.Domains.normSq_nonneg _)
        (fun h => hz (CliffAuto.Domains.eq_zero_of_normSq_eq_zero h.symm))
    obtain ⟨n, hn⟩ := exists_nat_gt (max (B2 / CliffAuto.Domains.normSq (ι := Fin p) (zpart x.1)) 1)
    have := hb2 n
    rw [hmat1, (pow_unip _ n).2.1] at this
    have h3 : (n : ℝ) ^ 2 * CliffAuto.Domains.normSq (ι := Fin p) (zpart x.1) ≤ B2 :=
      (CliffAuto.Domains.normSq_smul (ι := Fin p) (n : ℝ) (zpart x.1)).symm.le.trans this
    have h1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    have h2 := lt_of_le_of_lt (le_max_left _ _) hn
    rw [div_lt_iff₀ hpos] at h2
    have h4 : (n : ℝ) * CliffAuto.Domains.normSq (ι := Fin p) (zpart x.1) ≤
        (n : ℝ) ^ 2 * CliffAuto.Domains.normSq (ι := Fin p) (zpart x.1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hpos.le
    linarith
  have hu1 : u = 1 := by
    have h : mat u = mat 1 := by
      rw [hmat1, hz]
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    exact Subtype.ext (Subtype.ext h)
  have hxi : x = iN := by rw [← upper_smul x, ← hu, hu1, one_smul]
  rw [← stabilizer_iN, MulAction.mem_stabilizer_iff]
  exact hxi

/-- **Maximal compactness of `SU_2(CC_n)`** (auto tex, the sentence after the definition of
`SU_2(CC_n)` in `sec:symmetric-space`, line 3968, used in the proof of
`T:symmetric-space-clifford`, label at line 3973):

> The groups `SU_2(CC_n)` and `PSU_2(CC_n)` are maximal compact subgroups of `SL_2(CC_n)`
> and `PSL_2(CC_n)`, respectively.

Formalized clause: `SU_2(CC_n)` is a maximal compact subgroup of `SL_2(CC_n)`, namely
1. `SU_2(CC_n)` is compact;
2. every compact subgroup `K` of `SL_2(CC_n)` with `SU_2(CC_n) ≤ K` equals `SU_2(CC_n)`.

Conventions: `CC_n = C p`, `n = p + 1`; `SL_2(CC_n)` is `SL2 p` and `SU_2(CC_n)` is `SU2 p`
(`Representability/SymSpace.lean`). The topology of `CC_n` is the module topology of the
finite-dimensional real vector space `C p` (`topC`, the unique Hausdorff vector-space
topology); `M_2(CC_n)` has the product topology and `SL_2(CC_n)` the topology induced by
`g ↦ mat g` (`topSL2`). These are local instances of this file.

Divergences: the `PSU_2(CC_n) ⊂ PSL_2(CC_n)` clause is not formalized. No Lie group structure
is used: "compact subgroup" means a subgroup that is a compact subset, and maximality is
among compact subgroups containing `SU_2(CC_n)`, which is the standard meaning.

Proof (not the tex's, which gives none): `SU_2(CC_n)` is closed (all conditions of `def:gl2`
are closed, `isClosed_glgSL2`) and bounded (`g g^† = 1` gives `|a|² + |b|² = 1` for each row,
via `Re(x \bar x) = |x|²`). For maximality, if `g ∈ K`, then with `x = g(i_n)` the upper
triangular `u = (s, s^{-1}z; 0, s^{-1})` sending `i_n` to `x` satisfies `g^{-1}u ∈ SU_2 ≤ K`,
so `u ∈ K`; boundedness of the powers `u^m` forces `s = 1`, then `z = 0`, so `x = i_n` and
`g ∈ Stab(i_n) = SU_2(CC_n)`. -/
theorem SU2_maximal_compact :
    IsCompact (SU2 p : Set (SL2 p)) ∧
      ∀ K : Subgroup (SL2 p), IsCompact (K : Set (SL2 p)) → SU2 p ≤ K → K = SU2 p :=
  ⟨isCompact_SU2, fun _ hK hle =>
    le_antisymm (le_SU2_of_isCompact_image (isCompact_iff_image.1 hK) hle) hle⟩

end CliffAuto.Representability.SymSpaceMaxCompact
