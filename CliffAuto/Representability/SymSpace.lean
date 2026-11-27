import CliffAuto.Domains.L4684

/-!
# `T:symmetric-space-clifford` and `thm:h-as-sym-space`: `ℋ^{n+1}` as a homogeneous space

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, subsection
`sec:symmetric-space`: `T:symmetric-space-clifford` (line 4163), the definition of
`SU_2(CC_n)` (line 4155), and `thm:h-as-sym-space` (line 4189).

Main declarations: `T_symmetric_space_clifford`, `thm_h_as_sym_space`; the action
`instMulActionHyp` of `SL_2(CC_n)` on `ℋ^{n+1}` (transported along `Φ` of `Domains/L4684.lean`,
equal to the Möbius action by `vec_smul`), the subgroup `SU2`, `stabilizer_iN`, the group
structure `instGroupSpin` on `Spin(Q)`, its action `instMulActionSpin`, `Kspin`,
`stabilizer_spin`, `mem_Kspin_iff`.

Both results are PARTIAL: the algebraic content (transitivity, stabilizer of `i_n`,
equivariant bijection `G/K ≃ ℋ^{n+1}`, kernel `{±1}`) is proved; the Riemannian /
symmetric-space / Lie-group content is not formalizable with current Mathlib (see the two
theorem docstrings for the precise list).

Reused: `phiEquiv`, `phi_equivariant`, `psiPt`, `Hyp` (`Domains/L4684.lean`), `act_hmat`,
`dagger`, `dagger_eq`, `swapJ`, `mul_adj_of_SL2`, `adj_mul_of_SL2` (`Domains/L4673.lean`),
`item5_kernel`, `eN`, `stronglyAnisotropic` (`Mobius/Isometries.lean`), `glgSL2EquivSpin`,
`glgPsiC_tau`, `glgPsiC_adj` (`Clifford/GLGroup.lean`), `gl2s_short_subset`
(`Clifford/GL2Short.lean`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Domains CliffAuto.Domains.BubbleDomain CliffAuto.Domains.L4673
open CliffAuto.Domains.L4684 CliffAuto.Mobius.Isometries

noncomputable section

namespace CliffAuto.Representability.SymSpace

/-! ### Orbit-stabilizer for a transitive action -/

section General

variable {G X : Type*} [Group G] [MulAction G X]

/-- For a transitive action and `x₀ ∈ X`, the orbit map `G ⧸ Stab(x₀) ≃ X`, `[g] ↦ g x₀`. -/
def quotientEquiv [MulAction.IsPretransitive G X] (x₀ : X) :
    G ⧸ MulAction.stabilizer G x₀ ≃ X :=
  (MulAction.orbitEquivQuotientStabilizer G x₀).symm.trans
    (Equiv.subtypeUnivEquiv fun x => MulAction.exists_smul_eq G x₀ x)

theorem quotientEquiv_mk [MulAction.IsPretransitive G X] (x₀ : X) (g : G) :
    quotientEquiv x₀ (g : G ⧸ MulAction.stabilizer G x₀) = g • x₀ := by
  simp [quotientEquiv, Equiv.subtypeUnivEquiv]

/-- The orbit map identifies `G ⧸ H` with `X` as `G`-sets whenever `H = Stab(x₀)`. -/
theorem exists_equivariant_equiv [MulAction.IsPretransitive G X] (x₀ : X) (H : Subgroup G)
    (hH : MulAction.stabilizer G x₀ = H) :
    ∃ e : G ⧸ H ≃ X, (∀ g : G, e (g : G ⧸ H) = g • x₀) ∧
      ∀ (g : G) (y : G ⧸ H), e (g • y) = g • e y := by
  subst hH
  refine ⟨quotientEquiv x₀, quotientEquiv_mk x₀, fun g y => ?_⟩
  induction y using QuotientGroup.induction_on with
  | H h =>
    rw [MulAction.Quotient.smul_mk, quotientEquiv_mk, quotientEquiv_mk, smul_eq_mul, mul_smul]

end General

variable {p : ℕ}

variable (p) in
/-- `SL_2(CC_n)` (`def:gl2` with `Δ = 1`), `CC_n = C p`, `n = p + 1`. -/
abbrev SL2 := glgSL2Subgroup (sumSq (Fin p))

/-! ### The action of `SL_2(CC_n)` on `ℋ^{n+1}` -/

/-- `SL_2(CC_n)` acts on `ℋ^{n+1}`, transported along `Φ` from the action
`g · [A] = [g A g^†]` on homothety classes; by `phi_equivariant` it is the Möbius action
`x ↦ (ax + b)(cx + d)^{-1}` (`vec_smul`). -/
instance instMulActionHyp : MulAction (SL2 p) (Hyp p) where
  smul g x := phiEquiv (g • phiEquiv.symm x)
  one_smul x := by
    change phiEquiv ((1 : SL2 p) • phiEquiv.symm x) = x
    rw [one_smul, Equiv.apply_symm_apply]
  mul_smul g h x := by
    change phiEquiv ((g * h) • phiEquiv.symm x) =
      phiEquiv (g • phiEquiv.symm (phiEquiv (h • phiEquiv.symm x)))
    rw [Equiv.symm_apply_apply, mul_smul]

theorem smul_def (g : SL2 p) (x : Hyp p) : g • x = phiEquiv (g • phiEquiv.symm x) := rfl

/-- The action is the Möbius action `g(x) = (ax + b)(cx + d)^{-1}` (computed in `C_{n+1}`). -/
theorem vec_smul (g : SL2 p) (x : Hyp p) :
    vec (p + 1) (g • x).1 = gmap ((sl2Mat g).map (incl p 1)) x.1 := by
  have h := phi_equivariant g (phiEquiv.symm x)
  have hx : phi (phiEquiv.symm x) = x := phiEquiv.apply_symm_apply x
  rw [hx] at h
  exact h

/-- The base point `i_n ∈ ℋ^{n+1}`. -/
def iN : Hyp p := ⟨eN p, by simp [ht, eN]⟩

theorem zpart_eN : zpart (eN p) = 0 := by
  have : Fin.init (Pi.single (Fin.last p) (1 : ℝ) : Fin (p + 1) → ℝ) = 0 := by
    ext i; simp [Fin.init, Fin.castSucc_ne_last]
  simp only [zpart, eN]
  rw [this, Prod.mk_zero_zero, map_zero]

theorem normSq_zero' : normSq (ι := Fin p) (0 : Clf (sumSq (Fin p))) = 0 := by
  unfold normSq; rw [LinearEquiv.map_zero]; simp

theorem hermX_eN : hermX (eN p) = 1 := by
  have h1 : ht (eN p) = 1 := by simp [ht, eN]
  have h0 : normSq (ι := Fin p) (zpart (eN p)) = 0 := by rw [zpart_eN]; exact normSq_zero'
  show hmat (Q p) (ht (eN p) ^ 2 + normSq (ι := Fin p) (zpart (eN p))) (zpart (eN p)) 1 = 1
  rw [h0, h1, zpart_eN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hmat, bar]

/-- The underlying matrix of `g ∈ SL_2(CC_n)`, in `M_2(C p)`. -/
abbrev mat (g : SL2 p) : Matrix (Fin 2) (Fin 2) (C p) := sl2Mat g

theorem mat_mem (g : SL2 p) : mat g ∈ glgSL2 (Q p) := sl2Mat_mem g

theorem mat_mul (g h : SL2 p) : mat (g * h) = mat g * mat h := rfl

/-- `g · i_n = x` iff `g g^† = k Φ^{-1}(x)` for some `k > 0`. -/
theorem smul_iN_eq_iff (g : SL2 p) (x : Hyp p) :
    g • (iN : Hyp p) = x ↔ ∃ k : ℝ, 0 < k ∧ mat g * dagger (Q p) (mat g) = k • hermX x.1 := by
  rw [smul_def, ← Equiv.eq_symm_apply]
  change g • Quotient.mk (homothety p) (psiPt iN) = Quotient.mk (homothety p) (psiPt x) ↔ _
  rw [smul_mk, Quotient.eq]
  change (∃ k : ℝ, 0 < k ∧ mat g * hermX (eN p) * dagger (Q p) (mat g) = k • hermX x.1) ↔ _
  rw [hermX_eN, mul_one]

/-! ### Transitivity -/

theorem upper_mem {s : ℝ} (hs : s ≠ 0) {z : C p} (hz : z ∈ Vec (Q p)) :
    (!![algebraMap ℝ (C p) s, s⁻¹ • z; 0, algebraMap ℝ (C p) s⁻¹] :
      Matrix (Fin 2) (Fin 2) (C p)) ∈ glgSL2 (Q p) := by
  have hpd : pseudodet (Q p) (!![algebraMap ℝ (C p) s, s⁻¹ • z; 0, algebraMap ℝ (C p) s⁻¹] :
      Matrix (Fin 2) (Fin 2) (C p)) = 1 := by
    simp [pseudodet, ← map_mul, mul_inv_cancel₀ hs]
  refine ⟨gl2s_short_subset (Q p) two_ne_zero _ rho_one stronglyAnisotropic ⟨?_, ?_, ?_, ?_⟩,
    hpd⟩
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    exact ⟨Cusps.vec_mem_monoid _ (algebraMap_mem_Vec _ _),
      Cusps.vec_mem_monoid _ ((Vec (Q p)).smul_mem _ hz), Cusps.zero_mem_monoid _,
      Cusps.vec_mem_monoid _ (algebraMap_mem_Vec _ _)⟩
  · exact ⟨1, by rw [hpd, Units.val_one, map_one]⟩
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [← Algebra.smul_def]
    exact (Vec (Q p)).smul_mem _ (transpose_mem_Vec _ ((Vec (Q p)).smul_mem _ hz))
  · simp [zero_mem]

/-- The upper triangular element `(√ζ, z/√ζ; 0, 1/√ζ)` sending `i_n` to `x = z + i_n ζ`. -/
def upper (x : Hyp p) : SL2 p :=
  have h := upper_mem (Real.sqrt_pos.2 x.2).ne' (zpart_mem x.1)
  ⟨⟨_, h.1⟩, (glgSL2Subgroup_mem_iff _).2 h⟩

theorem upper_smul (x : Hyp p) : upper x • (iN : Hyp p) = x := by
  rw [smul_iN_eq_iff]
  refine ⟨(ht x.1)⁻¹, inv_pos.2 x.2, ?_⟩
  set s := Real.sqrt (ht x.1)
  set z := zpart x.1
  have hs : s * s = ht x.1 := Real.mul_self_sqrt x.2.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 x.2).ne'
  have hz : z * bar (Q p) z = algebraMap ℝ (C p) (normSq (ι := Fin p) z) :=
    nrd_eq_normSq (isScalar_nrd_of_mem_Vec (zpart_mem x.1))
  change (!![algebraMap ℝ (C p) s, s⁻¹ • z; 0,
      algebraMap ℝ (C p) s⁻¹] : Matrix (Fin 2) (Fin 2) (C p)) *
    dagger (Q p) !![algebraMap ℝ (C p) s, s⁻¹ • z; 0,
      algebraMap ℝ (C p) s⁻¹] = _
  have hinv : s⁻¹ * s⁻¹ = (ht x.1)⁻¹ := by rw [← mul_inv, hs]
  have hX : hermX x.1 = hmat (Q p) (ht x.1 ^ 2 + normSq (ι := Fin p) z) z 1 := rfl
  rw [hX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dagger, hmat, Matrix.mul_apply, Fin.sum_univ_two, bar_algebraMap]
  · rw [hz]
    simp only [Algebra.smul_def, ← map_mul, ← map_pow, ← map_add]
    congr 1
    rw [← hs]; field_simp
  · rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul, hinv]
  · rw [← Algebra.smul_def, smul_smul, hinv]
  · rw [← map_mul, hinv, Algebra.smul_def, mul_one]

instance : MulAction.IsPretransitive (SL2 p) (Hyp p) :=
  ⟨fun x y => ⟨upper y * (upper x)⁻¹, by
    rw [mul_smul, show (upper x)⁻¹ • x = iN from inv_smul_eq_iff.2 (upper_smul x).symm,
      upper_smul]⟩⟩

/-! ### The stabilizer of `i_n` is `SU_2(CC_n)` -/

/-- `g = (a b; c d)` has the form `(a b; -b' a')` (`'` the main involution `parity`). -/
def IsSU2 (g : Matrix (Fin 2) (Fin 2) (C p)) : Prop :=
  g 1 0 = -parity (Q p) (g 0 1) ∧ g 1 1 = parity (Q p) (g 0 0)

theorem isSU2_iff_dagger (g : Matrix (Fin 2) (Fin 2) (C p)) :
    IsSU2 g ↔ dagger (Q p) g = cliffordAdj (Q p) g := by
  constructor
  · rintro ⟨h1, h2⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dagger, cliffordAdj, h1, h2, bar_parity, transpose_parity]
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    simp only [dagger, cliffordAdj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01
    refine ⟨?_, ?_⟩
    · have := congrArg (bar (Q p)) e01
      rwa [bar_bar, map_neg, bar_transpose] at this
    · have := congrArg (transpose (Q p)) e00
      rw [transpose_transpose, transpose_bar] at this
      exact this.symm

theorem unitary_iff {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgSL2 (Q p)) :
    g * dagger (Q p) g = 1 ↔ dagger (Q p) g = cliffordAdj (Q p) g := by
  constructor
  · intro h
    calc dagger (Q p) g = cliffordAdj (Q p) g * g * dagger (Q p) g := by
          rw [adj_mul_of_SL2 (Q p) hg, one_mul]
      _ = cliffordAdj (Q p) g := by rw [mul_assoc, h, mul_one]
  · intro h; rw [h]; exact mul_adj_of_SL2 (Q p) hg

theorem hmat_one_zero_one : hmat (Q p) (1 : ℝ) (0 : C p) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hmat]

theorem smul_iN_eq_iN_iff (g : SL2 p) :
    g • (iN : Hyp p) = iN ↔ mat g * dagger (Q p) (mat g) = 1 := by
  rw [smul_iN_eq_iff]
  change (∃ k : ℝ, 0 < k ∧ mat g * dagger (Q p) (mat g) = k • hermX (eN p)) ↔ _
  rw [hermX_eN]
  constructor
  · rintro ⟨k, hk, hgk⟩
    obtain ⟨v, t, b, -, he, hdet⟩ := act_hmat (Q p) (mat_mem g) 1 1 (zero_mem (Vec (Q p)))
    rw [hmat_one_zero_one, mul_one, hgk] at he
    have e00 := congrFun (congrFun he 0) 0
    have e01 := congrFun (congrFun he 0) 1
    have e11 := congrFun (congrFun he 1) 1
    simp only [hmat, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_zero] at e00 e01 e11
    rw [Algebra.smul_def, mul_one] at e00 e11
    have hv := CliffAuto.Mobius.GMtoGL2.algebraMap_C_injective e00.symm
    have ht' := CliffAuto.Mobius.GMtoGL2.algebraMap_C_injective e11.symm
    simp only [← e01, hv, ht', zero_mul, map_zero, zero_sub, mul_one, neg_inj] at hdet
    have hkk : k * k = 1 := CliffAuto.Mobius.GMtoGL2.algebraMap_C_injective (by rw [hdet, map_one])
    have hk1 : k = 1 := by nlinarith
    rw [hgk, hk1, one_smul]
  · intro h
    exact ⟨1, one_pos, by rw [h, one_smul]⟩

theorem isSU2_iff_smul (g : SL2 p) : IsSU2 (mat g) ↔ g • (iN : Hyp p) = iN := by
  rw [isSU2_iff_dagger, ← unitary_iff (mat_mem g), smul_iN_eq_iN_iff]

variable (p) in
/-- The Clifford special unitary group
`SU_2(CC_n) = {(a b; -b' a') ∈ SL_2(CC_n)}`. It is a subgroup because it is the stabilizer of
`i_n` (`isSU2_iff_smul`). -/
def SU2 : Subgroup (SL2 p) where
  carrier := {g | IsSU2 (mat g)}
  one_mem' := (isSU2_iff_smul 1).2 (one_smul _ _)
  mul_mem' {g h} hg hh := (isSU2_iff_smul _).2 (by
    rw [mul_smul, (isSU2_iff_smul h).1 hh, (isSU2_iff_smul g).1 hg])
  inv_mem' {g} hg := (isSU2_iff_smul _).2 (inv_smul_eq_iff.2 ((isSU2_iff_smul g).1 hg).symm)

theorem mem_SU2 (g : SL2 p) : g ∈ SU2 p ↔ IsSU2 (mat g) := Iff.rfl

theorem stabilizer_iN : MulAction.stabilizer (SL2 p) (iN : Hyp p) = SU2 p := by
  ext g; rw [MulAction.mem_stabilizer_iff, mem_SU2, isSU2_iff_smul]

/-! ### `T:symmetric-space-clifford` -/

set_option synthInstance.maxHeartbeats 200000 in
/-- **`T:symmetric-space-clifford`** (auto tex, label `T:symmetric-space-clifford`, line 4163):

> As symmetric spaces we have `ℋ^{n+1} ≅ SL_2(CC_n)/SU_2(CC_n)`.

PARTIAL formalization: the algebraic content, as homogeneous spaces. Conjuncts:
1. the action of `SL_2(CC_n)` on `ℋ^{n+1}` (`instMulActionHyp`) is the Möbius action
   `x ↦ (ax + b)(cx + d)^{-1}`;
2. it is transitive;
3. the stabilizer of `i_n` is `SU_2(CC_n) = {(a b; -b' a') ∈ SL_2(CC_n)}` (the statement
   attributed in the tex to `[Waterman1993, p. 97]`; proved here directly);
4. the orbit map `[g] ↦ g(i_n)` is a bijection `SL_2(CC_n)/SU_2(CC_n) ≃ ℋ^{n+1}` commuting
   with the left actions of `SL_2(CC_n)`;
5. the kernel of the action is `{±1}` (`item5_kernel`), so the action factors through
   `PSL_2(CC_n)` and `SU_2(CC_n) → PSU_2(CC_n)` has the same kernel as `SL_2 → PSL_2`.

Conventions: `CC_n = C p`, `n = p + 1`; `SL_2(CC_n)` is `glgSL2Subgroup (sumSq (Fin p))`;
`ℋ^{n+1}` is `Hyp p = {x ∈ V_{n+1} : x_n > 0}`; `i_n` is `iN`; `'` is the main involution
`parity`.

Divergences / missing: "as symmetric spaces" is not formalized. Mathlib has no Riemannian
manifold `ℋ^{n+1}`, no symmetric-space structure, and no Lie group structure (or topology) on
`SL_2(CC_n)`; so neither the diffeomorphism nor the isometry statement, the identification
`PSL_2(CC_n) ≅ O_{1,n+1}(ℝ)°` used in the printed proof (`thm:isometries-and-mobius` item 5,
not formalized), nor maximal compactness of `SU_2(CC_n)` is stated. The proof does not go
through `E:symmetric-space-classic`; the bijection is the orbit-stabilizer bijection. -/
theorem T_symmetric_space_clifford :
    (∀ (g : SL2 p) (x : Hyp p), vec (p + 1) (g • x).1 = gmap ((sl2Mat g).map (incl p 1)) x.1) ∧
    MulAction.IsPretransitive (SL2 p) (Hyp p) ∧
    MulAction.stabilizer (SL2 p) (iN : Hyp p) = SU2 p ∧
    (∃ e : SL2 p ⧸ SU2 p ≃ Hyp p, (∀ g : SL2 p, e (g : SL2 p ⧸ SU2 p) = g • iN) ∧
      ∀ (g : SL2 p) (y : SL2 p ⧸ SU2 p), e (g • y) = g • e y) ∧
    (∀ g : SL2 p, (∀ x : Hyp p, g • x = x) → mat g = 1 ∨ mat g = -1) := by
  refine ⟨vec_smul, inferInstance, stabilizer_iN,
    exists_equivariant_equiv iN (SU2 p) stabilizer_iN, fun g hg => ?_⟩
  refine item5_kernel (mat_mem g) fun x hx => ?_
  have h := vec_smul g ⟨x, hx⟩
  rw [hg] at h
  exact h.symm

/-! ### `thm:h-as-sym-space`: `Spin_{1,n+1}(ℝ)` -/

variable (p) in
/-- `Spin(Q) = Spin_{1,n+1}(ℝ)` for `Q = q - yz + x²` on `V_n ⊕ ℝ² ⊕ ℝ`, `q = sumSq (Fin p)`
(`defn:spin`, `glgSpin`; `lem:pre-exceptional`). -/
abbrev Spin := glgSpinSubmonoid (sumSq (Fin p))

/-- `ψ : SL_2(CC_n) ≅ Spin(Q)` (`lem:pre-exceptional`, `lem:gl-is-group`). -/
abbrev psiE : SL2 p ≃* Spin p := glgSL2EquivSpin (sumSq (Fin p))

/-- `Spin(Q)` is a group (transported along `ψ`; the inverse is `z^*`). -/
instance instGroupSpin : Group (Spin p) :=
  { (inferInstance : Monoid (Spin p)) with
    inv := fun z => psiE ((psiE (p := p)).symm z)⁻¹
    inv_mul_cancel := fun z => by
      change psiE ((psiE (p := p)).symm z)⁻¹ * z = 1
      obtain ⟨g, rfl⟩ := (psiE (p := p)).surjective z
      rw [MulEquiv.symm_apply_apply, ← map_mul, inv_mul_cancel, map_one] }

/-- `Spin(Q)` acts on `ℋ^{n+1}` through `ψ^{-1}`. -/
instance instMulActionSpin : MulAction (Spin p) (Hyp p) :=
  MulAction.compHom _ (psiE (p := p)).symm.toMonoidHom

theorem spin_smul_def (z : Spin p) (x : Hyp p) : z • x = (psiE (p := p)).symm z • x := rfl

instance : MulAction.IsPretransitive (Spin p) (Hyp p) :=
  ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL2 p) x y
    exact ⟨psiE g, by rw [spin_smul_def, MulEquiv.symm_apply_apply, hg]⟩⟩

variable (p) in
/-- `K = ψ(SU_2(CC_n)) ⊂ Spin(Q)`. -/
def Kspin : Subgroup (Spin p) := (SU2 p).map (psiE (p := p)).toMonoidHom

theorem stabilizer_spin : MulAction.stabilizer (Spin p) (iN : Hyp p) = Kspin p := by
  ext z
  rw [MulAction.mem_stabilizer_iff, Kspin, Subgroup.mem_map_equiv, spin_smul_def, mem_SU2,
    isSU2_iff_smul]

variable (p) in
/-- `u = e ψ(J) ∈ Clf(Q)`, `J = (0 1; 1 0)`, `e` the Bott element (`bottE`). -/
def uElt : CliffordAlgebra (glgQ (sumSq (Fin p))) :=
  bottE (bott1Form (sumSq (Fin p))) * glgPsiC (sumSq (Fin p)) (swapJ (sumSq (Fin p)))

theorem psiE_val (g : SL2 p) :
    ((psiE g : Spin p) : CliffordAlgebra (glgQ (sumSq (Fin p)))) =
      glgPsiC (sumSq (Fin p)) (sl2Mat g) := rfl

/-- `g ∈ SU_2(CC_n)` iff `ψ(g)` commutes with `u = e ψ(J)`. -/
theorem mem_SU2_iff_comm (g : SL2 p) :
    g ∈ SU2 p ↔ (psiE g : CliffordAlgebra (glgQ (sumSq (Fin p)))) * uElt p =
      uElt p * (psiE g : CliffordAlgebra (glgQ (sumSq (Fin p)))) := by
  rw [mem_SU2, isSU2_iff_dagger, psiE_val]
  change dagger (sumSq (Fin p)) (sl2Mat g) = cliffordAdj (sumSq (Fin p)) (sl2Mat g) ↔ _
  set q := sumSq (Fin p)
  set A := sl2Mat g
  set Z := glgPsiC q A
  set P := glgPsiC q (swapJ q)
  set E := bottE (bott1Form q)
  set T := glgPsiC q (matTau q A)
  have hET : E * T = reverse Z * E := glgPsiC_tau A
  have hPP : P * P = 1 := by rw [← glgPsiC_mul, swapJ_mul_swapJ, glgPsiC_one]
  have hEE : E * E = -1 := bottE_sq _
  have hZ1 : Z * reverse Z = 1 := by
    rw [← glgPsiC_adj, ← glgPsiC_mul, mul_adj_of_SL2 q (sl2Mat_mem g), glgPsiC_one]
  have hZ2 : reverse Z * Z = 1 := by
    rw [← glgPsiC_adj, ← glgPsiC_mul, adj_mul_of_SL2 q (sl2Mat_mem g), glgPsiC_one]
  have s1 : dagger q A = cliffordAdj q A ↔ P * T * P = reverse Z := by
    rw [← glgPsiC_injective.eq_iff, dagger_eq, glgPsiC_mul, glgPsiC_mul, glgPsiC_adj]
  have s2 : P * T * P = reverse Z ↔ reverse Z * (E * P) = E * P * reverse Z := by
    constructor
    · intro h
      calc reverse Z * (E * P) = E * T * P := by rw [← mul_assoc, hET]
        _ = E * (P * P) * T * P := by rw [hPP, mul_one]
        _ = E * P * (P * T * P) := by simp only [mul_assoc]
        _ = E * P * reverse Z := by rw [h]
    · intro h
      have hw : -(P * E) * (E * P) = 1 := by
        rw [neg_mul, show P * E * (E * P) = P * (E * E) * P by simp only [mul_assoc], hEE,
          mul_neg_one, neg_mul, hPP, neg_neg]
      calc P * T * P = -(P * E) * (E * T * P) := by
            rw [neg_mul, show P * E * (E * T * P) = P * (E * E) * T * P by simp only [mul_assoc],
              hEE, mul_neg_one, neg_mul, neg_mul, neg_neg]
        _ = -(P * E) * (reverse Z * (E * P)) := by rw [hET, mul_assoc (reverse Z)]
        _ = -(P * E) * (E * P) * reverse Z := by rw [h, mul_assoc (-(P * E))]
        _ = reverse Z := by rw [hw, one_mul]
  have s3 : reverse Z * (E * P) = E * P * reverse Z ↔ Z * (E * P) = E * P * Z := by
    set u := E * P
    constructor
    · intro h
      calc Z * u = Z * u * (reverse Z * Z) := by rw [hZ2, mul_one]
        _ = Z * (u * reverse Z) * Z := by simp only [mul_assoc]
        _ = Z * (reverse Z * u) * Z := by rw [h]
        _ = u * Z := by rw [← mul_assoc, hZ1, one_mul]
    · intro h
      calc reverse Z * u = reverse Z * u * (Z * reverse Z) := by rw [hZ1, mul_one]
        _ = reverse Z * (u * Z) * reverse Z := by simp only [mul_assoc]
        _ = reverse Z * (Z * u) * reverse Z := by rw [h]
        _ = u * reverse Z := by rw [← mul_assoc, hZ2, one_mul]
  rw [s1, s2, s3]
  rfl

/-- `K = ψ(SU_2(CC_n))` is the centralizer of `u = e ψ(J)` in `Spin(Q)`. -/
theorem mem_Kspin_iff (z : Spin p) :
    z ∈ Kspin p ↔ (z : CliffordAlgebra (glgQ (sumSq (Fin p)))) * uElt p = uElt p * z := by
  rw [Kspin, Subgroup.mem_map_equiv, mem_SU2_iff_comm, MulEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 200000 in
/-- **`thm:h-as-sym-space`** (auto tex, label `thm:h-as-sym-space`, line 4189):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K = Spin_{n+1}(ℝ)` is a maximal compact subgroup of
> `Spin_{1,n+1}(ℝ)`.

PARTIAL formalization: the algebraic content, as homogeneous spaces. `Spin_{1,n+1}(ℝ)` is
`Spin(Q)` of `defn:spin` for `Q = q - yz + x²` on `V_n ⊕ ℝ² ⊕ ℝ` (`glgQ`, signature `(n+1, 1)`
up to the sign convention `Clf Q = CliffordAlgebra (-Q)`), acting on `ℋ^{n+1}` through the
isomorphism `ψ : SL_2(CC_n) ≅ Spin(Q)` of `lem:pre-exceptional`/`lem:gl-is-group`. Conjuncts:
1. the action is transitive;
2. the stabilizer of `i_n` is `K = ψ(SU_2(CC_n))`;
3. `K` is the centralizer in `Spin(Q)` of `u = e ψ(J)`, `J = (0 1; 1 0)`;
4. the orbit map is a `Spin(Q)`-equivariant bijection `Spin(Q)/K ≃ ℋ^{n+1}`;
5. the kernel of the action is `{±1} ⊂ K`.

Divergences / missing:
* The printed proof goes through `E:symmetric-space-classic` (`ℋ^{n+1} ≅ O_{1,n+1}(ℝ)°/O_{n+1}(ℝ)°`)
  and the covering `Spin_{1,n+1}(ℝ) → O_{1,n+1}(ℝ)°`. Neither is formalized: Mathlib has no
  hyperboloid model or Riemannian structure on `ℋ^{n+1}`, no identification of its isometry
  group with `O_{1,n+1}(ℝ)°`, and no surjectivity of the vector representation
  `Spin → SO°`. Here the action comes instead from `SL_2(CC_n)` (`T_symmetric_space_clifford`).
* `K = Spin_{n+1}(ℝ)` is proved only in the form "centralizer of `u`". The identification of
  this centralizer with `Spin` of the positive definite hyperplane `u^⊥` (which needs that `u`
  is an anisotropic vector of `W_Q` and that even elements commuting with `u` lie in
  `Clf(u^⊥)`) is NOT formalized.
* "Maximal compact" is not formalized: no topology/Lie group structure is put on `Spin(Q)`.
* `ℋ^{n+1} ≅ G/K` is a bijection of `G`-sets, not a diffeomorphism. -/
theorem thm_h_as_sym_space :
    MulAction.IsPretransitive (Spin p) (Hyp p) ∧
    MulAction.stabilizer (Spin p) (iN : Hyp p) = Kspin p ∧
    (∀ z : Spin p, z ∈ Kspin p ↔
      (z : CliffordAlgebra (glgQ (sumSq (Fin p)))) * uElt p = uElt p * z) ∧
    (∃ e : Spin p ⧸ Kspin p ≃ Hyp p, (∀ z : Spin p, e (z : Spin p ⧸ Kspin p) = z • iN) ∧
      ∀ (z : Spin p) (y : Spin p ⧸ Kspin p), e (z • y) = z • e y) ∧
    (∀ z : Spin p, (∀ x : Hyp p, z • x = x) →
      (z : CliffordAlgebra (glgQ (sumSq (Fin p)))) = 1 ∨
        (z : CliffordAlgebra (glgQ (sumSq (Fin p)))) = -1) := by
  refine ⟨inferInstance, stabilizer_spin, mem_Kspin_iff,
    exists_equivariant_equiv iN (Kspin p) stabilizer_spin, fun z hz => ?_⟩
  obtain ⟨g, rfl⟩ := (psiE (p := p)).surjective z
  have hg : ∀ x : Hyp p, g • x = x := fun x => by
    have := hz x; rwa [spin_smul_def, MulEquiv.symm_apply_apply] at this
  rw [psiE_val]
  rcases T_symmetric_space_clifford.2.2.2.2 g hg with h | h
  · left; change glgPsiC _ (mat g) = 1; rw [h]; exact glgPsiC_one
  · right; change glgPsiC _ (mat g) = -1; rw [h]; simp [glgPsiC]

end CliffAuto.Representability.SymSpace
