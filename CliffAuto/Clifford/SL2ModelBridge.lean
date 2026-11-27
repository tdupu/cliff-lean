import CliffAuto.Clifford.SL2GLGroupBridge
import CliffAuto.Clifford.BigForm
import CliffAuto.Orders.CoveringRadius
import CliffAuto.CasesSmall.CliffordSL2
import CliffAuto.CasesO4.O4Euclidean

/-!
# Bridging the last two `SL₂(𝒪)` encodings to `IsSL2O` and `glgSL2`

This file has two parts. `SL2QuatBridge` handles the quaternion encoding
`CasesSmall.IsCliffordSL2`. `SL2BladeBridge` (second module docstring below) handles the
blade-model encoding `CasesLarge/C111.SL2`.

## Part 1: the quaternion encoding `IsCliffordSL2`

Consistency bridge (NIGHT-QUEUE item 2), not a new manuscript claim. The target is
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`: `eqn:clifford-algebraic`
(L407–411), `def:clifford-bianchi-groups` (L462), `def:gl2` (L1636) and `thm:gl2-short`
(L1688).

`CasesSmall.IsCliffordSL2` (in `CasesSmall/CliffordSL2.lean`) is the `SL₂` encoding used for the
quaternion cases `(-1,-1/ℚ)` (`Hamilton.lean`) and `(-1,-3/ℚ)` (`Quat13.lean`). It works in the
quaternion model `ℍ[K,c₁,0,c₃]` of `C₃ = Clf(K², q)` and records only
`Δ = a d^* - b c^* = 1`, `a^* c ∈ V` and `b^* d ∈ V`.
`ClosedUnderConj.IsSL2` records the Clifford-monoid condition on the entries, `Δ = 1`, and the
**row** conditions `a b^*, c d^* ∈ V`.

## Model

`qH c₁ c₃ = -(CliffordAlgebraQuaternion.Q c₁ c₃)`, so `Clf (qH c₁ c₃)` is Mathlib's
`CliffordAlgebra (-(-Q c₁ c₃))` with `i₁² = c₁`, `i₂² = c₃`. `E : Clf (qH c₁ c₃) ≃ₐ ℍ[K,c₁,0,c₃]`
is `CliffordAlgebra.equivOfIsometry (-(-Q) ≅ Q)` followed by Mathlib's
`CliffordAlgebraQuaternion.equiv`. It sends `ι(x,y) ↦ x i + y j` (`E_ι`), reversion to
`CasesSmall.rev` (`E_reverse`), Clifford conjugation to `star` (`E_bar`) and `Vec` to
`{imK = 0}` (`mem_Vec_iff_imK`). This is the field-general analogue of `OneBubbleO3.phi` (the
`ℝ`-model `C 2 → ℍ[ℝ]`), which is not used. The `IsCliffordSL2` users are over `ℚ`.
A matrix `g` over `ℍ` corresponds to `toMatC g = g.map E.symm`.

## Results

* `isSL2_col`: for any field and quadratic space, `IsSL2 q g` implies the column conditions
  `a^* c, b^* d ∈ V`. This uses `ClosedUnderConj.star_mul_mem_Vec`.
* `isSL2_toMatC_iff`: `IsSL2 (qH c₁ c₃) (toMatC g)` iff `IsCliffordSL2 g`, the two row conditions
  and the monoid condition on the entries hold. No hypothesis is needed.
* `isCliffordSL2_of_isSL2`: the forward implication.
* `not_isSL2_of_isCliffordSL2`: the converse is **false**, even in Hamilton's quaternions
  `ℍ[ℚ,-1,0,-1]`, where every entry satisfies the monoid condition (`inMon_all`). The
  counterexample is `gEx = (1, -1/2 - k; 1, 1/2 + k)`. It has `Δ = 1`, `a^* c = 1` and
  `b^* d = -5/4`, but `a b^* = -1/2 + k ∉ V`.
* `inMon_all`: if `c₁, c₃ ≠ 0`, `2 ≠ 0` and every nonzero quaternion is a unit, then every
  element of `Clf (qH c₁ c₃)` satisfies `InMon`. This holds for `c₁, c₃ < 0` over an ordered
  field (`isUnit_of_neg`), and so for `ℍ[ℚ]` and `ℍ[ℚ,-1,0,-3]`.
* `isSL2O_toMatC_iff_of_neg` and `glgSL2_toMatC_iff_of_neg` (over `ℚ`, `c₁, c₃ < 0`):
  `toMatC g ∈ SL₂(𝒪)` (in either the `IsSL2O` or the `glgSL2` form) iff
  `IsCliffordSL2 g`, `a b^*, c d^* ∈ V`, and the entries lie in `𝒪`.

## Divergence recorded

`IsCliffordSL2` is strictly weaker than `IsSL2`. Its two vector conditions are the column
conditions, which follow from the row conditions (`isSL2_col`) but do not imply them
(`not_isSL2_of_isCliffordSL2`). The missing monoid condition is automatic in the division
quaternion algebras used (`inMon_all`). The exact extra hypothesis is therefore the pair of
row conditions `a b^* ∈ V`, `c d^* ∈ V`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-12, working for Taylor Dupuy. The statements, the proofs and the
counterexample are AI-generated. The proofs are checked by the Lean kernel. No human has
reviewed this file yet.
-/

namespace CliffAuto.Clifford.SL2QuatBridge

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open scoped Quaternion

/-! ### The column conditions follow from `IsSL2` (any field, any quadratic space) -/

section Columns

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (q : QuadraticForm K W)

/-- `IsSL2` (`eqn:clifford-algebraic`, auto-tex L407–411: monoid entries, `Δ = 1`,
`a b^*, c d^* ∈ V`) implies the column conditions `a^* c ∈ V` and `b^* d ∈ V`. -/
theorem isSL2_col {g : Matrix (Fin 2) (Fin 2) (Clf q)} (hg : IsSL2 q g) :
    transpose q (g 0 0) * g 1 0 ∈ Vec q ∧ transpose q (g 0 1) * g 1 1 ∈ Vec q := by
  obtain ⟨hmon, hdet, htop, hbot⟩ := hg
  have hΔ : g 0 0 * transpose q (g 1 1) - g 0 1 * transpose q (g 1 0) =
      algebraMap K (Clf q) 1 := by
    rw [map_one]; exact hdet
  have h1 := star_mul_mem_Vec (hmon 0 0) (hmon 1 0) htop hbot hΔ one_ne_zero
  have htop' : g 0 1 * transpose q (-(g 0 0)) ∈ Vec q := by
    rw [map_neg, mul_neg]
    refine (Vec q).neg_mem ?_
    have := transpose_mem_Vec q htop
    rwa [transpose_mul, transpose_transpose] at this
  have hbot' : g 1 1 * transpose q (-(g 1 0)) ∈ Vec q := by
    rw [map_neg, mul_neg]
    refine (Vec q).neg_mem ?_
    have := transpose_mem_Vec q hbot
    rwa [transpose_mul, transpose_transpose] at this
  have hΔ' : g 0 1 * transpose q (-(g 1 0)) - (-(g 0 0)) * transpose q (g 1 1) =
      algebraMap K (Clf q) 1 := by
    rw [← hΔ, map_neg, mul_neg, neg_mul]; abel
  have h4 := star_mul_mem_Vec (hmon 0 1) (hmon 1 1) htop' hbot' hΔ' one_ne_zero
  constructor
  · have := transpose_mem_Vec q h1
    rwa [transpose_mul, transpose_transpose] at this
  · have := transpose_mem_Vec q h4
    rwa [transpose_mul, transpose_transpose] at this

end Columns

/-! ### The quaternion model -/

section Model

variable {K : Type*} [Field K] (c₁ c₃ : K)

/-- The quadratic form whose paper Clifford algebra `Clf (qH c₁ c₃)` (Mathlib's
`CliffordAlgebra (-qH)`) has `i₁² = c₁`, `i₂² = c₃`. -/
abbrev qH : QuadraticForm K (K × K) := -(CliffordAlgebraQuaternion.Q c₁ c₃)

/-- The identity is an isometry `-(-Q) ≅ Q`. -/
def negNegIso :
    (-(qH c₁ c₃)).IsometryEquiv (CliffordAlgebraQuaternion.Q c₁ c₃) :=
  { LinearEquiv.refl K (K × K) with map_app' := fun m => by simp }

/-- The algebra isomorphism `Clf (qH c₁ c₃) ≃ ℍ[K,c₁,0,c₃]`, `ι(x,y) ↦ x i + y j`. -/
noncomputable def E : Clf (qH c₁ c₃) ≃ₐ[K] ℍ[K,c₁,0,c₃] :=
  (CliffordAlgebra.equivOfIsometry (negNegIso c₁ c₃)).trans CliffordAlgebraQuaternion.equiv

variable {c₁ c₃}

theorem E_ι (v : K × K) : E c₁ c₃ (clfι (qH c₁ c₃) v) = ⟨0, v.1, v.2, 0⟩ := by
  change CliffordAlgebraQuaternion.toQuaternion
    (CliffordAlgebra.map (negNegIso c₁ c₃).toIsometry (ι _ v)) = _
  rw [CliffordAlgebra.map_apply_ι, CliffordAlgebraQuaternion.toQuaternion_ι]
  rfl

theorem E_algebraMap (r : K) : E c₁ c₃ (algebraMap K _ r) = ⟨r, 0, 0, 0⟩ := by
  rw [AlgEquiv.commutes, QuaternionAlgebra.algebraMap_eq]

/-- `E` takes the paper's transpose `*` (reversion) to `CasesSmall.rev`. -/
theorem E_reverse (x : Clf (qH c₁ c₃)) :
    E c₁ c₃ (reverse x) = CasesSmall.rev (E c₁ c₃ x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [reverse.commutes, E_algebraMap]; ext <;> simp [CasesSmall.rev]
  | ι v =>
      rw [reverse_ι]
      change E c₁ c₃ (clfι (qH c₁ c₃) v) = CasesSmall.rev (E c₁ c₃ (clfι (qH c₁ c₃) v))
      rw [E_ι]; ext <;> simp [CasesSmall.rev]
  | mul x y hx hy =>
      rw [reverse.map_mul, map_mul, map_mul, hx, hy, CasesSmall.rev_mul]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, CasesSmall.rev_add]

/-- The main involution of the quaternion model: `i, j ↦ -i, -j`, `k ↦ k`. -/
def invH (y : ℍ[K,c₁,0,c₃]) : ℍ[K,c₁,0,c₃] := ⟨y.re, -y.imI, -y.imJ, y.imK⟩

theorem invH_mul (x y : ℍ[K,c₁,0,c₃]) : invH (x * y) = invH x * invH y := by
  ext <;> simp [invH] <;> ring

theorem invH_add (x y : ℍ[K,c₁,0,c₃]) : invH (x + y) = invH x + invH y := by
  ext <;> simp [invH] <;> ring

theorem E_involute (x : Clf (qH c₁ c₃)) : E c₁ c₃ (involute x) = invH (E c₁ c₃ x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [involute.commutes, E_algebraMap]; ext <;> simp [invH]
  | ι v =>
      rw [involute_ι, map_neg]
      change -E c₁ c₃ (clfι (qH c₁ c₃) v) = invH (E c₁ c₃ (clfι (qH c₁ c₃) v))
      rw [E_ι]; ext <;> simp [invH]
  | mul x y hx hy =>
      rw [map_mul, map_mul, map_mul, hx, hy, invH_mul]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, invH_add]

/-- `E` takes Clifford conjugation to quaternion conjugation. -/
theorem E_bar (x : Clf (qH c₁ c₃)) : E c₁ c₃ (bar (qH c₁ c₃) x) = star (E c₁ c₃ x) := by
  rw [bar_apply, E_involute, E_reverse]
  ext <;> simp [invH, CasesSmall.rev]

/-- `E` takes `Vec = K + K i₁ + K i₂` to `{imK = 0}`. -/
theorem mem_Vec_iff_imK (x : Clf (qH c₁ c₃)) :
    x ∈ Vec (qH c₁ c₃) ↔ (E c₁ c₃ x).imK = 0 := by
  constructor
  · intro h
    obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (qH c₁ c₃) x).1 h
    rw [map_add, E_algebraMap, E_ι]; simp
  · intro h
    have hx : x = algebraMap K _ (E c₁ c₃ x).re +
        clfι (qH c₁ c₃) ((E c₁ c₃ x).imI, (E c₁ c₃ x).imJ) := by
      apply (E c₁ c₃).injective
      rw [map_add, E_algebraMap, E_ι]
      ext <;> simp [h]
    rw [hx]
    exact (mem_Vec_iff (qH c₁ c₃) _).2 ⟨_, _, rfl⟩

theorem symm_mem_Vec_iff (y : ℍ[K,c₁,0,c₃]) :
    (E c₁ c₃).symm y ∈ Vec (qH c₁ c₃) ↔ CasesSmall.IsVec y := by
  rw [mem_Vec_iff_imK, AlgEquiv.apply_symm_apply]; rfl

/-- The Clifford-side matrix of a quaternion matrix. -/
noncomputable def toMatC (g : Matrix (Fin 2) (Fin 2) ℍ[K,c₁,0,c₃]) :
    Matrix (Fin 2) (Fin 2) (Clf (qH c₁ c₃)) :=
  g.map (E c₁ c₃).symm

@[simp] theorem toMatC_apply (g : Matrix (Fin 2) (Fin 2) ℍ[K,c₁,0,c₃]) (i j : Fin 2) :
    toMatC g i j = (E c₁ c₃).symm (g i j) := rfl

theorem E_symm_mul_transpose (x y : ℍ[K,c₁,0,c₃]) :
    (E c₁ c₃).symm x * transpose (qH c₁ c₃) ((E c₁ c₃).symm y) =
      (E c₁ c₃).symm (x * CasesSmall.rev y) := by
  apply (E c₁ c₃).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, transpose, E_reverse,
    AlgEquiv.apply_symm_apply]

theorem E_symm_transpose_mul (x y : ℍ[K,c₁,0,c₃]) :
    transpose (qH c₁ c₃) ((E c₁ c₃).symm x) * (E c₁ c₃).symm y =
      (E c₁ c₃).symm (CasesSmall.rev x * y) := by
  apply (E c₁ c₃).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, transpose, E_reverse,
    AlgEquiv.apply_symm_apply]

theorem pseudodet_toMatC (g : Matrix (Fin 2) (Fin 2) ℍ[K,c₁,0,c₃]) :
    pseudodet (qH c₁ c₃) (toMatC g) = (E c₁ c₃).symm (CasesSmall.delta g) := by
  rw [pseudodet, toMatC_apply, toMatC_apply, toMatC_apply, toMatC_apply,
    E_symm_mul_transpose, E_symm_mul_transpose, ← map_sub]
  rfl

theorem pseudodet_toMatC_eq_one_iff (g : Matrix (Fin 2) (Fin 2) ℍ[K,c₁,0,c₃]) :
    pseudodet (qH c₁ c₃) (toMatC g) = 1 ↔ CasesSmall.delta g = 1 := by
  rw [pseudodet_toMatC]
  constructor
  · intro h; have := congrArg (E c₁ c₃) h; rwa [AlgEquiv.apply_symm_apply, map_one] at this
  · intro h; rw [h, map_one]

end Model

/-! ### `IsSL2` versus `IsCliffordSL2` -/

section Compare

variable {K : Type*} [Field K] {c₁ c₃ : K}

/-- **Exact comparison** (no hypotheses): `IsSL2` of `eqn:clifford-algebraic`
(auto-tex L407–411) on `toMatC g` is `IsCliffordSL2 g` together with the two **row**
conditions `a b^*, c d^* ∈ V` and the Clifford-monoid condition on the entries. -/
theorem isSL2_toMatC_iff (g : Matrix (Fin 2) (Fin 2) ℍ[K,c₁,0,c₃]) :
    IsSL2 (qH c₁ c₃) (toMatC g) ↔
      CasesSmall.IsCliffordSL2 g ∧ CasesSmall.IsVec (g 0 0 * CasesSmall.rev (g 0 1)) ∧
        CasesSmall.IsVec (g 1 0 * CasesSmall.rev (g 1 1)) ∧
        ∀ i j, InMon (qH c₁ c₃) ((E c₁ c₃).symm (g i j)) := by
  constructor
  · intro hg
    obtain ⟨hcol1, hcol2⟩ := isSL2_col (qH c₁ c₃) hg
    obtain ⟨hmon, hdet, htop, hbot⟩ := hg
    simp only [toMatC_apply, E_symm_mul_transpose, E_symm_transpose_mul,
      symm_mem_Vec_iff] at hcol1 hcol2 htop hbot
    exact ⟨⟨(pseudodet_toMatC_eq_one_iff g).1 hdet, hcol1, hcol2⟩, htop, hbot, hmon⟩
  · rintro ⟨hC, htop, hbot, hmon⟩
    refine ⟨hmon, (pseudodet_toMatC_eq_one_iff g).2 hC.delta_eq, ?_, ?_⟩
    · rw [toMatC_apply, toMatC_apply, E_symm_mul_transpose, symm_mem_Vec_iff]; exact htop
    · rw [toMatC_apply, toMatC_apply, E_symm_mul_transpose, symm_mem_Vec_iff]; exact hbot

/-- The forward implication: `IsSL2` gives `IsCliffordSL2`. -/
theorem isCliffordSL2_of_isSL2 {g : Matrix (Fin 2) (Fin 2) ℍ[K,c₁,0,c₃]}
    (hg : IsSL2 (qH c₁ c₃) (toMatC g)) : CasesSmall.IsCliffordSL2 g :=
  ((isSL2_toMatC_iff g).1 hg).1

end Compare

/-! ### The monoid condition is automatic for division quaternion algebras -/

section Monoid

variable {K : Type*} [Field K] {c₁ c₃ : K}

theorem qH_nondegenerate (h2 : (2 : K) ≠ 0) (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (qH c₁ c₃).Nondegenerate := by
  let _ := invertibleOfNonzero h2
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro m hm
  obtain ⟨h0, hn⟩ := QuadraticMap.mem_radical_iff'.mp hm
  have e1 := hn (1, 0)
  have e2 := hn (0, 1)
  simp only [_root_.neg_apply, CliffordAlgebraQuaternion.Q_apply, Prod.fst_add,
    Prod.snd_add, neg_inj] at h0 e1 e2
  have hm1 : m.1 = 0 := by
    have : (2 * c₁) * m.1 = 0 := by linear_combination e1 + h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero h2 hc₁)
    · exact h
  have hm2 : m.2 = 0 := by
    have : (2 * c₃) * m.2 = 0 := by linear_combination e2 + h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero h2 hc₃)
    · exact h
  rw [Submodule.mem_bot]
  exact Prod.ext hm1 hm2

/-- In the quaternion model every element is in the norm/adjoint-preservation Clifford
monoid (`defn:CliffordGroup`, auto-tex L1300). -/
theorem mem_cliffordMonoid (x : Clf (qH c₁ c₃)) : x ∈ cliffordMonoid (qH c₁ c₃) := by
  refine ⟨⟨(E c₁ c₃ x * star (E c₁ c₃ x)).re, ?_⟩, fun v hv => ?_⟩
  · apply (E c₁ c₃).injective
    rw [nrd, map_mul, E_bar, E_algebraMap, QuaternionAlgebra.mul_star_eq_coe]
    rfl
  · rw [mem_Vec_iff_imK] at hv ⊢
    rw [map_mul, map_mul, transpose, E_reverse]
    generalize E c₁ c₃ x = y
    generalize E c₁ c₃ v = w at hv ⊢
    obtain ⟨a, b, c, d⟩ := y
    obtain ⟨r, s, t, u⟩ := w
    simp only at hv
    subst hv
    simp [CasesSmall.rev]
    ring

/-- If every nonzero quaternion is a unit (a division quaternion algebra) and the form is
nondegenerate, then every element of `Clf (qH c₁ c₃)` lies in the generator monoid
`C^× ∪ {0}` of auto-tex L404. -/
theorem inMon_all (h2 : (2 : K) ≠ 0) (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hdiv : ∀ y : ℍ[K,c₁,0,c₃], y ≠ 0 → IsUnit y) (x : Clf (qH c₁ c₃)) :
    InMon (qH c₁ c₃) x := by
  rw [InMonBridge.inMon_iff_zero_or_cliffordGroup (qH c₁ c₃) h2 (qH_nondegenerate h2 hc₁ hc₃)]
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  refine ⟨mem_cliffordMonoid x, ?_⟩
  have hE : E c₁ c₃ x ≠ 0 := by
    intro h; apply hx; apply (E c₁ c₃).injective; rw [h, map_zero]
  have hu := (hdiv _ hE).map (E c₁ c₃).symm
  rw [AlgEquiv.symm_apply_apply] at hu
  exact hu

/-- Over an ordered field with `c₁, c₃ < 0`, every nonzero quaternion is a unit. -/
theorem isUnit_of_neg [LinearOrder K] [IsStrictOrderedRing K] (h1 : c₁ < 0) (h3 : c₃ < 0)
    (y : ℍ[K,c₁,0,c₃]) (hy : y ≠ 0) : IsUnit y := by
  set n : K := (y * star y).re with hn_def
  have hn : n = y.re ^ 2 + (-c₁) * y.imI ^ 2 + (-c₃) * y.imJ ^ 2 +
      (c₁ * c₃) * y.imK ^ 2 := by
    rw [hn_def]; simp; ring
  have hc13 : 0 < c₁ * c₃ := mul_pos_of_neg_of_neg h1 h3
  have hn0 : n ≠ 0 := by
    intro h0
    have t0 := sq_nonneg y.re
    have t1 := mul_nonneg (neg_nonneg.2 h1.le) (sq_nonneg y.imI)
    have t2 := mul_nonneg (neg_nonneg.2 h3.le) (sq_nonneg y.imJ)
    have t3 := mul_nonneg hc13.le (sq_nonneg y.imK)
    have e0 : y.re ^ 2 = 0 := by linarith
    have e1 : (-c₁) * y.imI ^ 2 = 0 := by linarith
    have e2 : (-c₃) * y.imJ ^ 2 = 0 := by linarith
    have e3 : (c₁ * c₃) * y.imK ^ 2 = 0 := by linarith
    apply hy
    ext
    · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 e0
    · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        ((mul_eq_zero.1 e1).resolve_left (neg_ne_zero.2 h1.ne))
    · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        ((mul_eq_zero.1 e2).resolve_left (neg_ne_zero.2 h3.ne))
    · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        ((mul_eq_zero.1 e3).resolve_left hc13.ne')
  have hn' : (star y * y).re = n := by rw [hn_def]; simp
  refine ⟨⟨y, n⁻¹ • star y, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, QuaternionAlgebra.mul_star_eq_coe, ← hn_def]
    ext <;> simp [hn0]
  · rw [smul_mul_assoc, QuaternionAlgebra.star_mul_eq_coe, hn']
    ext <;> simp [hn0]

end Monoid

/-! ### The counterexample in Hamilton's quaternions -/

section Counterexample

/-- `gEx = (1, -1/2 - k; 1, 1/2 + k)` in `ℍ[ℚ] = ℍ[ℚ,-1,0,-1]`. -/
def gEx : Matrix (Fin 2) (Fin 2) ℍ[ℚ,-1,0,-1] :=
  !![⟨1, 0, 0, 0⟩, ⟨-1/2, 0, 0, -1⟩; ⟨1, 0, 0, 0⟩, ⟨1/2, 0, 0, 1⟩]

theorem gEx_isCliffordSL2 : CasesSmall.IsCliffordSL2 gEx := by
  constructor <;> quat_mat [gEx]

theorem gEx_not_row : ¬ CasesSmall.IsVec (gEx 0 0 * CasesSmall.rev (gEx 0 1)) := by
  quat_mat [gEx]

/-- **The converse fails.** `gEx` satisfies `IsCliffordSL2` (`Δ = 1`, `a^* c = 1`,
`b^* d = -5/4`), and all its entries are in the Clifford monoid, but `toMatC gEx` is not in
`SL₂` of `eqn:clifford-algebraic`, because `a b^* = -1/2 + k ∉ V`. -/
theorem not_isSL2_of_isCliffordSL2 :
    CasesSmall.IsCliffordSL2 gEx ∧
      (∀ i j, InMon (qH (-1 : ℚ) (-1)) ((E (-1 : ℚ) (-1)).symm (gEx i j))) ∧
      ¬ IsSL2 (qH (-1 : ℚ) (-1)) (toMatC gEx) := by
  refine ⟨gEx_isCliffordSL2, fun i j => inMon_all two_ne_zero (by norm_num) (by norm_num)
    (isUnit_of_neg (by norm_num) (by norm_num)) _, fun h => gEx_not_row ?_⟩
  exact ((isSL2_toMatC_iff gEx).1 h).2.1

end Counterexample

/-! ### `SL₂(𝒪)` in the `IsSL2O` and `glgSL2` forms, over `ℚ` with `c₁, c₃ < 0` -/

section Rational

variable {c₁ c₃ : ℚ}

theorem qH_pos (h1 : c₁ < 0) (h3 : c₃ < 0) (w : ℚ × ℚ) (hw : w ≠ 0) : 0 < qH c₁ c₃ w := by
  simp only [_root_.neg_apply, CliffordAlgebraQuaternion.Q_apply]
  rcases w with ⟨x, y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; simp only [not_or, not_not] at h; exact hw (by rw [h.1, h.2]; rfl)
  rcases hxy with hx | hy
  · have := mul_pos (neg_pos.2 h1) (mul_self_pos.2 hx)
    nlinarith [mul_self_nonneg y]
  · have := mul_pos (neg_pos.2 h3) (mul_self_pos.2 hy)
    nlinarith [mul_self_nonneg x]

theorem exists_rho (h1 : c₁ < 0) (h3 : c₃ < 0) :
    ∃ ρ : Clf (qH c₁ c₃) →ₗ[ℚ] ℚ, ρ 1 = 1 ∧
      CliffAuto.Orders.IsStronglyAnisotropic (qH c₁ c₃) ρ := by
  obtain ⟨b, hb, hbpos⟩ :=
    CliffAuto.Orders.CoveringRadius.exists_pos_orthoBasis (qH_pos h1 h3)
  refine ⟨rho (qH c₁ c₃) b, ?_, BigForm.item2 hb hbpos⟩
  simpa using rho_algebraMap (q := qH c₁ c₃) (b := b) 1

theorem inMon_all_of_neg (h1 : c₁ < 0) (h3 : c₃ < 0) (x : Clf (qH c₁ c₃)) :
    InMon (qH c₁ c₃) x :=
  inMon_all two_ne_zero h1.ne h3.ne (isUnit_of_neg h1 h3) x

/-- `SL₂(𝒪) = SL₂(C) ∩ M₂(𝒪)` of `def:clifford-bianchi-groups` (auto-tex L462), in the
`IsSL2O` form, against `IsCliffordSL2`: the exact extra hypothesis is the pair of row
conditions. -/
theorem isSL2O_toMatC_iff_of_neg (h1 : c₁ < 0) (h3 : c₃ < 0) {O : Subring (Clf (qH c₁ c₃))}
    (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ,c₁,0,c₃]) :
    IsSL2O (qH c₁ c₃) O (toMatC g) ↔
      CasesSmall.IsCliffordSL2 g ∧ CasesSmall.IsVec (g 0 0 * CasesSmall.rev (g 0 1)) ∧
        CasesSmall.IsVec (g 1 0 * CasesSmall.rev (g 1 1)) ∧
        ∀ i j, (E c₁ c₃).symm (g i j) ∈ O := by
  unfold IsSL2O
  rw [isSL2_toMatC_iff]
  simp only [toMatC_apply]
  constructor
  · rintro ⟨⟨hC, ht, hb, -⟩, hO⟩; exact ⟨hC, ht, hb, hO⟩
  · rintro ⟨hC, ht, hb, hO⟩
    exact ⟨⟨hC, ht, hb, fun i j => inMon_all_of_neg h1 h3 _⟩, hO⟩

/-- The same comparison with the long `def:gl2` form `glgSL2` (auto-tex L1636), through
`SL2GLGroupBridge.isSL2O_iff_glgSL2`. -/
theorem glgSL2_toMatC_iff_of_neg (h1 : c₁ < 0) (h3 : c₃ < 0) {O : Subring (Clf (qH c₁ c₃))}
    (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ,c₁,0,c₃]) :
    (toMatC g ∈ glgSL2 (qH c₁ c₃) ∧ ∀ i j, toMatC g i j ∈ O) ↔
      CasesSmall.IsCliffordSL2 g ∧ CasesSmall.IsVec (g 0 0 * CasesSmall.rev (g 0 1)) ∧
        CasesSmall.IsVec (g 1 0 * CasesSmall.rev (g 1 1)) ∧
        ∀ i j, (E c₁ c₃).symm (g i j) ∈ O := by
  obtain ⟨ρ, hρ, hstrong⟩ := exists_rho h1 h3
  have : Module.Finite ℚ (Clf (qH c₁ c₃)) :=
    glg_cliffordAlgebra_finite (Qm := -(qH c₁ c₃))
  rw [← SL2GLGroupBridge.isSL2O_iff_glgSL2 (qH c₁ c₃) two_ne_zero
    (qH_nondegenerate two_ne_zero h1.ne h3.ne) ρ hρ hstrong]
  exact isSL2O_toMatC_iff_of_neg h1 h3 g

/-- Hamilton's quaternions `ℍ[ℚ]` (`Hamilton.lean`). -/
theorem glgSL2_toMatC_iff_hamilton {O : Subring (Clf (qH (-1 : ℚ) (-1)))}
    (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ,-1,0,-1]) :
    (toMatC g ∈ glgSL2 (qH (-1 : ℚ) (-1)) ∧ ∀ i j, toMatC g i j ∈ O) ↔
      CasesSmall.IsCliffordSL2 g ∧ CasesSmall.IsVec (g 0 0 * CasesSmall.rev (g 0 1)) ∧
        CasesSmall.IsVec (g 1 0 * CasesSmall.rev (g 1 1)) ∧
        ∀ i j, (E (-1 : ℚ) (-1)).symm (g i j) ∈ O :=
  glgSL2_toMatC_iff_of_neg (by norm_num) (by norm_num) g

/-- `(-1,-3/ℚ)` (`Quat13.lean`). -/
theorem glgSL2_toMatC_iff_quat13 {O : Subring (Clf (qH (-1 : ℚ) (-3)))}
    (g : Matrix (Fin 2) (Fin 2) ℍ[ℚ,-1,0,-3]) :
    (toMatC g ∈ glgSL2 (qH (-1 : ℚ) (-3)) ∧ ∀ i j, toMatC g i j ∈ O) ↔
      CasesSmall.IsCliffordSL2 g ∧ CasesSmall.IsVec (g 0 0 * CasesSmall.rev (g 0 1)) ∧
        CasesSmall.IsVec (g 1 0 * CasesSmall.rev (g 1 1)) ∧
        ∀ i j, (E (-1 : ℚ) (-3)).symm (g i j) ∈ O :=
  glgSL2_toMatC_iff_of_neg (by norm_num) (by norm_num) g

end Rational

end CliffAuto.Clifford.SL2QuatBridge

/-!
## Part 2: the blade-model `SL₂(L)` of `CasesLarge/C111`

Consistency bridge (NIGHT-QUEUE item 2), not a new manuscript claim. The target is
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`: `eqn:clifford-algebraic`
(L407–411), `def:clifford-bianchi-groups` (L462), `def:gl2` (L1636) and the description of `𝒪₄`
(`sec:maximal-c4`, L6805–6816).

`CliffCases.C111.SL2 L` (in `CasesLarge/C111.lean`) is the `SL₂` used for `(-1,-1,-1 / ℚ)` in the
structure-constant blade model `A = CliffCases.Cl 3 (fun _ => -1)`. Its conditions are: entries
in an additive subgroup `L`, entries "Clifford or zero" (`x x̄` a nonzero scalar and
`v ↦ x v x^*` preserving `V`), `Δ = a d^* - b c^* = 1`, and all four vector conditions
`a b^*, c d^*, a^* c, b^* d ∈ V`.

`C111.lean` contains `sorry`s, so this file does not import it. It restates `C111.SL2` and
`C111.IsCliffordOrZero` verbatim as `SL2B` and `IsCliffordOrZeroB`. The companion file
`CliffAuto/Clifford/SL2ModelBridgeC111.lean` imports `C111` and proves `C111.SL2 = SL2B` by `rfl`.

## Route

`O4Euclidean.Φ : Clf(ℚ³, x₁²+x₂²+x₃²) ≃ₐ[ℚ] A` (`ι(w) ↦ w₀ i₁ + w₁ i₂ + w₂ i₃`) intertwines
reversion and Clifford conjugation (`Φ_reverse`, `Φ_bar`). This file adds:

* `isVec_iff : Cl.IsVec (Φ x) ↔ x ∈ Vec (sumSq 3)`;
* `isCliffordOrZero_iff : IsCliffordOrZeroB (Φ x) ↔ InMon (sumSq 3) x`. This goes through
  `InMonBridge.inMon_iff_cliffordMonoid_of_strong`, with strong anisotropy of the positive
  definite form `sumSq 3` (`BigForm.item2`) and its nondegeneracy;
* `mem_SL2B_iff`: for a subring `O` of `Clf (sumSq 3)` and an additive subgroup `L` of `A` with
  `x ∈ O ↔ Φ x ∈ L`, `M ∈ SL2B L ↔ IsSL2O (sumSq 3) O (toMat M)`. Here `toMat` applies `Φ⁻¹`
  entrywise. The column conditions of `SL2B` are redundant (`CliffAuto.Clifford.SL2QuatBridge.isSL2_col`);
* `mem_SL2B_iff_glgSL2`: the same with `glgSL2` (`def:gl2`), through
  `SL2GLGroupBridge.isSL2O_iff_glgSL2`;
* `mem_SL2B_O4L_iff`, `mem_SL2B_O4L_iff_glgSL2`: the case `L = 𝒪₄` (`O4Euclidean.O4L`) and
  `O = O4Euclidean.O4`, using `O4Euclidean.mem_O4_iff`.

No extra hypothesis is needed: the encodings agree exactly. `O50Bridge.Θ` (the four-generator
model) and `OneBubbleO3.phi` (the real quaternion model) are not needed for this bridge.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code) on 2026-11-12, working for Taylor Dupuy. The statements and proofs are
AI-generated and checked by the Lean kernel. No human has reviewed this file yet.
-/

namespace CliffAuto.Clifford.SL2BladeBridge

open CliffCases CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders.ClosedUnderConj
open CliffAuto.Orders.EuclideanOrders
open CliffAuto.CasesO4.O4Euclidean

/-- The form `x₁² + x₂² + x₃²` on `ℚ³`. -/
local notation "q3" => CliffAuto.Orders.EuclideanOrders.sumSq 3

/-! ### Verbatim copies of the `C111` definitions -/

/-- Verbatim copy of `CliffCases.C111.IsCliffordOrZero`: a Clifford-monoid element (or `0`):
`x x̄` is a nonzero scalar and `π_x` preserves Clifford vectors. -/
def IsCliffordOrZeroB (x : A) : Prop :=
  x = 0 ∨ ((∃ q : ℚ, q ≠ 0 ∧ x * Cl.conj x = q • (1 : A)) ∧
    ∀ v : A, Cl.IsVec v → Cl.IsVec (x * v * Cl.rev x))

/-- Verbatim copy of `CliffCases.C111.SL2`. -/
def SL2B (L : AddSubgroup A) : Set (M2 3 G) :=
  {M | M.a ∈ L ∧ M.b ∈ L ∧ M.c ∈ L ∧ M.d ∈ L ∧
    IsCliffordOrZeroB M.a ∧ IsCliffordOrZeroB M.b ∧ IsCliffordOrZeroB M.c ∧
    IsCliffordOrZeroB M.d ∧
    M2.pdet M = 1 ∧ Cl.IsVec (M.a * Cl.rev M.b) ∧ Cl.IsVec (M.c * Cl.rev M.d) ∧
    Cl.IsVec (Cl.rev M.a * M.c) ∧ Cl.IsVec (Cl.rev M.b * M.d)}

/-! ### Clifford vectors -/

theorem one_apply' (k : Fin (2 ^ 3)) : (1 : A) k = if k.val = 0 then 1 else 0 := rfl

theorem Φ_vec (r : ℚ) (w : Fin 3 → ℚ) :
    Φ (algebraMap ℚ K r + clfι (q3) w) =
      r • (1 : A) + (w 0 • Cl.blade 1 + w 1 • Cl.blade 2 + w 2 • Cl.blade 4) := by
  obtain ⟨-, h1, h2, -, h4, -⟩ := blades
  rw [h1, h2, h4, map_add, AlgEquiv.commutes, algebraMap_A, Φ_apply, Φh_ι]; rfl

/-- `Φ` matches the Clifford vectors: `Vec(K)` corresponds to the blade-model `Cl.IsVec`. -/
theorem isVec_iff (x : K) : Cl.IsVec (Φ x) ↔ x ∈ Vec (q3) := by
  constructor
  · intro hy
    set y := Φ x with hy_def
    have hx : x = algebraMap ℚ K (y 0) + clfι (q3) ![y 1, y 2, y 4] := by
      apply Φ.injective
      rw [Φ_vec, ← hy_def]
      funext k
      fin_cases k <;> simp [one_apply', Cl.blade] <;> (apply hy; decide)
    rw [hx]
    exact (mem_Vec_iff (q3) _).2 ⟨_, _, rfl⟩
  · intro hx
    obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (q3) x).1 hx
    rw [Φ_vec]
    intro k hk
    fin_cases k <;> first
      | exact absurd hk (by decide)
      | simp [one_apply', Cl.blade]

theorem symm_isVec_iff (y : A) : Φ.symm y ∈ Vec (q3) ↔ Cl.IsVec y := by
  rw [← isVec_iff, AlgEquiv.apply_symm_apply]

theorem symm_mul_transpose (x y : A) :
    Φ.symm x * transpose (q3) (Φ.symm y) = Φ.symm (x * Cl.rev y) := by
  apply Φ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, transpose, Φ_reverse,
    AlgEquiv.apply_symm_apply]

theorem symm_transpose_mul (x y : A) :
    transpose (q3) (Φ.symm x) * Φ.symm y = Φ.symm (Cl.rev x * y) := by
  apply Φ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, transpose, Φ_reverse,
    AlgEquiv.apply_symm_apply]

/-! ### The form `x₁² + x₂² + x₃²` -/

theorem sumSq3_nondegenerate : (q3).Nondegenerate := by
  let _ := invertibleOfNonzero (two_ne_zero : (2 : ℚ) ≠ 0)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro m hm
  have h0 := (QuadraticMap.mem_radical_iff'.mp hm).1
  rw [Submodule.mem_bot]
  by_contra hne
  exact (CliffAuto.Orders.EuclideanOrders.sumSq_pos m hne).ne' h0

theorem exists_rho3 :
    ∃ ρ : K →ₗ[ℚ] ℚ, ρ 1 = 1 ∧ CliffAuto.Orders.IsStronglyAnisotropic (q3) ρ := by
  obtain ⟨b, hb, hbpos⟩ :=
    CliffAuto.Orders.CoveringRadius.exists_pos_orthoBasis (q := q3) (CliffAuto.Orders.EuclideanOrders.sumSq_pos (k := 3))
  refine ⟨rho (q3) b, ?_, BigForm.item2 hb hbpos⟩
  simpa using rho_algebraMap (q := q3) (b := b) 1

/-! ### The Clifford monoid -/

/-- `C111`'s "Clifford or zero" is the generator monoid `C^× ∪ {0}` of auto-tex L404. -/
theorem isCliffordOrZero_iff (x : K) : IsCliffordOrZeroB (Φ x) ↔ InMon (q3) x := by
  obtain ⟨ρ, hρ, hstrong⟩ := exists_rho3
  rw [InMonBridge.inMon_iff_cliffordMonoid_of_strong (q3) two_ne_zero
    sumSq3_nondegenerate ρ hρ hstrong]
  constructor
  · rintro (h0 | ⟨⟨r, -, hr⟩, hv⟩)
    · have : x = 0 := Φ.injective (by rw [h0, map_zero])
      rw [this]; exact gl2s_zero_mem_mon (q3)
    · refine ⟨⟨r, ?_⟩, fun v hv' => ?_⟩
      · apply Φ.injective
        rw [nrd, map_mul, Φ_bar, hr, AlgEquiv.commutes, algebraMap_A]
      · rw [← isVec_iff] at hv' ⊢
        rw [map_mul, map_mul, transpose, Φ_reverse]
        exact hv _ hv'
  · intro hx
    by_cases h0 : x = 0
    · left; rw [h0, map_zero]
    right
    have hu := isUnit_of_mem_cliffordMonoid (q3) ρ hρ hstrong hx h0
    obtain ⟨⟨r, hr⟩, hv⟩ := hx
    refine ⟨⟨r, ?_, ?_⟩, fun v hv' => ?_⟩
    · rintro rfl
      apply h0
      have hb : bar (q3) x = 0 := by
        rw [nrd, map_zero] at hr
        exact hu.mul_right_eq_zero.1 hr
      rw [← bar_bar (q3) x, hb, map_zero]
    · have := congrArg Φ hr
      rwa [nrd, map_mul, Φ_bar, AlgEquiv.commutes, algebraMap_A] at this
    · have hv'' : Φ.symm v ∈ Vec (q3) := (symm_isVec_iff v).2 hv'
      have := hv _ hv''
      rwa [← isVec_iff, map_mul, map_mul, AlgEquiv.apply_symm_apply, transpose,
        Φ_reverse] at this

/-! ### The matrix bridge -/

/-- `Φ⁻¹` applied entrywise: the Clifford-side matrix of a blade-model matrix. -/
noncomputable def toMat (M : M2 3 G) : Matrix (Fin 2) (Fin 2) K :=
  !![Φ.symm M.a, Φ.symm M.b; Φ.symm M.c, Φ.symm M.d]

theorem pseudodet_toMat (M : M2 3 G) :
    pseudodet (q3) (toMat M) = Φ.symm (M2.pdet M) := by
  change Φ.symm M.a * transpose (q3) (Φ.symm M.d) -
      Φ.symm M.b * transpose (q3) (Φ.symm M.c) = _
  rw [symm_mul_transpose, symm_mul_transpose, ← map_sub]
  rfl

theorem pdet_eq_one_iff (M : M2 3 G) :
    M2.pdet M = 1 ↔ pseudodet (q3) (toMat M) = 1 := by
  rw [pseudodet_toMat]
  constructor
  · intro h; rw [h, map_one]
  · intro h; have := congrArg Φ h; rwa [AlgEquiv.apply_symm_apply, map_one] at this

/-- **Bridge.** For a subring `O` of `Clf(ℚ³, x₁²+x₂²+x₃²)` and an additive subgroup `L` of the
blade model matched by `Φ`, the blade-model `SL₂(L)` of `C111` (verbatim copy `SL2B`) is
`SL₂(𝒪) = SL₂(C) ∩ M₂(𝒪)` of `def:clifford-bianchi-groups` (auto-tex L462) in the `IsSL2O`
form. No hypothesis is added. -/
theorem mem_SL2B_iff {L : AddSubgroup A} {O : Subring K} (hOL : ∀ x, x ∈ O ↔ Φ x ∈ L)
    (M : M2 3 G) : M ∈ SL2B L ↔ IsSL2O (q3) O (toMat M) := by
  have hL : ∀ y, y ∈ L ↔ Φ.symm y ∈ O := fun y => by rw [hOL, AlgEquiv.apply_symm_apply]
  have hmon : ∀ y : A, IsCliffordOrZeroB y ↔ InMon (q3) (Φ.symm y) := fun y => by
    rw [← isCliffordOrZero_iff, AlgEquiv.apply_symm_apply]
  have hvec : ∀ x y : A, Cl.IsVec (x * Cl.rev y) ↔
      Φ.symm x * transpose (q3) (Φ.symm y) ∈ Vec (q3) := fun x y => by
    rw [symm_mul_transpose, symm_isVec_iff]
  have hvec' : ∀ x y : A, Cl.IsVec (Cl.rev x * y) ↔
      transpose (q3) (Φ.symm x) * Φ.symm y ∈ Vec (q3) := fun x y => by
    rw [symm_transpose_mul, symm_isVec_iff]
  constructor
  · rintro ⟨ha, hb, hc, hd, ma, mb, mc, md, hdet, h1, h2, -, -⟩
    refine ⟨⟨fun i j => ?_, (pdet_eq_one_iff M).1 hdet, (hvec _ _).1 h1, (hvec _ _).1 h2⟩,
      fun i j => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hmon _).1 ma
      · exact (hmon _).1 mb
      · exact (hmon _).1 mc
      · exact (hmon _).1 md
    · fin_cases i <;> fin_cases j
      · exact (hL _).1 ha
      · exact (hL _).1 hb
      · exact (hL _).1 hc
      · exact (hL _).1 hd
  · rintro ⟨hS, hO⟩
    have hcol := CliffAuto.Clifford.SL2QuatBridge.isSL2_col (q3) hS
    obtain ⟨hm, hdet, ht, hb⟩ := hS
    exact ⟨(hL _).2 (hO 0 0), (hL _).2 (hO 0 1), (hL _).2 (hO 1 0), (hL _).2 (hO 1 1),
      (hmon _).2 (hm 0 0), (hmon _).2 (hm 0 1), (hmon _).2 (hm 1 0), (hmon _).2 (hm 1 1),
      (pdet_eq_one_iff M).2 hdet, (hvec _ _).2 ht, (hvec _ _).2 hb, (hvec' _ _).2 hcol.1,
      (hvec' _ _).2 hcol.2⟩

/-- The same bridge to the long `def:gl2` form `glgSL2` (auto-tex L1636). -/
theorem mem_SL2B_iff_glgSL2 {L : AddSubgroup A} {O : Subring K} (hOL : ∀ x, x ∈ O ↔ Φ x ∈ L)
    (M : M2 3 G) :
    M ∈ SL2B L ↔ toMat M ∈ glgSL2 (q3) ∧ ∀ i j, toMat M i j ∈ O := by
  obtain ⟨ρ, hρ, hstrong⟩ := exists_rho3
  exact (mem_SL2B_iff hOL M).trans
    (SL2GLGroupBridge.isSL2O_iff_glgSL2 (q3) two_ne_zero sumSq3_nondegenerate ρ hρ
      hstrong)

/-- `SL₂(𝒪₄)` of `C111` (blade model, `L = 𝒪₄`) is `SL₂(𝒪₄)` of
`def:clifford-bianchi-groups` for the subring `O4Euclidean.O4 ⊂ Clf(ℚ³, x₁²+x₂²+x₃²)`. -/
theorem mem_SL2B_O4L_iff (M : M2 3 G) : M ∈ SL2B O4L ↔ IsSL2O (q3) O4 (toMat M) :=
  mem_SL2B_iff mem_O4_iff M

theorem mem_SL2B_O4L_iff_glgSL2 (M : M2 3 G) :
    M ∈ SL2B O4L ↔ toMat M ∈ glgSL2 (q3) ∧ ∀ i j, toMat M i j ∈ O4 :=
  mem_SL2B_iff_glgSL2 mem_O4_iff M

end CliffAuto.Clifford.SL2BladeBridge
