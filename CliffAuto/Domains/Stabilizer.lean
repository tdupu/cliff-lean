import CliffAuto.Cusps.Completable

/-!
# `lem:stabilizer-of-infinity`: the stabilizer of `∞` in `SL_2(O)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`lem:stabilizer-of-infinity` (L4617-4639), with the definition of `O^×` (L4610-4612) and the
standing hypothesis of the subsection (L4600-4603) that `O` is `*`-stable, `O^* = O`.

Main declarations: `mem_stab_iff` (the factorization `g = τ_s σ_t` of the printed proof),
`lem_stabilizer_of_infinity` (generation and `SL_2(O)_∞ ≅ Vec(O) ⋊ O^×`).

## Conventions

* `SL_2(O)` is `InSL2 q O` (`CliffAuto.Clifford.JustNeedTwo`), the paper's
  `SL_2(ℂ_n) ∩ M_2(O)` (L464) through `eqn:simple-defn`.
* The stabilizer of `∞` is taken for the Möbius action `moeb` of `CliffAuto.Cusps.Completable`:
  `g ∞ = ∞`. To have a group, it is a subgroup `stabInf` of the units of `M_2(Clf q)`; every
  element of `SL_2(O)` fixing `∞` is such a unit (`mem_stab_iff` writes it as `τ_s σ_t`).
* `O^× = U(O) ∩ ℂ_n^×` is `cliffordUnits`: units `u` of `Clf q` with `u, u⁻¹ ∈ O` and `u` in
  the Clifford group.
* `σ_t = diag(t, t^{*-1})` is written with `t^{*-1} = (t⁻¹)^*`.
* The semidirect product is Mathlib's `N ⋊[φ] G` with `N = Vec(O)` (written
  multiplicatively) and `O^×` acting by `s ↦ t s t^*` (`conjVec`), the action the paper uses in
  the proof of `thm:bubble-domain` (L5132). The isomorphism sends `(s, t)` to `τ_s σ_t`.

## Divergences

* Generality: `Clf q` for any quadratic space over a field `F` with `Clf q` nontrivial and
  finite-dimensional, `O` any `*`-stable subring. The paper's `O` is a Clifford-stable order in
  `ℂ_n`; only `*`-stability is used, as the subsection says (L4600-4603).
* Finite-dimensionality is used where the paper says `d^* = a^{-1}`: from `a d^* = 1` one gets
  `d^* a = 1`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-10, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; the fidelity
of the statement to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Domains

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Cusps

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
variable (q : QuadraticForm F W)

local notation "M₂" => Matrix (Fin 2) (Fin 2) (Clf q)

/-- `Vec(O) = O ∩ Vec`. -/
def vecO (O : Subring (Clf q)) : AddSubgroup (Clf q) :=
  (Vec q).toAddSubgroup ⊓ O.toAddSubgroup

theorem mem_vecO {O : Subring (Clf q)} {s : Clf q} : s ∈ vecO q O ↔ s ∈ Vec q ∧ s ∈ O :=
  Iff.rfl

/-- `τ_s = (1 s; 0 1)`. -/
def tau (s : Clf q) : M₂ := !![1, s; 0, 1]

/-- `σ_t = (t 0; 0 t^{*-1})`, with `t^{*-1} = (t⁻¹)^*`. -/
def sigma (t : (Clf q)ˣ) : M₂ := !![(t : Clf q), 0; 0, transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q)]

theorem tau_mul_tau (s s' : Clf q) : tau q s * tau q s' = tau q (s + s') := by
  simp [tau, add_comm]

theorem tau_zero : tau q 0 = 1 := by
  simp [tau, Matrix.one_fin_two]

theorem transpose_inv_mul (t : (Clf q)ˣ) :
    transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q) * transpose q (t : Clf q) = 1 := by
  rw [← transpose_mul, Units.mul_inv, transpose_one]

theorem transpose_mul_inv (t : (Clf q)ˣ) :
    transpose q (t : Clf q) * transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q) = 1 := by
  rw [← transpose_mul, Units.inv_mul, transpose_one]

theorem sigma_mul_sigma (t t' : (Clf q)ˣ) : sigma q t * sigma q t' = sigma q (t * t') := by
  simp [sigma, mul_inv_rev]

theorem sigma_one : sigma q 1 = 1 := by
  simp [sigma, Matrix.one_fin_two]

theorem tau_mul_sigma (s : Clf q) (t : (Clf q)ˣ) :
    tau q s * sigma q t = !![(t : Clf q), s * transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q);
      0, transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q)] := by
  simp [tau, sigma]

theorem sigma_tau_sigma_inv (s : Clf q) (t : (Clf q)ˣ) :
    sigma q t * tau q s * sigma q t⁻¹ = tau q ((t : Clf q) * s * transpose q (t : Clf q)) := by
  simp [tau, sigma, transpose_inv_mul, mul_assoc]

section Units

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]

/-- `O^× = U(O) ∩ ℂ_n^×` (L4610-4612): units `u` of `Clf q` with `u, u⁻¹ ∈ O` (that is,
`u ∈ U(O)`) lying in the Clifford group `cliffordGroup`. -/
def cliffordUnits (O : Subring (Clf q)) : Subgroup (Clf q)ˣ where
  carrier := {u | (u : Clf q) ∈ O ∧ ((u⁻¹ : (Clf q)ˣ) : Clf q) ∈ O ∧
    (u : Clf q) ∈ cliffordGroup q}
  one_mem' := ⟨one_mem _, by simp [one_mem], (cliffordGroup q).one_mem⟩
  mul_mem' := by
    rintro u v ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_mem hu1 hv1
    · simpa [mul_inv_rev] using mul_mem hv2 hu2
    · simpa using (cliffordGroup q).mul_mem hu3 hv3
  inv_mem' := by
    rintro u ⟨h1, h2, h3⟩
    refine ⟨h2, by simpa using h1, ?_⟩
    have := inverse_mem_monoid q (group_mem_monoid q h3) u.isUnit
    rw [Ring.inverse_unit] at this
    exact mem_group q this (u⁻¹).isUnit

variable {q}

theorem cliffordUnits_mem_monoid {O : Subring (Clf q)} {t : (Clf q)ˣ}
    (ht : t ∈ cliffordUnits q O) : (t : Clf q) ∈ cliffordMonoid q :=
  group_mem_monoid q ht.2.2

end Units

/-! ### The matrices `τ_s σ_t` are exactly `SL_2(O)_∞` -/

section Stab

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem moeb_none_iff (g : M₂) : moeb q g none = none ↔ g 1 0 = 0 := by
  unfold moeb; split_ifs with h <;> simp [h]

/-- The factorization in the proof of `lem:stabilizer-of-infinity` (L4624-4637): an element
`g` of `SL_2(O)` fixes `∞` if and only if `g = τ_s σ_t` with `s ∈ Vec(O)`, `t ∈ O^×`. -/
theorem mem_stab_iff {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) (g : M₂) :
    InSL2 q O g ∧ moeb q g none = none ↔
      ∃ s ∈ vecO q O, ∃ t ∈ cliffordUnits q O, g = tau q s * sigma q t := by
  rw [moeb_none_iff]
  constructor
  · rintro ⟨⟨hO', hmon, hΔ, hab, -⟩, hc⟩
    have h1 : g 0 0 * transpose q (g 1 1) = 1 := by
      simpa [pseudodet, hc] using hΔ
    have h2 : transpose q (g 1 1) * g 0 0 = 1 := mul_eq_one_symm_of_finite (R := F) h1
    let t : (Clf q)ˣ := ⟨g 0 0, transpose q (g 1 1), h1, h2⟩
    have h3 : transpose q (g 0 0) * g 1 1 = 1 := by
      have := congrArg (transpose q) h2
      rwa [transpose_mul, transpose_transpose, transpose_one] at this
    refine ⟨g 0 1 * transpose q (g 0 0), (mem_vecO q).2 ⟨?_, ?_⟩, t, ⟨hO' 0 0, hO _ (hO' 1 1), ?_⟩, ?_⟩
    · have := transpose_mem_Vec q hab
      rwa [transpose_mul, transpose_transpose] at this
    · exact mul_mem (hO' 0 1) (hO _ (hO' 0 0))
    · exact mem_group q (hmon 0 0) t.isUnit
    · rw [tau_mul_sigma]
      have e : ((t⁻¹ : (Clf q)ˣ) : Clf q) = transpose q (g 1 1) := rfl
      rw [e, transpose_transpose, mul_assoc, h3, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [t, hc]
  · rintro ⟨s, hs, t, ht, rfl⟩
    obtain ⟨hsV, hsO⟩ := (mem_vecO q).1 hs
    have hti := (cliffordUnits q O).inv_mem ht
    have hT : transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q) ∈ O := hO _ ht.2.1
    have hTm : transpose q ((t⁻¹ : (Clf q)ˣ) : Clf q) ∈ cliffordMonoid q :=
      transpose_mem_monoid q (cliffordUnits_mem_monoid hti) (t⁻¹).isUnit
    rw [tau_mul_sigma]
    refine ⟨⟨fun i j => ?_, fun i j => ?_, ?_, ?_, ?_⟩, by simp⟩
    · fin_cases i <;> fin_cases j <;> simp [ht.1, mul_mem hsO hT, hT, zero_mem]
    · fin_cases i <;> fin_cases j <;>
        simp [cliffordUnits_mem_monoid ht, (cliffordMonoid q).mul_mem (vec_mem_monoid q hsV) hTm,
          hTm, zero_mem_monoid]
    · simp [pseudodet]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [transpose_mul, transpose_transpose, ← mul_assoc, Units.mul_inv, one_mul,
        transpose_vec q hsV]
      exact hsV
    · simp [zero_mem]

end Stab

/-! ### The semidirect product `Vec(O) ⋊ O^×` and its map to `SL_2(O)_∞` -/

section Semidirect

variable [Nontrivial (Clf q)] [Module.Finite F (Clf q)]
variable {q}

/-- `s ↦ t s t^*` on `Vec(O)`, for `t ∈ O^×`. -/
def conjVec {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) (t : cliffordUnits q O)
    (s : vecO q O) : vecO q O :=
  ⟨((t : (Clf q)ˣ) : Clf q) * s * transpose q ((t : (Clf q)ˣ) : Clf q),
    (mem_vecO q).2 ⟨(cliffordUnits_mem_monoid t.2).2 _ ((mem_vecO q).1 s.2).1,
      mul_mem (mul_mem t.2.1 ((mem_vecO q).1 s.2).2) (hO _ t.2.1)⟩⟩

theorem conjVec_val {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
    (t : cliffordUnits q O) (s : vecO q O) :
    (conjVec hO t s : Clf q) =
      ((t : (Clf q)ˣ) : Clf q) * s * transpose q ((t : (Clf q)ˣ) : Clf q) := rfl

theorem conjVec_mul {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
    (t t' : cliffordUnits q O) (s : vecO q O) :
    conjVec hO (t * t') s = conjVec hO t (conjVec hO t' s) := by
  apply Subtype.ext
  simp only [conjVec_val, Subgroup.coe_mul, Units.val_mul, transpose_mul, mul_assoc]

theorem conjVec_one {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
    (s : vecO q O) : conjVec hO 1 s = s := by
  apply Subtype.ext
  simp [conjVec_val]

theorem conjVec_add {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
    (t : cliffordUnits q O) (s s' : vecO q O) :
    conjVec hO t (s + s') = conjVec hO t s + conjVec hO t s' := by
  apply Subtype.ext
  simp only [conjVec_val, AddSubgroup.coe_add, mul_add, add_mul]

/-- The action of `O^×` on `Vec(O)` by `s ↦ t s t^*`, as a hom to `MulAut (Multiplicative _)`. -/
def act {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) :
    cliffordUnits q O →* MulAut (Multiplicative (vecO q O)) where
  toFun t :=
    { toFun := fun s => Multiplicative.ofAdd (conjVec hO t s.toAdd)
      invFun := fun s => Multiplicative.ofAdd (conjVec hO t⁻¹ s.toAdd)
      left_inv := fun s => by
        change Multiplicative.ofAdd (conjVec hO t⁻¹ (conjVec hO t s.toAdd)) = s
        rw [← conjVec_mul, inv_mul_cancel, conjVec_one]; rfl
      right_inv := fun s => by
        change Multiplicative.ofAdd (conjVec hO t (conjVec hO t⁻¹ s.toAdd)) = s
        rw [← conjVec_mul, mul_inv_cancel, conjVec_one]; rfl
      map_mul' := fun s s' => by
        change Multiplicative.ofAdd (conjVec hO t (s.toAdd + s'.toAdd)) = _
        rw [conjVec_add]; rfl }
  map_one' := by
    ext s; exact congrArg Subtype.val (conjVec_one hO s.toAdd)
  map_mul' t t' := by
    ext s; exact congrArg Subtype.val (conjVec_mul hO t t' s.toAdd)

variable (q)

/-- `s ↦ τ_s`, as a hom `Vec(O) → GL_2(Clf q)`. -/
def tauHom (O : Subring (Clf q)) : Multiplicative (vecO q O) →* (M₂)ˣ where
  toFun s := ⟨tau q (s.toAdd : Clf q), tau q (-(s.toAdd : Clf q)),
    by rw [tau_mul_tau, add_neg_cancel, tau_zero], by rw [tau_mul_tau, neg_add_cancel, tau_zero]⟩
  map_one' := Units.ext (by simpa using tau_zero q)
  map_mul' s s' := Units.ext (by simp [tau_mul_tau])

/-- `t ↦ σ_t`, as a hom `O^× → GL_2(Clf q)`. -/
def sigmaHom (O : Subring (Clf q)) : cliffordUnits q O →* (M₂)ˣ where
  toFun t := ⟨sigma q t, sigma q (t : (Clf q)ˣ)⁻¹,
    by rw [sigma_mul_sigma, mul_inv_cancel, sigma_one],
    by rw [sigma_mul_sigma, inv_mul_cancel, sigma_one]⟩
  map_one' := Units.ext (by simpa using sigma_one q)
  map_mul' t t' := Units.ext (by simp [sigma_mul_sigma])

omit [Nontrivial (Clf q)] [Module.Finite F (Clf q)] in
theorem tauHom_val (O : Subring (Clf q)) (s : Multiplicative (vecO q O)) :
    ((tauHom q O s : (M₂)ˣ) : M₂) = tau q (s.toAdd : Clf q) := rfl

theorem sigmaHom_val (O : Subring (Clf q)) (t : cliffordUnits q O) :
    ((sigmaHom q O t : (M₂)ˣ) : M₂) = sigma q (t : (Clf q)ˣ) := rfl

/-- `(s, t) ↦ τ_s σ_t`, a hom `Vec(O) ⋊ O^× → GL_2(Clf q)`. -/
def stabHom {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) :
    Multiplicative (vecO q O) ⋊[act hO] cliffordUnits q O →* (M₂)ˣ :=
  SemidirectProduct.lift (tauHom q O) (sigmaHom q O) (fun t => by
    refine MonoidHom.ext fun s => Units.ext ?_
    change tau q (conjVec hO t s.toAdd : Clf q) =
      sigma q (t : (Clf q)ˣ) * tau q (s.toAdd : Clf q) * sigma q (t : (Clf q)ˣ)⁻¹
    rw [sigma_tau_sigma_inv, conjVec_val])

theorem stabHom_val {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O)
    (x : Multiplicative (vecO q O) ⋊[act hO] cliffordUnits q O) :
    ((stabHom q hO x : (M₂)ˣ) : M₂) =
      tau q (x.left.toAdd : Clf q) * sigma q (x.right : (Clf q)ˣ) := rfl

theorem stabHom_injective {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) :
    Function.Injective (stabHom q hO) := by
  intro x y hxy
  have h := congrArg (fun u : (M₂)ˣ => (u : M₂)) hxy
  simp only [stabHom_val, tau_mul_sigma] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp at h00 h01
  have ht : x.right = y.right := Subtype.ext (Units.ext h00)
  rw [ht] at h01
  have h01' := congrArg (· * transpose q (((y.right : (Clf q)ˣ)) : Clf q)) h01
  simp only [mul_assoc, transpose_inv_mul, mul_one] at h01'
  exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (Subtype.ext h01')) ht

/-- The units of `M_2(Clf q)` that lie in `SL_2(O)` and fix `∞`. -/
def stabSet (O : Subring (Clf q)) : Set (M₂)ˣ :=
  {u | InSL2 q O (u : M₂) ∧ moeb q (u : M₂) none = none}

theorem range_stabHom {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) :
    ((stabHom q hO).range : Set (M₂)ˣ) = stabSet q O := by
  ext u
  simp only [SetLike.mem_coe, MonoidHom.mem_range, stabSet, Set.mem_ofPred_eq,
    mem_stab_iff q hO]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.left.toAdd, x.left.toAdd.2, x.right, x.right.2, rfl⟩
  · rintro ⟨s, hs, t, ht, h⟩
    refine ⟨⟨Multiplicative.ofAdd ⟨s, hs⟩, ⟨t, ht⟩⟩, Units.ext ?_⟩
    rw [stabHom_val, h]; rfl

/-- The stabilizer `SL_2(O)_∞` of `∞` under the Möbius action, as a subgroup of
`GL_2(Clf q)`. Its carrier is `stabSet` by definition; the group structure comes from
`range_stabHom`. -/
def stabInf {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) : Subgroup (M₂)ˣ :=
  (stabHom q hO).range.copy (stabSet q O) (range_stabHom q hO).symm

theorem mem_stabInf {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) (u : (M₂)ˣ) :
    u ∈ stabInf q hO ↔ InSL2 q O (u : M₂) ∧ moeb q (u : M₂) none = none := Iff.rfl

theorem stabInf_eq_range {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) :
    stabInf q hO = (stabHom q hO).range :=
  Subgroup.copy_eq _ _ _

/-- **`lem:stabilizer-of-infinity`** (L4617-4622).

"The stabilizer group `SL_2(O)_∞` is generated by matrices of the form `τ_s = (1 s; 0 1)`, and
`σ_t = (t 0; 0 t^{*-1})`, for `s ∈ Vec(O)`, and `t ∈ O^×`. In fact
`SL_2(O)_∞ ≅ Vec(O) ⋊ O^×`."

(1) `stabInf` is the subgroup generated by the `τ_s` and `σ_t`; (2) there is an isomorphism
`SL_2(O)_∞ ≃* Vec(O) ⋊ O^×` whose inverse sends `(s, t)` to `τ_s σ_t`, for the action
`s ↦ t s t^*` of `O^×` on `Vec(O)`.

Divergences (see the module docstring): `Clf q` over a field, nontrivial and
finite-dimensional, in place of `ℂ_n`; `O` any `*`-stable subring in place of a
Clifford-stable order (only `*`-stability is used, as L4600-4603 says); the stabilizer is a
subgroup of `GL_2(Clf q)`, its elements being exactly the `g ∈ SL_2(O)` with `g ∞ = ∞`
(`mem_stabInf`, `mem_stab_iff`). The semidirect product's action is not printed in the lemma;
it is the one forced by `σ_t τ_s σ_t⁻¹ = τ_{t s t^*}` (`sigma_tau_sigma_inv`). -/
theorem lem_stabilizer_of_infinity {O : Subring (Clf q)} (hO : ∀ z ∈ O, transpose q z ∈ O) :
    Subgroup.closure ({u : (M₂)ˣ | ∃ s ∈ vecO q O, (u : M₂) = tau q s} ∪
        {u : (M₂)ˣ | ∃ t ∈ cliffordUnits q O, (u : M₂) = sigma q t}) = stabInf q hO ∧
      ∃ e : stabInf q hO ≃* Multiplicative (vecO q O) ⋊[act hO] cliffordUnits q O,
        ∀ x, (((e.symm x : stabInf q hO) : (M₂)ˣ) : M₂) =
          tau q (x.left.toAdd : Clf q) * sigma q (x.right : (Clf q)ˣ) := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [Subgroup.closure_le]
    rintro u (⟨s, hs, h⟩ | ⟨t, ht, h⟩)
    · rw [stabInf_eq_range]
      refine ⟨⟨Multiplicative.ofAdd ⟨s, hs⟩, 1⟩, Units.ext ?_⟩
      rw [stabHom_val, h]
      simp [sigma_one]
    · rw [stabInf_eq_range]
      refine ⟨⟨1, ⟨t, ht⟩⟩, Units.ext ?_⟩
      rw [stabHom_val, h]
      simp [tau_zero]
  · rw [stabInf_eq_range]
    rintro u ⟨x, rfl⟩
    have e : stabHom q hO x = tauHom q O x.left * sigmaHom q O x.right := rfl
    rw [e]
    refine mul_mem (Subgroup.subset_closure (Or.inl ⟨_, x.left.toAdd.2, rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨_, x.right.2, rfl⟩))
  · refine ⟨((MonoidHom.ofInjective (stabHom_injective q hO)).trans
      (MulEquiv.subgroupCongr (stabInf_eq_range q hO).symm)).symm, fun x => ?_⟩
    rfl

end Semidirect

end CliffAuto.Domains
