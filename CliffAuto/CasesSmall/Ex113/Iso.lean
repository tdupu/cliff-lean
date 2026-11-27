import CliffAuto.CasesSmall.Ex113.Units

/-!
# `ex:113`, part 5: the isomorphism types of the unit groups

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, `ex:113` (L561):

> `A(-1,-1,-3)^× ≅ SL₂(𝔽₃)`, while `B(-1,-1,-3)_i^×` is the dicyclic group of order `24`,
> which has elements of order `12`.

Here (for `B₀`; `B₁`, `B₂` follow by Clifford conjugacy in `Conj.lean`):

* `UB0_equiv : B₀^× ≃* QuaternionGroup 6` (Mathlib's `QuaternionGroup n` is the dicyclic group
  of order `4n`); the generator `a 1` goes to `ω = (i₁i₂ + i₁i₂a₃)/2`, which has order `12`,
  and `xa 0` to `-i₁`;
* `UA_equiv : A^× ≃* SL(2, ZMod 3)`;
* `UB0_order12 : ∃ u : B₀^×, orderOf u = 12` and `UA_no_order12 : ∀ u : A^×, orderOf u ≠ 12`
  (every element of `A^×` satisfies `u⁴ = 1` or `u⁶ = 1`).

The maps are given by tables (computed in Python) on the enumerations of `Units.lean`; the
kernel checks that they are multiplicative and bijective.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. The proofs and
tables are AI-generated and checked by the Lean kernel; no human has reviewed this file yet.
Responsibility for the mathematics stays with the human authors of the manuscript.
-/

set_option linter.style.longLine false

namespace CliffAuto.CasesSmall.Ex113

open CliffCases Matrix

/-! ### Indexing units by the enumerations -/

theorem enum_idx {S : Subgroup Kˣ} {X : List V8} (hlen : X.length = 24)
    (enum : ∀ u ∈ S, ∃ v ∈ X, Φ (u : K) = toA v) {u : Kˣ} (hu : u ∈ S) :
    ∃ k < 24, Φ (u : K) = toA (X.getD k default) := by
  obtain ⟨v, hv, hΦ⟩ := enum u hu
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
  exact ⟨i, by rw [← hlen]; exact hi, by rw [hΦ, List.getD_eq_getElem _ _ hi, e]⟩

/-- The unit of `S` with image `toA (X k)`. -/
noncomputable def uOf {S : Subgroup Kˣ} {X : List V8}
    (reach : ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default)) (k : ℕ) : S :=
  if h : k < 24 then ⟨(reach k h).choose, (reach k h).choose_spec.1⟩ else 1

theorem uOf_spec {S : Subgroup Kˣ} {X : List V8}
    (reach : ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default)) {k : ℕ} (hk : k < 24) :
    Φ (((uOf reach k : S) : Kˣ) : K) = toA (X.getD k default) := by
  unfold uOf
  split_ifs
  exact (reach k hk).choose_spec.2

theorem uOf_mul {S : Subgroup Kˣ} {X : List V8} {MT : List (List ℕ)} (hMT : MulOK X MT)
    (reach : ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default)) {i j : ℕ} (hi : i < 24)
    (hj : j < 24) : uOf reach ((MT.getD i []).getD j 0) = uOf reach i * uOf reach j := by
  apply Subtype.ext; apply units_ext
  rw [Subgroup.coe_mul, Units.val_mul, map_mul, uOf_spec reach hi, uOf_spec reach hj,
    uOf_spec reach (hMT i hi j hj).1, mt_mul hMT hi hj]

theorem uOf_inj {S : Subgroup Kˣ} {X : List V8} (hlen : X.length = 24) (hnd : X.Nodup)
    (reach : ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default)) {i j : ℕ} (hi : i < 24)
    (hj : j < 24) (h : uOf reach i = uOf reach j) : i = j := by
  have := congrArg (fun u : S => Φ ((u : Kˣ) : K)) h
  simp only [uOf_spec reach hi, uOf_spec reach hj] at this
  have e := toA_inj this
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  exact (List.Nodup.getElem_inj_iff hnd).1 e

theorem uOf_surj {S : Subgroup Kˣ} {X : List V8} (hlen : X.length = 24)
    (reach : ∀ k < 24, ∃ u ∈ S, Φ (u : K) = toA (X.getD k default))
    (enum : ∀ u ∈ S, ∃ v ∈ X, Φ (u : K) = toA v) (u : S) : ∃ k < 24, uOf reach k = u := by
  obtain ⟨k, hk, hΦ⟩ := enum_idx hlen enum u.2
  exact ⟨k, hk, Subtype.ext (units_ext (by rw [uOf_spec reach hk, hΦ]))⟩

/-! ### `B₀^×` is the dicyclic group of order `24` -/

def qaL : List ℕ := [23, 13, 21, 14, 1, 12, 0, 10, 2, 9, 22, 11]
def qxaL : List ℕ := [3, 16, 5, 17, 19, 15, 20, 7, 18, 6, 4, 8]

/-- The index (in `XB`) of the image of an element of `QuaternionGroup 6`. -/
def τQ : QuaternionGroup 6 → ℕ
  | .a i => qaL.getD i.val 0
  | .xa i => qxaL.getD i.val 0

theorem τQ_lt : ∀ g : QuaternionGroup 6, τQ g < 24 := by decide +kernel

theorem τQ_mul : ∀ g h : QuaternionGroup 6, τQ (g * h) = (MTB.getD (τQ g) []).getD (τQ h) 0 := by
  decide +kernel

theorem τQ_inj : ∀ g h : QuaternionGroup 6, τQ g = τQ h → g = h := by decide +kernel

/-- `QuaternionGroup 6 → B₀^×`. -/
noncomputable def fQ : QuaternionGroup 6 →* UB0 :=
  MonoidHom.mk' (fun g => uOf reachB (τQ g)) fun g h => by
    rw [τQ_mul]; exact uOf_mul mulOK_B reachB (τQ_lt g) (τQ_lt h)

theorem fQ_bijective : Function.Bijective fQ := by
  have hinj : Function.Injective fQ := fun g h e =>
    τQ_inj g h (uOf_inj XB_length XB_nodup reachB (τQ_lt g) (τQ_lt h) e)
  have hfin : Finite UB0 := Nat.finite_of_card_ne_zero (by rw [card_UB0]; norm_num)
  refine hinj.bijective_of_nat_card_le ?_
  rw [card_UB0, Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- **`B(-1,-1,-3)₀^×` is the dicyclic group of order `24`** (`ex:113`, L561), Mathlib's
`QuaternionGroup 6`. -/
noncomputable def UB0_equiv : UB0 ≃* QuaternionGroup 6 :=
  (MulEquiv.ofBijective fQ fQ_bijective).symm

/-- **`B(-1,-1,-3)₀^×` has an element of order `12`** (`ex:113`, L561). -/
theorem UB0_order12 : ∃ u : UB0, orderOf u = 12 := by
  refine ⟨UB0_equiv.symm (QuaternionGroup.a 1), ?_⟩
  rw [MulEquiv.orderOf_eq, QuaternionGroup.orderOf_a_one]

/-! ### `A^× ≅ SL₂(𝔽₃)` -/

def SLl : List (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) := [(0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 1, 0), (0, 2, 1, 1), (0, 2, 1, 2), (1, 0, 0, 1), (1, 0, 1, 1), (1, 0, 2, 1), (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 0), (1, 2, 0, 1), (1, 2, 1, 0), (1, 2, 2, 2), (2, 0, 0, 2), (2, 0, 1, 2), (2, 0, 2, 2), (2, 1, 0, 2), (2, 1, 1, 1), (2, 1, 2, 0), (2, 2, 0, 2), (2, 2, 1, 0), (2, 2, 2, 1)]
def slToU : List ℕ := [14, 18, 1, 9, 22, 5, 23, 2, 7, 6, 13, 15, 3, 19, 12, 0, 16, 21, 20, 11, 4, 17, 8, 10]
def uToSL : List ℕ := [15, 2, 7, 12, 20, 5, 9, 8, 22, 3, 23, 19, 14, 10, 0, 11, 16, 21, 1, 13, 18, 17, 4, 6]

/-- The product of `2 × 2` matrices given by their entries `(a, b, c, d)`. -/
def prodE (p q : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (p.1 * q.1 + p.2.1 * q.2.2.1, p.1 * q.2.1 + p.2.1 * q.2.2.2,
    p.2.2.1 * q.1 + p.2.2.2 * q.2.2.1, p.2.2.1 * q.2.1 + p.2.2.2 * q.2.2.2)

/-- The entries of a `2 × 2` matrix. -/
def entries (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (M 0 0, M 0 1, M 1 0, M 1 1)

/-- The index (in `XA`) of the image of a matrix. -/
def σS (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : ℕ :=
  slToU.getD (SLl.idxOf (entries M)) 0

theorem memSL : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    SLl.idxOf (a, b, c, d) < 24 ∧ SLl.getD (SLl.idxOf (a, b, c, d)) (0, 0, 0, 0) = (a, b, c, d) := by
  decide +kernel

theorem mulSL : ∀ i < 24, ∀ j < 24,
    slToU.getD (SLl.idxOf (prodE (SLl.getD i (0, 0, 0, 0)) (SLl.getD j (0, 0, 0, 0)))) 0 =
      (MTA.getD (slToU.getD i 0) []).getD (slToU.getD j 0) 0 := by
  decide +kernel

theorem slToU_lt : ∀ i < 24, slToU.getD i 0 < 24 := by decide +kernel

theorem slToU_inj : ∀ i < 24, ∀ j < 24, slToU.getD i 0 = slToU.getD j 0 → i = j := by
  decide +kernel

theorem slToU_surj : ∀ k < 24, uToSL.getD k 0 < 24 ∧ slToU.getD (uToSL.getD k 0) 0 = k ∧
    (SLl.getD (uToSL.getD k 0) (0, 0, 0, 0)).1 * (SLl.getD (uToSL.getD k 0) (0, 0, 0, 0)).2.2.2 -
      (SLl.getD (uToSL.getD k 0) (0, 0, 0, 0)).2.1 * (SLl.getD (uToSL.getD k 0) (0, 0, 0, 0)).2.2.1 = 1 ∧
    SLl.idxOf (SLl.getD (uToSL.getD k 0) (0, 0, 0, 0)) = uToSL.getD k 0 := by
  decide +kernel

theorem det_entries (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    (entries M).1 * (entries M).2.2.2 - (entries M).2.1 * (entries M).2.2.1 = 1 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  exact h

theorem mem_entries (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    SLl.idxOf (entries M) < 24 ∧ SLl.getD (SLl.idxOf (entries M)) (0, 0, 0, 0) = entries M :=
  memSL _ _ _ _ (det_entries M)

theorem entries_mul (M N : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    entries (M * N : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = prodE (entries M) (entries N) := by
  simp only [entries, prodE, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem σS_lt (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : σS M < 24 :=
  slToU_lt _ (mem_entries M).1

theorem σS_mul (M N : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
    σS (M * N) = (MTA.getD (σS M) []).getD (σS N) 0 := by
  have h := mulSL _ (mem_entries M).1 _ (mem_entries N).1
  rw [(mem_entries M).2, (mem_entries N).2] at h
  rw [σS, entries_mul, h]; rfl

/-- `SL₂(𝔽₃) → A^×`. -/
noncomputable def fS : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* UA :=
  MonoidHom.mk' (fun M => uOf reachA (σS M)) fun M N => by
    rw [σS_mul]; exact uOf_mul mulOK_A reachA (σS_lt M) (σS_lt N)

theorem fS_bijective : Function.Bijective fS := by
  constructor
  · intro M N e
    have h1 := uOf_inj XA_length XA_nodup reachA (σS_lt M) (σS_lt N) e
    have h2 := slToU_inj _ (mem_entries M).1 _ (mem_entries N).1 h1
    have h3 : entries M = entries N := by
      rw [← (mem_entries M).2, ← (mem_entries N).2, h2]
    simp only [entries, Prod.mk.injEq] at h3
    obtain ⟨e00, e01, e10, e11⟩ := h3
    ext i j
    fin_cases i <;> fin_cases j
    exacts [e00, e01, e10, e11]
  · intro u
    obtain ⟨k, hk, rfl⟩ := uOf_surj XA_length reachA (fun _ hu => enum_UA hu) u
    obtain ⟨h1, h2, h3, h4⟩ := slToU_surj k hk
    set p := SLl.getD (uToSL.getD k 0) (0, 0, 0, 0) with hp
    refine ⟨⟨!![p.1, p.2.1; p.2.2.1, p.2.2.2], by rw [Matrix.det_fin_two_of]; exact h3⟩, ?_⟩
    have he : entries (⟨!![p.1, p.2.1; p.2.2.1, p.2.2.2], by rw [Matrix.det_fin_two_of]; exact h3⟩ :
        Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = p := rfl
    show uOf reachA (slToU.getD (SLl.idxOf (entries _)) 0) = _
    rw [he, h4, h2]

/-- **`A(-1,-1,-3)^× ≅ SL₂(𝔽₃)`** (`ex:113`, L561). -/
noncomputable def UA_equiv : UA ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  (MulEquiv.ofBijective fS fS_bijective).symm

/-! ### `A^×` has no element of order `12` -/

/-- Powers in the index table. -/
def ipowA (k : ℕ) : ℕ → ℕ
  | 0 => 23
  | n + 1 => (MTA.getD (ipowA k n) []).getD k 0

theorem ipowA_lt' {k : ℕ} (hk : k < 24) (n : ℕ) : ipowA k n < 24 := by
  induction n with
  | zero => show 23 < 24; decide
  | succ n ih => exact (mulOK_A _ ih _ hk).1

theorem Φ_pow {u : Kˣ} {k : ℕ} (hk : k < 24) (hu : Φ (u : K) = toA (XA.getD k default)) (n : ℕ) :
    Φ ((u ^ n : Kˣ) : K) = toA (XA.getD (ipowA k n) default) := by
  induction n with
  | zero => rw [pow_zero, Units.val_one, map_one, ipowA, oneA]
  | succ n ih => rw [pow_succ, Units.val_mul, map_mul, ih, hu, mt_mul mulOK_A (ipowA_lt' hk n) hk]; rfl

theorem exp_A : ∀ k < 24, ipowA k 4 = 23 ∨ ipowA k 6 = 23 := by decide +kernel

/-- **`A(-1,-1,-3)^×` has no element of order `12`**: every element satisfies `u⁴ = 1` or
`u⁶ = 1`. -/
theorem UA_no_order12 : ∀ u : UA, orderOf u ≠ 12 := by
  intro u
  obtain ⟨k, hk, hΦ⟩ := enum_idx XA_length (fun _ hu => enum_UA hu) u.2
  have hpow : ∀ n, ipowA k n = 23 → u ^ n = 1 := fun n hn => by
    apply Subtype.ext; apply units_ext
    rw [SubmonoidClass.coe_pow, Φ_pow hk hΦ n, hn, oneA, Subgroup.coe_one, Units.val_one, map_one]
  rcases exp_A k hk with h | h
  · have := orderOf_dvd_of_pow_eq_one (hpow 4 h)
    intro h12; rw [h12] at this; norm_num at this
  · have := orderOf_dvd_of_pow_eq_one (hpow 6 h)
    intro h12; rw [h12] at this; norm_num at this

/-- `A(-1,-1,-3)^×` and `B(-1,-1,-3)₀^×` are not isomorphic. -/
theorem UA_not_iso_UB0 : IsEmpty (UA ≃* UB0) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨u, hu⟩ := UB0_order12
  exact UA_no_order12 (e.symm u) (by rw [MulEquiv.orderOf_eq, hu])

end CliffAuto.CasesSmall.Ex113
