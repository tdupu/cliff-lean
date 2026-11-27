import CliffAuto.CasesO4.O4Euclidean

/-!
# Bridge between the two `IsOrder` notions

NIGHT-QUEUE item 3 (a). The workspace has two definitions of an order:

* `CliffAuto.Orders.IsOrder` (`Orders/Basic.lean`, the paper's L2290 with `F = ℚ`): a
  `Subring O` of a `ℚ`-algebra `A` that is finitely generated over `ℤ` and generates `A` as
  a `ℚ`-algebra (full rank).
* `CliffCases.IsOrder` (`CasesLarge/Model.lean`, the blade model `Cl m g = ℚ^(2^m)`): an
  `AddSubgroup L` given by finitely many generators, containing `1` and closed under the
  model product. There is no full-rank condition.

## Results

Abstract part (any ring `A` with `[Algebra ℚ A]`):
* `isOrder_iff_span`: the adjoin condition of `Orders.IsOrder` is equivalent to
  `ℚ`-span `= ⊤`.
* `isOrder_map_iff`, `isMaximalOrder_map_iff`: both Basic notions are invariant under
  `ℚ`-algebra isomorphisms.
* `exists_isOrder_ge`: if `A` has an order, every subring that is finitely generated over `ℤ`
  lies in an order (a left order `{x | x M ⊆ M}` of the lattice `M = L · O`).
* `isMaximalOrder_iff_maximal_fg`: hence, if `A` has an order, a subring is a maximal order
  iff it is maximal among the subrings that are finitely generated over `ℤ`. The full-rank
  condition is automatic for maximal elements.

Model part (`A = O4Euclidean.A = Cl 3 (-1,-1,-1)` with its ring structure `ringA`, and
`K = Clf (sumSq 3)` with `Φ : K ≃ₐ[ℚ] A`):
* `model_isOrder_iff`: `CliffCases.IsOrder L ↔ L` is the additive group of a subring that is
  finitely generated over `ℤ`.
* `isOrder_iff_model`: `Orders.IsOrder S ↔ CliffCases.IsOrder S ∧ adjoin ℚ S = ⊤`.
  So `Orders.IsOrder` is exactly `CliffCases.IsOrder` plus full rank.
* `model_isMaximalOrder_iff`: `CliffCases.IsMaximalOrder L ↔` `L` is the additive group of
  a subring `S` with `Orders.IsMaximalOrder S`. The two maximality notions agree, with no
  extra hypothesis: the missing full-rank condition is forced by maximality
  (`exists_isOrder_ge`).
* `isOrder_iff_model_Φ`, `isMaximalOrder_iff_model_Φ`: the same statements for subrings of
  `K = Clf (sumSq 3)`, through `Φ`.
* Counterexample `bot_model_not_basic`: `ℤ · 1 = (⊥ : Subring A)` is a `CliffCases.IsOrder`
  but not an `Orders.IsOrder` (it spans only `ℚ · 1`, while `dim_ℚ A = 8`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a subagent of the lean-auto workflow) on 2026-11-12, working for Taylor Dupuy.
The Lean statements and proofs are AI-generated and checked by the Lean kernel; they have NOT
been reviewed by a human.
-/

namespace CliffAuto.Orders.OrderNotionsBridge

open CliffAuto.Orders

/-! ### Abstract part -/

section Abstract

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The adjoin condition equals the span condition for a subring. -/
theorem adjoin_eq_top_iff_span (O : Subring A) :
    Algebra.adjoin ℚ (O : Set A) = ⊤ ↔ Submodule.span ℚ (O : Set A) = ⊤ := by
  constructor
  · intro h
    refine top_le_iff.1 fun x _ => ?_
    have hx : x ∈ Algebra.adjoin ℚ (O : Set A) := by rw [h]; trivial
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
    refine (Submodule.span_le.2 ?_) hx
    have hcl : Submonoid.closure (O : Set A) ≤ O.toSubmonoid :=
      Submonoid.closure_le.2 subset_rfl
    exact fun y hy => Submodule.subset_span (hcl hy)
  · intro h
    refine top_le_iff.1 fun x _ => ?_
    have hx : x ∈ Submodule.span ℚ (O : Set A) := by rw [h]; trivial
    rw [← Subalgebra.mem_toSubmodule]
    exact (Submodule.span_le.2 (Algebra.subset_adjoin)) hx

theorem isOrder_iff_span (O : Subring A) :
    IsOrder O ↔ O.toAddSubgroup.FG ∧ Submodule.span ℚ (O : Set A) = ⊤ := by
  rw [IsOrder, adjoin_eq_top_iff_span]

/-- Full rank passes to larger subrings. -/
theorem adjoin_eq_top_of_le {O O' : Subring A} (h : Algebra.adjoin ℚ (O : Set A) = ⊤)
    (hle : O ≤ O') : Algebra.adjoin ℚ (O' : Set A) = ⊤ :=
  top_le_iff.1 (h ▸ Algebra.adjoin_mono hle)

/-- Clearing denominators: if `O` is an order, every `x` has a positive multiple in `O`. -/
theorem exists_nsmul_mem {O : Subring A} (hO : IsOrder O) (x : A) :
    ∃ N : ℕ, 0 < N ∧ N • x ∈ O := by
  have hS := ((isOrder_iff_span O).1 hO).2
  have hx : x ∈ Submodule.span ℚ (O : Set A) := hS ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_pos, by simpa using hy⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨N, hN, hy⟩ := hy
    obtain ⟨M, hM, hz⟩ := hz
    refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact O.toAddSubgroup.nsmul_mem hy _
    · rw [mul_smul]; exact O.toAddSubgroup.nsmul_mem hz _
  | smul c y _ hy =>
    obtain ⟨N, hN, hy⟩ := hy
    refine ⟨c.den * N, Nat.mul_pos c.den_pos hN, ?_⟩
    have h : (c.den * N) • (c • y) = c.num • (N • y) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ N, ← Int.cast_smul_eq_zsmul ℚ,
        smul_smul, smul_smul, Nat.cast_mul]
      congr 1
      rw [mul_right_comm, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
    rw [h]
    exact O.toAddSubgroup.zsmul_mem hy _

/-- The lattice `M = L · O` (as a `ℤ`-submodule). -/
def prodLat (L O : Subring A) : Submodule ℤ A :=
  L.toAddSubgroup.toIntSubmodule * O.toAddSubgroup.toIntSubmodule

/-- The left order `{x | x M ⊆ M}` of a `ℤ`-submodule `M`. -/
def leftOrder (M : Submodule ℤ A) : Subring A where
  carrier := {x | ∀ m ∈ M, x * m ∈ M}
  mul_mem' {x y} hx hy m hm := by rw [mul_assoc]; exact hx _ (hy m hm)
  one_mem' m hm := by rw [one_mul]; exact hm
  add_mem' {x y} hx hy m hm := by rw [add_mul]; exact M.add_mem (hx m hm) (hy m hm)
  zero_mem' m _ := by rw [zero_mul]; exact M.zero_mem
  neg_mem' {x} hx m hm := by rw [neg_mul]; exact M.neg_mem (hx m hm)

omit [Algebra ℚ A] in
theorem fg_toAddSubgroup_iff (H : AddSubgroup A) : H.FG ↔ H.toIntSubmodule.FG :=
  (Submodule.fg_iff_addSubgroup_fg H.toIntSubmodule).symm

/-- **Every subring that is finitely generated over `ℤ` lies in an order**, provided `A` has
an order. -/
theorem exists_isOrder_ge {O : Subring A} (hO : IsOrder O) (L : Subring A)
    (hL : L.toAddSubgroup.FG) : ∃ O' : Subring A, IsOrder O' ∧ L ≤ O' := by
  classical
  set M := prodLat L O with hMdef
  have hMfg : M.FG :=
    Submodule.FG.mul ((fg_toAddSubgroup_iff _).1 hL) ((fg_toAddSubgroup_iff _).1 hO.1)
  have hOM : ∀ o ∈ O, o ∈ M := fun o ho => by
    have := Submodule.mul_mem_mul (M := L.toAddSubgroup.toIntSubmodule)
      (N := O.toAddSubgroup.toIntSubmodule) (m := 1) (n := o) L.one_mem ho
    rw [one_mul] at this
    exact this
  have h1M : (1 : A) ∈ M := hOM 1 O.one_mem
  refine ⟨leftOrder M, ⟨?_, ?_⟩, ?_⟩
  · -- finitely generated: it lies in `M`
    have hle : (leftOrder M).toAddSubgroup.toIntSubmodule ≤ M := fun x hx => by
      simpa using hx 1 h1M
    exact (fg_toAddSubgroup_iff _).2 (Submodule.FG.of_le hMfg hle)
  · -- full rank: every `a` has a positive multiple in the left order
    refine top_le_iff.1 fun a _ => ?_
    obtain ⟨s, hs⟩ := hMfg
    have hN : ∀ m ∈ s, ∃ N : ℕ, 0 < N ∧ N • (a * m) ∈ O := fun m _ => exists_nsmul_mem hO _
    choose! N hNpos hNmem using hN
    set P : ℕ := ∏ m ∈ s, N m with hP
    have hPpos : 0 < P := Finset.prod_pos fun m hm => hNpos m hm
    have hPa : (P • a) ∈ leftOrder M := by
      intro y hy
      rw [← hs] at hy
      induction hy using Submodule.span_induction with
      | mem m hm =>
        have hdvd : N m ∣ P := Finset.dvd_prod_of_mem _ hm
        obtain ⟨c, hc⟩ := hdvd
        have : (P • a) * m = c • (N m • (a * m)) := by
          rw [smul_mul_assoc, hc, mul_comm, mul_smul]
        rw [this]
        exact M.toAddSubgroup.nsmul_mem (hOM _ (hNmem m hm)) c
      | zero => rw [mul_zero]; exact M.zero_mem
      | add y z _ _ hy hz => rw [mul_add]; exact M.add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact M.smul_mem c hy
    have ha : a = (P : ℚ)⁻¹ • (P • a) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hPpos.ne'),
        one_smul]
    rw [ha]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin hPa) _
  · -- `L` acts on `M = L · O` from the left
    intro x hx m hm
    refine Submodule.mul_induction_on (C := fun m => x * m ∈ M) hm ?_ ?_
    · intro l hl o ho
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (M := L.toAddSubgroup.toIntSubmodule)
        (N := O.toAddSubgroup.toIntSubmodule) (L.mul_mem hx hl) ho
    · intro y z hy hz
      rw [mul_add]; exact M.add_mem hy hz

/-- **Maximal orders = maximal finitely generated subrings**, when `A` has an order. -/
theorem isMaximalOrder_iff_maximal_fg {O : Subring A} (hO : IsOrder O) (S : Subring A) :
    IsMaximalOrder S ↔ S.toAddSubgroup.FG ∧
      ∀ S' : Subring A, S'.toAddSubgroup.FG → S ≤ S' → S' = S := by
  constructor
  · rintro ⟨hS, hmax⟩
    exact ⟨hS.1, fun S' hS' hle => hmax S' ⟨hS', adjoin_eq_top_of_le hS.2 hle⟩ hle⟩
  · rintro ⟨hS, hmax⟩
    obtain ⟨O', hO', hle⟩ := exists_isOrder_ge hO S hS
    have hSO : O' = S := hmax O' hO'.1 hle
    refine ⟨hSO ▸ hO', fun S' hS' hle' => hmax S' hS'.1 hle'⟩

/-! #### Invariance under `ℚ`-algebra isomorphisms -/

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- The image of a subring under an algebra isomorphism. -/
abbrev mapE (e : A ≃ₐ[ℚ] B) (O : Subring A) : Subring B := O.map (e : A →+* B)

theorem mem_mapE (e : A ≃ₐ[ℚ] B) (O : Subring A) (y : B) : y ∈ mapE e O ↔ e.symm y ∈ O := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨e.symm y, h, by simp⟩

theorem mapE_symm_mapE (e : A ≃ₐ[ℚ] B) (O : Subring A) : mapE e.symm (mapE e O) = O := by
  ext x
  rw [mem_mapE, mem_mapE]
  simp

theorem mapE_mono (e : A ≃ₐ[ℚ] B) {O O' : Subring A} (h : O ≤ O') : mapE e O ≤ mapE e O' := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem isOrder_mapE (e : A ≃ₐ[ℚ] B) {O : Subring A} (hO : IsOrder O) : IsOrder (mapE e O) := by
  refine ⟨?_, ?_⟩
  · have hmap : (mapE e O).toAddSubgroup.toIntSubmodule =
        O.toAddSubgroup.toIntSubmodule.map (e : A →+ B).toIntLinearMap := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [fg_toAddSubgroup_iff, hmap]
    exact ((fg_toAddSubgroup_iff _).1 hO.1).map _
  · have himg : ((mapE e O : Subring B) : Set B) = (e.toAlgHom : A →ₐ[ℚ] B) '' (O : Set A) := by
      ext y; simp [Subring.coe_map]
    rw [himg, Algebra.adjoin_image, hO.2, eq_top_iff]
    intro y _
    exact Subalgebra.mem_map.2 ⟨e.symm y, trivial, by simp⟩

theorem isOrder_mapE_iff (e : A ≃ₐ[ℚ] B) (O : Subring A) : IsOrder (mapE e O) ↔ IsOrder O :=
  ⟨fun h => mapE_symm_mapE e O ▸ isOrder_mapE e.symm h, isOrder_mapE e⟩

theorem isMaximalOrder_mapE (e : A ≃ₐ[ℚ] B) {O : Subring A} (hO : IsMaximalOrder O) :
    IsMaximalOrder (mapE e O) := by
  refine ⟨isOrder_mapE e hO.1, fun O' hO' hle => ?_⟩
  have h1 : mapE e.symm O' = O := by
    refine hO.2 _ (isOrder_mapE e.symm hO') ?_
    have := mapE_mono e.symm hle
    rwa [mapE_symm_mapE] at this
  have h2 := congrArg (mapE e) h1
  have h3 : mapE e (mapE e.symm O') = O' := by simpa using mapE_symm_mapE e.symm O'
  rw [h3] at h2
  exact h2

theorem isMaximalOrder_mapE_iff (e : A ≃ₐ[ℚ] B) (O : Subring A) :
    IsMaximalOrder (mapE e O) ↔ IsMaximalOrder O :=
  ⟨fun h => mapE_symm_mapE e O ▸ isMaximalOrder_mapE e.symm h, isMaximalOrder_mapE e⟩

end Abstract

/-! ### Model part: `A = Cl 3 (-1,-1,-1)` and `K = Clf (sumSq 3)` -/

section Model

open CliffAuto.CasesO4.O4Euclidean

/-- The model's finite-generation condition is `AddSubgroup.FG`. -/
theorem model_fg_iff (L : AddSubgroup A) :
    (∃ (n : ℕ) (v : Fin n → A), L = AddSubgroup.closure (Set.range v)) ↔ L.FG := by
  rw [AddSubgroup.fg_iff]
  constructor
  · rintro ⟨n, v, rfl⟩
    exact ⟨_, rfl, Set.finite_range v⟩
  · rintro ⟨S, hS, hfin⟩
    obtain ⟨n, f, hf⟩ := hfin.fin_embedding
    exact ⟨n, f, by rw [hf, hS]⟩

theorem subring_ext_of_toAddSubgroup {S S' : Subring A} (h : S.toAddSubgroup = S'.toAddSubgroup) :
    S = S' := by
  ext x
  exact SetLike.ext_iff.1 h x

/-- **`CliffCases.IsOrder` is "finitely generated subring"**: an additive subgroup `L` of the
model is a `CliffCases.IsOrder` iff it is the additive group of a subring of `A` that is
finitely generated over `ℤ`. -/
theorem model_isOrder_iff (L : AddSubgroup A) :
    CliffCases.IsOrder L ↔ ∃ S : Subring A, S.toAddSubgroup = L ∧ S.toAddSubgroup.FG := by
  constructor
  · intro h
    refine ⟨{ L with
      mul_mem' := fun {x y} hx hy => h.mul_mem x y hx hy
      one_mem' := h.one_mem }, rfl, ?_⟩
    exact (model_fg_iff L).1 h.fg
  · rintro ⟨S, rfl, hS⟩
    exact ⟨(model_fg_iff _).2 hS, S.one_mem, fun x y hx hy => S.mul_mem hx hy⟩

/-- **`Orders.IsOrder` = `CliffCases.IsOrder` + full rank**, for subrings of the model. -/
theorem isOrder_iff_model (S : Subring A) :
    IsOrder S ↔ CliffCases.IsOrder S.toAddSubgroup ∧ Algebra.adjoin ℚ (S : Set A) = ⊤ := by
  rw [model_isOrder_iff]
  constructor
  · intro h
    exact ⟨⟨S, rfl, h.1⟩, h.2⟩
  · rintro ⟨⟨S', hS', hfg⟩, h⟩
    rw [subring_ext_of_toAddSubgroup hS'] at hfg
    exact ⟨hfg, h⟩

/-- The model `A` has an order: the image of `𝒪₄` under `Φ`. -/
theorem isOrder_mapE_O4 : IsOrder (mapE Φ O4) := isOrder_mapE Φ O4_isOrder

/-- Consistency: the image of `𝒪₄` under `Φ` is the model lattice `O4L`. -/
theorem mapE_O4 : (mapE Φ O4).toAddSubgroup = O4L := by
  ext y
  change y ∈ mapE Φ O4 ↔ _
  rw [mem_mapE, mem_O4_iff, AlgEquiv.apply_symm_apply]

/-- **The two maximality notions agree.** `CliffCases.IsMaximalOrder L` (maximal among model
orders, which have no full-rank condition) holds iff `L` is the additive group of an
`Orders.IsMaximalOrder` subring. No extra hypothesis is needed: a model order that is maximal
is automatically of full rank (`exists_isOrder_ge`, using the order `Φ 𝒪₄`). -/
theorem model_isMaximalOrder_iff (L : AddSubgroup A) :
    CliffCases.IsMaximalOrder L ↔ ∃ S : Subring A, S.toAddSubgroup = L ∧ IsMaximalOrder S := by
  constructor
  · rintro ⟨hL, hmax⟩
    obtain ⟨S, rfl, hS⟩ := (model_isOrder_iff L).1 hL
    refine ⟨S, rfl, (isMaximalOrder_iff_maximal_fg isOrder_mapE_O4 S).2 ⟨hS, ?_⟩⟩
    intro S' hS' hle
    exact subring_ext_of_toAddSubgroup
      (hmax _ ((model_isOrder_iff _).2 ⟨S', rfl, hS'⟩) hle)
  · rintro ⟨S, rfl, hS⟩
    have hfg := ((isMaximalOrder_iff_maximal_fg isOrder_mapE_O4 S).1 hS)
    refine ⟨(model_isOrder_iff _).2 ⟨S, rfl, hfg.1⟩, fun L' hL' hle => ?_⟩
    obtain ⟨S', rfl, hS'⟩ := (model_isOrder_iff L').1 hL'
    rw [hfg.2 S' hS' hle]

/-- `Orders.IsOrder` on `K = Clf (sumSq 3)` through `Φ`. -/
theorem isOrder_iff_model_Φ (O : Subring K) :
    IsOrder O ↔ CliffCases.IsOrder (mapE Φ O).toAddSubgroup ∧
      Algebra.adjoin ℚ ((mapE Φ O : Subring A) : Set A) = ⊤ :=
  (isOrder_mapE_iff Φ O).symm.trans (isOrder_iff_model _)

/-- `Orders.IsMaximalOrder` on `K = Clf (sumSq 3)` is `CliffCases.IsMaximalOrder` of the
image under `Φ`. -/
theorem isMaximalOrder_iff_model_Φ (O : Subring K) :
    IsMaximalOrder O ↔ CliffCases.IsMaximalOrder (mapE Φ O).toAddSubgroup := by
  rw [model_isMaximalOrder_iff, ← isMaximalOrder_mapE_iff Φ O]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨S, hS, h⟩
    rwa [subring_ext_of_toAddSubgroup hS] at h

/-! #### The counterexample `ℤ · 1` -/

theorem bot_toAddSubgroup :
    (⊥ : Subring A).toAddSubgroup = AddSubgroup.closure (Set.range fun _ : Fin 1 => (1 : A)) := by
  rw [Set.range_const, ← AddSubgroup.zmultiples_eq_closure]
  ext x
  change x ∈ (⊥ : Subring A) ↔ _
  rw [Subring.mem_bot, AddSubgroup.mem_zmultiples_iff]
  simp

/-- `ℤ · 1` is a model order. -/
theorem bot_isModelOrder : CliffCases.IsOrder (⊥ : Subring A).toAddSubgroup :=
  (model_isOrder_iff _).2 ⟨⊥, rfl, (model_fg_iff _).1 ⟨1, _, bot_toAddSubgroup⟩⟩

/-- `ℤ · 1` is not an order in the sense of `Orders/Basic` (L2290): it does not have full
rank. -/
theorem bot_not_isOrder : ¬ IsOrder (⊥ : Subring A) := by
  rintro ⟨-, h⟩
  have hle : Algebra.adjoin ℚ ((⊥ : Subring A) : Set A) ≤ ⊥ := by
    rw [Algebra.adjoin_le_iff]
    rintro x hx
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hx
    exact Algebra.mem_bot.2 ⟨n, by simp⟩
  have hi1 : i1 ∈ (⊥ : Subalgebra ℚ A) := hle (h ▸ trivial)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hi1
  rw [algebraMap_A] at hr
  have := congrFun hr ⟨1, by norm_num⟩
  change r * (if (1 : ℕ) = 0 then (1 : ℚ) else 0) = 1 at this
  simp at this

/-- **Counterexample**: the two `IsOrder` notions genuinely differ. -/
theorem bot_model_not_basic :
    CliffCases.IsOrder (⊥ : Subring A).toAddSubgroup ∧ ¬ IsOrder (⊥ : Subring A) :=
  ⟨bot_isModelOrder, bot_not_isOrder⟩

end Model

end CliffAuto.Orders.OrderNotionsBridge
