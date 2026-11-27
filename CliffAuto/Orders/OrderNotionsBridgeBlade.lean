import CliffAuto.Orders.OrderNotionsBridge
import CliffAuto.CasesLarge.BladeUnitsBridge

/-!
# Bridge between the two `IsOrder` notions, for every blade model `Cl m g`

NIGHT-QUEUE item 15 (AUDIT-2026-11-13.md §6 gap 5). `Orders/OrderNotionsBridge.lean` relates

* `CliffAuto.Orders.IsOrder` (`Orders/Basic.lean`, the paper's L2290 with `F = ℚ`): a subring
  that is finitely generated over `ℤ` and whose `ℚ`-adjoin is `⊤`, and
* `CliffCases.IsOrder` (`CasesLarge/Model.lean`): a finitely generated additive subgroup of the
  blade model containing `1` and closed under the model product (no full-rank condition),

only for the 8-dimensional model `O4Euclidean.A = Cl 3 (-1,-1,-1)`. Here the model part is
proved for **every** `m` and every `g : Fin m → ℤ`, using the global `Ring`/`Algebra ℚ`
instances of `CasesLarge/BladeRing.lean` (whose fields are those of the per-file instances).
The abstract part of `OrderNotionsBridge` (`isMaximalOrder_iff_maximal_fg`, `isOrder_mapE_iff`,
…) is reused as is.

## Results (all for arbitrary `m`, `g`)

* `model_isOrder_iff`: `CliffCases.IsOrder L ↔ L` is the additive group of a subring of
  `Cl m g` that is finitely generated over `ℤ`.
* `isOrder_iff_model`: `Orders.IsOrder S ↔ CliffCases.IsOrder S ∧ adjoin ℚ S = ⊤`.
* `stdLat`, `stdLat_isOrder`, `stdOrder_isOrder`: the integral blade lattice
  `Λ₀ = ⊕ ℤ e_k = CliffCases.lat 1` is a model order and an `Orders.IsOrder` (this uses that
  `g` is `ℤ`-valued, so the structure constants `bladeCoef` are integers). This replaces the
  O4-specific order `Φ 𝒪₄` of the original file.
* `adjoin_eq_top_of_stdLat_le`: a subring containing `Λ₀` has full rank.
* `model_isMaximalOrder_iff`: `CliffCases.IsMaximalOrder L ↔ L` is the additive group of an
  `Orders.IsMaximalOrder` subring. No extra hypothesis.
* `isOrder_iff_model_equiv`, `isMaximalOrder_iff_model_equiv`: the same through any
  `ℚ`-algebra isomorphism `e : B ≃ₐ[ℚ] Cl m g`; in particular (`*_bladeEquiv`) for subrings of
  `Clf (wSumSq d)` through `bladeEquiv` when `g j = -d j`.
* `isOrder_orderImage_iff`, `isOrder_orderImage_of_stdLat_le`,
  `isMaximalOrder_orderImage_iff`: for a model order `L`, the image subring
  `BladeUnitsBridge.orderImage hd L hL ⊆ Clf (wSumSq d)` is an `Orders.IsOrder` iff `L` has
  full rank (automatic if `Λ₀ ≤ L`), and an `Orders.IsMaximalOrder` iff
  `CliffCases.IsMaximalOrder L`.
* `bot_model_not_basic` (hypothesis `0 < m`): `ℤ · 1` is a model order but not an
  `Orders.IsOrder`. For `m = 0` the model is `ℚ` and the counterexample fails, so the
  hypothesis is needed.

## Divergences from the O4 file

None in the statements of the model part, except that `bot_model_not_basic` carries the
hypothesis `0 < m`. The existence of an order (used for maximality) comes from `Λ₀` instead of
`Φ 𝒪₄`.

## AI statement

Written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in Claude Code as
a lean-auto subagent) on 2026-11-13, working for Taylor Dupuy. The proofs are AI-generated and
checked by the Lean kernel; no human has reviewed this file.
-/

namespace CliffAuto.Orders.OrderNotionsBridgeBlade

open CliffAuto.Orders CliffAuto.Orders.OrderNotionsBridge CliffCases.BladeModelBridge
open CliffCases.BladeUnitsBridge (orderSubring orderImage)

variable {m : ℕ} {g : Fin m → ℤ}

local notation "Cl" => CliffCases.Cl

/-! ### Model orders as finitely generated subrings -/

/-- The model's finite-generation condition is `AddSubgroup.FG`. -/
theorem model_fg_iff (L : AddSubgroup (Cl m g)) :
    (∃ (n : ℕ) (v : Fin n → Cl m g), L = AddSubgroup.closure (Set.range v)) ↔ L.FG := by
  rw [AddSubgroup.fg_iff]
  constructor
  · rintro ⟨n, v, rfl⟩
    exact ⟨_, rfl, Set.finite_range v⟩
  · rintro ⟨S, hS, hfin⟩
    obtain ⟨n, f, hf⟩ := hfin.fin_embedding
    exact ⟨n, f, by rw [hf, hS]⟩

theorem subring_ext_of_toAddSubgroup {S S' : Subring (Cl m g)}
    (h : S.toAddSubgroup = S'.toAddSubgroup) : S = S' := by
  ext x
  exact SetLike.ext_iff.1 h x

/-- **`CliffCases.IsOrder` is "finitely generated subring"**, for every blade model: an
additive subgroup `L ⊆ Cl m g` is a `CliffCases.IsOrder` iff it is the additive group of a
subring that is finitely generated over `ℤ`. -/
theorem model_isOrder_iff (L : AddSubgroup (Cl m g)) :
    CliffCases.IsOrder L ↔ ∃ S : Subring (Cl m g), S.toAddSubgroup = L ∧ S.toAddSubgroup.FG := by
  constructor
  · intro h
    exact ⟨orderSubring L h, rfl, (model_fg_iff L).1 h.fg⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨(model_fg_iff _).2 hS, S.one_mem, fun x y hx hy => S.mul_mem hx hy⟩

/-- **`Orders.IsOrder` = `CliffCases.IsOrder` + full rank**, for subrings of any blade model
`Cl m g`. -/
theorem isOrder_iff_model (S : Subring (Cl m g)) :
    IsOrder S ↔ CliffCases.IsOrder S.toAddSubgroup ∧
      Algebra.adjoin ℚ (S : Set (Cl m g)) = ⊤ := by
  rw [model_isOrder_iff]
  constructor
  · intro h
    exact ⟨⟨S, rfl, h.1⟩, h.2⟩
  · rintro ⟨⟨S', hS', hfg⟩, h⟩
    rw [subring_ext_of_toAddSubgroup hS'] at hfg
    exact ⟨hfg, h⟩

/-- For a model order `L`, its subring is an `Orders.IsOrder` iff `L` has full rank. -/
theorem isOrder_orderSubring_iff (L : AddSubgroup (Cl m g)) (hL : CliffCases.IsOrder L) :
    IsOrder (orderSubring L hL) ↔ Algebra.adjoin ℚ (L : Set (Cl m g)) = ⊤ := by
  rw [isOrder_iff_model]
  exact ⟨fun h => h.2, fun h => ⟨hL, h⟩⟩

/-! ### The integral blade lattice `Λ₀ = ⊕ ℤ e_k` -/

variable (m g) in
/-- The integral blade lattice `Λ₀ = ⊕ₖ ℤ e_k = CliffCases.lat 1` of `Cl m g`. -/
abbrev stdLat : AddSubgroup (Cl m g) :=
  CliffCases.lat (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ)

theorem mk_one_row (k : Fin (2 ^ m)) :
    (CliffCases.Cl.mk ((1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℚ) k) : Cl m g) =
      CliffCases.Cl.blade k.val := by
  funext j
  simp only [CliffCases.Cl.mk, CliffCases.Cl.blade, Matrix.one_apply, Fin.val_inj, eq_comm]

theorem blade_mem_stdLat (k : Fin (2 ^ m)) :
    (CliffCases.Cl.blade k.val : Cl m g) ∈ stdLat m g :=
  mk_one_row (g := g) k ▸ CliffCases.row_mem_lat _ k

/-- `Λ₀` is a model order, for every `m` and `g` (the structure constants are integers). -/
theorem stdLat_isOrder : CliffCases.IsOrder (stdLat m g) where
  fg := ⟨2 ^ m, _, rfl⟩
  one_mem := by
    have := blade_mem_stdLat (g := g) ⟨0, Nat.two_pow_pos m⟩
    rwa [CliffCases.Cl.blade_zero_eq_one] at this
  mul_mem x y hx hy := by
    refine CliffCases.lat_mul_mem _ (fun i j => ?_) hx hy
    rw [mk_one_row, mk_one_row, CliffCases.blade_mul_blade, CliffCases.bladeCoef,
      Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (blade_mem_stdLat _) _

/-- A subring containing `Λ₀` has full rank. -/
theorem adjoin_eq_top_of_stdLat_le {S : Set (Cl m g)} (h : (stdLat m g : Set (Cl m g)) ⊆ S) :
    Algebra.adjoin ℚ S = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  have hx : x ∈ Submodule.span ℚ (Set.range (bladeBasisCl g)) := by
    rw [(bladeBasisCl g).span_eq]; trivial
  rw [← Subalgebra.mem_toSubmodule]
  refine (Submodule.span_le.2 ?_) hx
  rintro _ ⟨k, rfl⟩
  rw [bladeBasisCl_apply]
  exact Algebra.subset_adjoin (h (blade_mem_stdLat k))

variable (m g) in
/-- `Λ₀` as a subring. -/
def stdOrder : Subring (Cl m g) := orderSubring (stdLat m g) stdLat_isOrder

/-- **Every blade model has an order** (in the sense of `Orders/Basic`): `Λ₀`. -/
theorem stdOrder_isOrder : IsOrder (stdOrder m g) :=
  (isOrder_orderSubring_iff _ _).2 (adjoin_eq_top_of_stdLat_le subset_rfl)

/-! ### Maximal orders -/

/-- **The two maximality notions agree**, for every blade model: `CliffCases.IsMaximalOrder L`
holds iff `L` is the additive group of an `Orders.IsMaximalOrder` subring. No extra hypothesis:
maximality forces full rank (`exists_isOrder_ge`, with the order `Λ₀`). -/
theorem model_isMaximalOrder_iff (L : AddSubgroup (Cl m g)) :
    CliffCases.IsMaximalOrder L ↔
      ∃ S : Subring (Cl m g), S.toAddSubgroup = L ∧ IsMaximalOrder S := by
  constructor
  · rintro ⟨hL, hmax⟩
    obtain ⟨S, rfl, hS⟩ := (model_isOrder_iff L).1 hL
    refine ⟨S, rfl, (isMaximalOrder_iff_maximal_fg stdOrder_isOrder S).2 ⟨hS, ?_⟩⟩
    intro S' hS' hle
    exact subring_ext_of_toAddSubgroup
      (hmax _ ((model_isOrder_iff _).2 ⟨S', rfl, hS'⟩) hle)
  · rintro ⟨S, rfl, hS⟩
    have hfg := (isMaximalOrder_iff_maximal_fg stdOrder_isOrder S).1 hS
    refine ⟨(model_isOrder_iff _).2 ⟨S, rfl, hfg.1⟩, fun L' hL' hle => ?_⟩
    obtain ⟨S', rfl, hS'⟩ := (model_isOrder_iff L').1 hL'
    rw [hfg.2 S' hS' hle]

/-- For a model order `L`: `Orders.IsMaximalOrder` of its subring iff
`CliffCases.IsMaximalOrder L`. -/
theorem isMaximalOrder_orderSubring_iff (L : AddSubgroup (Cl m g)) (hL : CliffCases.IsOrder L) :
    IsMaximalOrder (orderSubring L hL) ↔ CliffCases.IsMaximalOrder L := by
  rw [model_isMaximalOrder_iff]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨S, hS, h⟩
    have : S = orderSubring L hL := subring_ext_of_toAddSubgroup hS
    rwa [this] at h

/-! ### Transport through an algebra isomorphism (e.g. `bladeEquiv`) -/

section Transport

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- `Orders.IsOrder` on `B` through `e : B ≃ₐ[ℚ] Cl m g`. -/
theorem isOrder_iff_model_equiv (e : B ≃ₐ[ℚ] Cl m g) (O : Subring B) :
    IsOrder O ↔ CliffCases.IsOrder (mapE e O).toAddSubgroup ∧
      Algebra.adjoin ℚ ((mapE e O : Subring (Cl m g)) : Set (Cl m g)) = ⊤ :=
  (isOrder_mapE_iff e O).symm.trans (isOrder_iff_model _)

/-- `Orders.IsMaximalOrder` on `B` is `CliffCases.IsMaximalOrder` of the image under
`e : B ≃ₐ[ℚ] Cl m g`. -/
theorem isMaximalOrder_iff_model_equiv (e : B ≃ₐ[ℚ] Cl m g) (O : Subring B) :
    IsMaximalOrder O ↔ CliffCases.IsMaximalOrder (mapE e O).toAddSubgroup := by
  rw [model_isMaximalOrder_iff, ← isMaximalOrder_mapE_iff e O]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨S, hS, h⟩
    rwa [subring_ext_of_toAddSubgroup hS] at h

variable {d : Fin m → ℚ}

/-- `Orders.IsOrder` on `Clf (wSumSq d)` through `(bladeEquiv g d hd).symm`, when
`g j = -d j`. -/
theorem isOrder_iff_model_bladeEquiv (hd : ∀ j, (g j : ℚ) = -d j)
    (O : Subring (CliffAuto.Clifford.Clf (CliffAuto.Clifford.wSumSq d))) :
    IsOrder O ↔ CliffCases.IsOrder (mapE (bladeEquiv g d hd).symm O).toAddSubgroup ∧
      Algebra.adjoin ℚ ((mapE (bladeEquiv g d hd).symm O : Subring (Cl m g)) : Set (Cl m g)) =
        ⊤ :=
  isOrder_iff_model_equiv _ O

/-- `Orders.IsMaximalOrder` on `Clf (wSumSq d)` through `(bladeEquiv g d hd).symm`. -/
theorem isMaximalOrder_iff_model_bladeEquiv (hd : ∀ j, (g j : ℚ) = -d j)
    (O : Subring (CliffAuto.Clifford.Clf (CliffAuto.Clifford.wSumSq d))) :
    IsMaximalOrder O ↔
      CliffCases.IsMaximalOrder (mapE (bladeEquiv g d hd).symm O).toAddSubgroup :=
  isMaximalOrder_iff_model_equiv _ O

theorem orderImage_eq_mapE (hd : ∀ j, (g j : ℚ) = -d j) (L : AddSubgroup (Cl m g))
    (hL : CliffCases.IsOrder L) :
    orderImage hd L hL = mapE (bladeEquiv g d hd) (orderSubring L hL) := rfl

/-- **The image subring `orderImage` of a model order `L` is an `Orders.IsOrder` iff `L` has
full rank.** -/
theorem isOrder_orderImage_iff (hd : ∀ j, (g j : ℚ) = -d j) (L : AddSubgroup (Cl m g))
    (hL : CliffCases.IsOrder L) :
    IsOrder (orderImage hd L hL) ↔ Algebra.adjoin ℚ (L : Set (Cl m g)) = ⊤ := by
  rw [orderImage_eq_mapE, isOrder_mapE_iff, isOrder_orderSubring_iff]

/-- A model order containing `Λ₀` has an `orderImage` that is an `Orders.IsOrder`. -/
theorem isOrder_orderImage_of_stdLat_le (hd : ∀ j, (g j : ℚ) = -d j)
    {L : AddSubgroup (Cl m g)} (hL : CliffCases.IsOrder L) (hle : stdLat m g ≤ L) :
    IsOrder (orderImage hd L hL) :=
  (isOrder_orderImage_iff hd L hL).2 (adjoin_eq_top_of_stdLat_le hle)

/-- **`orderImage` is an `Orders.IsMaximalOrder` iff `L` is a `CliffCases.IsMaximalOrder`.** -/
theorem isMaximalOrder_orderImage_iff (hd : ∀ j, (g j : ℚ) = -d j) (L : AddSubgroup (Cl m g))
    (hL : CliffCases.IsOrder L) :
    IsMaximalOrder (orderImage hd L hL) ↔ CliffCases.IsMaximalOrder L := by
  rw [orderImage_eq_mapE, isMaximalOrder_mapE_iff, isMaximalOrder_orderSubring_iff]

end Transport

/-! ### The counterexample `ℤ · 1` (needs `0 < m`) -/

theorem bot_toAddSubgroup :
    (⊥ : Subring (Cl m g)).toAddSubgroup =
      AddSubgroup.closure (Set.range fun _ : Fin 1 => (1 : Cl m g)) := by
  rw [Set.range_const, ← AddSubgroup.zmultiples_eq_closure]
  ext x
  change x ∈ (⊥ : Subring (Cl m g)) ↔ _
  rw [Subring.mem_bot, AddSubgroup.mem_zmultiples_iff]
  simp

/-- `ℤ · 1` is a model order, for every `m` and `g`. -/
theorem bot_isModelOrder : CliffCases.IsOrder (⊥ : Subring (Cl m g)).toAddSubgroup :=
  (model_isOrder_iff _).2 ⟨⊥, rfl, (model_fg_iff _).1 ⟨1, _, bot_toAddSubgroup⟩⟩

/-- For `0 < m`, `ℤ · 1` is not an order in the sense of `Orders/Basic` (L2290). -/
theorem bot_not_isOrder (hm : 0 < m) : ¬ IsOrder (⊥ : Subring (Cl m g)) := by
  rintro ⟨-, h⟩
  have hle : Algebra.adjoin ℚ ((⊥ : Subring (Cl m g)) : Set (Cl m g)) ≤ ⊥ := by
    rw [Algebra.adjoin_le_iff]
    rintro x hx
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hx
    exact Algebra.mem_bot.2 ⟨n, by simp⟩
  have hgen : (CliffCases.Cl.gen 0 : Cl m g) ∈ (⊥ : Subalgebra ℚ (Cl m g)) := hle (h ▸ trivial)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hgen
  rw [CliffCases.Cl.algebraMap_eq] at hr
  have h1 : 1 < 2 ^ m := Nat.one_lt_two_pow hm.ne'
  have := congrFun hr ⟨1, h1⟩
  change r * (if (1 : ℕ) = 0 then (1 : ℚ) else 0) = (if (1 : ℕ) = 2 ^ 0 then 1 else 0) at this
  simp at this

/-- **Counterexample** (for `0 < m`): the two `IsOrder` notions genuinely differ on `Cl m g`. -/
theorem bot_model_not_basic (hm : 0 < m) :
    CliffCases.IsOrder (⊥ : Subring (Cl m g)).toAddSubgroup ∧ ¬ IsOrder (⊥ : Subring (Cl m g)) :=
  ⟨bot_isModelOrder, bot_not_isOrder hm⟩

end CliffAuto.Orders.OrderNotionsBridgeBlade
