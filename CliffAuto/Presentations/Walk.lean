/-
Copyright (c) 2026. Formalization by an AI agent (Claude Opus 5.5, Claude Code)
working for Taylor Dupuy. Not human-reviewed.
-/
import Mathlib

/-!
# Walks in the tessellation graph (`prop:walk`)

Abstract version of §8 ("Generators and Relations for PSL₂(O)") of the auto tex
`cliff-revised-revision-01-auto.tex`: Setup (as revised by D2 E1), Notation of
§"Finite Generation" (facets `F_1, …, F_m`, renamed `n → m` per D43), the definition
of walk and route (~L5320), and Proposition `prop:walk` (~L5394).

The geometry (hyperbolic space, convex polyhedra, dimension of facets) is abstracted
away: a group `Γ` acts on a type `X`, the closed tile is a set `D̄ ⊆ X`, the tiles are
the translates `g • D̄`, and the subdivided facets are `F i = D̄ ∩ γ i • D̄`.
The two geometric inputs used by the proof are recorded as fields of `TileSetup`:
* `free`: `g • D̄ = h • D̄ → g = h` (from Definition `defn:fundamentalDomain`; this is
  what makes `γ_T` "the unique element with `γ_T D = T`" well defined);
* `borders`: the only tiles containing a subdivided facet `F i` are `D̄` and `γ i • D̄`
  (Remark `rem:subdivide-facets`, from Proposition `prop:good-neighbours`).
-/

namespace CliffAuto.Presentations

open Pointwise

/-- Abstract tiling data of the §8 Setup/Notation: closed tile `D̄ = tile`, side-pairing
elements `γ_i = side i` and subdivided facets `F_i = facet i`, `i ∈ {1,…,m}` (indexed by
`Fin m`). -/
structure TileSetup (Γ X : Type*) [Group Γ] [MulAction Γ X] (m : ℕ) where
  /-- The closed fundamental tile `D̄`. -/
  tile : Set X
  /-- The side-pairing elements `γ_i`, with `γ_i D = N_i`. -/
  side : Fin m → Γ
  /-- The subdivided facets `F_i`. -/
  facet : Fin m → Set X
  /-- `F_i = D̄ ∩ γ_i D̄` (Remark `rem:subdivide-facets`). -/
  facet_eq : ∀ i, facet i = tile ∩ side i • tile
  /-- A tile determines its group element (fundamental domain). -/
  free : ∀ g h : Γ, g • tile = h • tile → g = h
  /-- `D̄ ∩ γ_i D̄` borders only the tiles `D̄` and `γ_i D̄` (Remark `rem:subdivide-facets`). -/
  borders : ∀ (i : Fin m) (h : Γ), facet i ⊆ h • tile → h • tile = tile ∨ h • tile = side i • tile

namespace TileSetup

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] {m : ℕ} (S : TileSetup Γ X m)

/-- `T` is a tile: `T = g • D̄` for some `g ∈ Γ`. -/
def IsTile (T : Set X) : Prop := ∃ g : Γ, g • S.tile = T

open Classical in
/-- `γ_T`, the unique element with `γ_T D = T` (junk value `1` if `T` is not a tile). -/
noncomputable def gammaT (T : Set X) : Γ :=
  if h : S.IsTile T then h.choose else 1

/-- `F_{i,T} = γ_T F_i`. -/
noncomputable def facetAt (i : Fin m) (T : Set X) : Set X := S.gammaT T • S.facet i

/-- `T` and `T'` are adjacent (distinct) tiles sharing the facet `F_{i,T}`. -/
def SharesFacet (i : Fin m) (T T' : Set X) : Prop :=
  T ≠ T' ∧ S.facetAt i T ⊆ T ∩ T'

/-- `T_0, …, T_r` is a walk with route `a_1, …, a_r` (`a k` for `1 ≤ k ≤ r`; values of
`T`, `a` outside these ranges are irrelevant): every `T_k` is a tile and `T_{k-1}`, `T_k`
share the facet `F_{a_k, T_{k-1}}`. -/
def IsWalkWithRoute (T : ℕ → Set X) (r : ℕ) (a : ℕ → Fin m) : Prop :=
  (∀ k ≤ r, S.IsTile (T k)) ∧ ∀ k, 1 ≤ k → k ≤ r → S.SharesFacet (a k) (T (k - 1)) (T k)

/-- The word `γ_{a_1} ⋯ γ_{a_r}`. -/
def routeWord (a : ℕ → Fin m) (r : ℕ) : Γ :=
  ((List.range r).map fun j => S.side (a (j + 1))).prod

lemma gammaT_smul_tile (g : Γ) : S.gammaT (g • S.tile) = g := by
  classical
  have h : S.IsTile (g • S.tile) := ⟨g, rfl⟩
  unfold gammaT
  simp only [h, ↓reduceDIte]
  exact S.free _ _ h.choose_spec

lemma routeWord_succ (a : ℕ → Fin m) (k : ℕ) :
    S.routeWord a (k + 1) = S.routeWord a k * S.side (a (k + 1)) := by
  simp [routeWord, List.range_succ]

/-- One basic step: the tile across `F_{i, w D̄}` from `w D̄` is `w γ_i D̄`. -/
lemma step {w : Γ} {i : Fin m} {T' : Set X} (hT' : S.IsTile T')
    (hs : S.SharesFacet i (w • S.tile) T') : T' = (w * S.side i) • S.tile := by
  obtain ⟨h, rfl⟩ := hT'
  obtain ⟨hne, hsub⟩ := hs
  rw [facetAt, gammaT_smul_tile] at hsub
  have e : h • S.tile = w • ((w⁻¹ * h) • S.tile) := by rw [smul_smul, mul_inv_cancel_left]
  have h1 : S.facet i ⊆ (w⁻¹ * h) • S.tile := by
    rw [← Set.smul_set_subset_smul_set_iff (a := w), ← e]
    exact hsub.trans Set.inter_subset_right
  rcases S.borders i _ h1 with h2 | h2
  · exact absurd (by rw [e, h2]) hne
  · rw [e, h2, smul_smul]

/-- **Proposition `prop:walk`** (auto tex, label `prop:walk`, ~line 5394):
"Let `D = T_0, …, T_r` be a walk with route `a_1, …, a_r`. Then
`T_r = γ_{a_1} ⋯ γ_{a_r} D`."

Divergences: (1) the setting is abstract (`TileSetup`): the geometric facts used —
uniqueness of `γ_T` and that a subdivided facet `D̄ ∩ γ_i D̄` borders only `D̄` and
`γ_i D̄` (Remark `rem:subdivide-facets` / Prop. `prop:good-neighbours`) — are fields of
the structure rather than derived from the hyperbolic Setup; (2) tiles are the closed
translates `g • D̄`, so `D` in the statement is read as the closed tile `D̄`;
(3) "share a facet" is read as "distinct tiles both containing `F_{a_i,T_{i-1}}`"
(edges of the tessellation graph join distinct tiles); (4) the walk and route are
`ℕ`-indexed sequences of which only `T_0, …, T_r` and `a_1, …, a_r` are used. -/
theorem prop_walk {T : ℕ → Set X} {r : ℕ} {a : ℕ → Fin m}
    (h0 : T 0 = S.tile) (hw : S.IsWalkWithRoute T r a) :
    T r = S.routeWord a r • S.tile := by
  obtain ⟨htile, hstep⟩ := hw
  suffices ∀ k ≤ r, T k = S.routeWord a k • S.tile from this r le_rfl
  intro k
  induction k with
  | zero => intro _; simp [routeWord, h0]
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hs := hstep (k + 1) (Nat.succ_pos k) hk
    simp only [Nat.add_sub_cancel, hprev] at hs
    rw [S.routeWord_succ]
    exact S.step (htile _ hk) hs

end TileSetup

end CliffAuto.Presentations
