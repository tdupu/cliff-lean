/-
Copyright (c) 2026. Formalization by an AI agent (Claude Opus 5.5, Claude Code)
working for Taylor Dupuy. Not human-reviewed.
-/
import CliffAuto.Presentations.Walk
import CliffAuto.Presentations.Switch

/-!
# Good neighbours (`prop:good-neighbours`)

Abstract version of Proposition `prop:good-neighbours` (auto tex
`cliff-revised-revision-01-auto.tex`, §8 "Generators and Relations", ~line 5264) and of
the consequence drawn from it in Remark `rem:subdivide-facets` (~line 5283):
a subdivided facet `D̄ ∩ γ D̄` borders only the tiles `D̄` and `γ D̄`.

## The abstract setting

The Setup of §8 (as revised by D2 E1, ~line 5247) takes `E = ℍ^{n+1}`, `Γ` acting
properly discontinuously by isometries, `D` an open fundamental domain
(`defn:fundamentalDomain`) whose closure `D̄` is a convex geodesic polyhedron, with
locally finite tiles. Here:

* `E` is a real normed space (in the Klein model, geodesic polyhedra and geodesic
  hyperplanes are Euclidean ones, and the proof is local), `Γ` acts by homeomorphisms
  (`ContinuousConstSMul`);
* `TilingSetup` records the open fundamental domain `D`, together with
  `interior D̄ = D` (true since `D̄` is a convex body with interior `D`);
* local finiteness of the tiles `g • D̄` is a separate hypothesis `hlf` of every theorem
  (it is being proved in `CliffAuto/Domains/Finiteness.lean`);
* the polyhedral notions are replaced by their local content at a point `P`:
  - "`P` is a point of a facet of `T` that is not in a face of codimension 2" is
    `IsFacetPoint T P`: near `P`, `T` is a closed half-space `{ℓ ≤ ℓ P}`;
  - "`P` is not in any face of codimension 2 of any tile" is `IsRegular`: every tile
    containing `P` has `P` as an interior point or as a facet point.
  For a convex polyhedron with nonempty interior these are equivalent to the printed
  notions (a point of the polyhedron is interior, in the relative interior of exactly
  one facet, where the polyhedron is locally a half-space, or in a face of codimension
  at least 2, where it is not).
* "`T ∩ T'` has dimension `n`" is read as: `T ∩ T'` contains a neighbourhood of `P` in
  the hyperplane `{ℓ = ℓ P}` (this is what the printed proof shows).
-/

namespace CliffAuto.Presentations

open Pointwise Topology Filter Set

/-- Abstract §8 Setup: an open fundamental domain `D` (`defn:fundamentalDomain`) for an
action of `Γ` on a real normed space `E`, whose closure has interior `D`. -/
structure TilingSetup (Γ E : Type*) [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction Γ E] where
  /-- The open fundamental domain. -/
  D : Set E
  nonempty_D : D.Nonempty
  /-- `interior D̄ = D` (`D̄` is a convex polyhedron with interior `D`). -/
  interior_closure : interior (closure D) = D
  /-- `E = ⋃ γ, γ • D̄`. -/
  cover : ∀ x : E, ∃ g : Γ, x ∈ g • closure D
  /-- If `g • d ∈ D` for some `d ∈ D` then `g = 1`. -/
  fund : ∀ (g : Γ) (d : E), d ∈ D → g • d ∈ D → g = 1

/-- `C` is, near `P`, the closed half-space `{x | ℓ x ≤ ℓ P}` (`ℓ ≠ 0`): `P` lies in the
relative interior of a facet of `C`, with outward normal functional `ℓ`, and in no face
of codimension 2 of `C`. -/
def IsHalfSpaceAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (P : E) (ℓ : E →L[ℝ] ℝ) : Prop :=
  ℓ ≠ 0 ∧ ∃ U ∈ 𝓝 P, U ∩ C = U ∩ {x | ℓ x ≤ ℓ P}

/-- `P` is a point of a facet of `C` not lying in a face of codimension 2 of `C`. -/
def IsFacetPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (P : E) : Prop :=
  ∃ ℓ : E →L[ℝ] ℝ, IsHalfSpaceAt C P ℓ

namespace TilingSetup

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction Γ E] [ContinuousConstSMul Γ E] (S : TilingSetup Γ E)

/-- The closed tile `g • D̄`. -/
abbrev tile (g : Γ) : Set E := g • closure S.D

/-- `P` is in no face of codimension 2 of any tile: every tile containing `P` has `P` in
its interior or in the relative interior of one of its facets. -/
def IsRegular (P : E) : Prop :=
  ∀ g : Γ, P ∈ S.tile g → P ∈ interior (S.tile g) ∨ IsFacetPoint (S.tile g) P

lemma isClosed_tile (g : Γ) : IsClosed (S.tile g) := by
  rw [tile, ← closure_smul]; exact isClosed_closure

lemma interior_tile (g : Γ) : interior (S.tile g) = g • S.D := by
  rw [tile, interior_smul, S.interior_closure]

lemma tile_eq_closure (g : Γ) : S.tile g = closure (g • S.D) := by
  rw [tile, closure_smul]

/-- Interiors of distinct tiles are disjoint. -/
lemma tile_eq_of_mem_interior {g h : Γ} {x : E} (hg : x ∈ interior (S.tile g))
    (hh : x ∈ interior (S.tile h)) : S.tile g = S.tile h := by
  rw [interior_tile] at hg hh
  obtain ⟨d, hd, rfl⟩ := hg
  obtain ⟨d', hd', e⟩ := hh
  simp only at e
  have : (h⁻¹ * g) • d ∈ S.D := by rw [mul_smul, ← e, inv_smul_smul]; exact hd'
  have := S.fund _ _ hd this
  rw [inv_mul_eq_one] at this
  rw [this]

lemma smul_D_eq_of_tile_eq {g h : Γ} (e : S.tile g = S.tile h) : g • S.D = h • S.D := by
  rw [← interior_tile, ← interior_tile, e]

lemma eq_of_tile_eq {g h : Γ} (e : S.tile g = S.tile h) : g = h := by
  obtain ⟨d, hd⟩ := S.nonempty_D
  have e' := S.smul_D_eq_of_tile_eq e
  have : g • d ∈ h • S.D := e' ▸ Set.smul_mem_smul_set hd
  obtain ⟨d', hd', h'⟩ := this
  simp only at h'
  have : (h⁻¹ * g) • d ∈ S.D := by rw [mul_smul, ← h', inv_smul_smul]; exact hd'
  have := S.fund _ _ hd this
  rwa [inv_mul_eq_one, eq_comm] at this

end TilingSetup

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_pos_add_smul_mem {O : Set E} {x : E} (hO : O ∈ 𝓝 x) (v : E) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ O := by
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ O :=
    (hc.eventually hO).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨t, ht', ht⟩

/-- If `ℓ w < 0 → 0 ≤ ℓ' w` for all `w` (the open half-spaces `{ℓ < 0}` and `{ℓ' < 0}`
are disjoint) and `ℓ ≠ 0`, then `0 ≤ ℓ w → ℓ' w ≤ 0`. -/
lemma opposite_halfspaces {ℓ ℓ' : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (h : ∀ w, ℓ w < 0 → 0 ≤ ℓ' w) (w : E) (hw : 0 ≤ ℓ w) : ℓ' w ≤ 0 := by
  by_contra hpos
  push Not at hpos
  -- `ℓ' (-w) < 0` forces `ℓ (-w) ≥ 0`, so `ℓ w = 0`.
  have h0 : ℓ w = 0 := by
    by_contra hne
    have : ℓ (-w) < 0 := by rw [map_neg]; exact neg_neg_of_pos (lt_of_le_of_ne hw (Ne.symm hne))
    have := h _ this
    rw [map_neg] at this
    linarith
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra hc; push Not at hc; exact hℓ (ContinuousLinearMap.ext hc)
  set v := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by simp [v, hu]
  set ε := ℓ' w / (2 * (|ℓ' v| + 1))
  have hε : 0 < ε := div_pos hpos (by positivity)
  have hlt : ℓ (-w - ε • v) < 0 := by simp [h0, hv, hε]
  have := h _ hlt
  simp only [map_sub, map_neg, map_smul, smul_eq_mul] at this
  have hb : ε * -|ℓ' v| ≤ ε * ℓ' v := mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
  have hεe : ε * (|ℓ' v| + 1) = ℓ' w / 2 := by
    simp only [ε]; field_simp
  nlinarith

end Helpers

namespace TilingSetup

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction Γ E] [ContinuousConstSMul Γ E] (S : TilingSetup Γ E)

/-- **Proposition `prop:good-neighbours`** (auto tex, label `prop:good-neighbours`,
~line 5264): "Let `P` be a point of a facet of a tile `T` that is not in any face of
codimension 2 of any tile. Then a sufficiently small neighborhood of `P` contains points
of exactly two tiles, `T` and a tile `T'`, and `T ∩ T'` has dimension `n`."

Here `T = g₀ • D̄`, `T' = g₁ • D̄`.

Divergences: (1) abstract setting (`TilingSetup`, see the module docstring): `E` is a
real normed space instead of `ℍ^{n+1}` and the convex-polyhedron hypothesis enters only
through `interior D̄ = D`, `IsFacetPoint` and `IsRegular`, which are the local
characterizations of "point of a facet, not in a codimension-2 face"; (2) local
finiteness of the tiles is the hypothesis `hlf`; (3) "dimension `n`" is read as "contains
a neighbourhood of `P` in the facet hyperplane `{ℓ = ℓ P}` of `T`"; (4) "sufficiently
small neighborhood" is: every neighbourhood of `P` inside some fixed neighbourhood `V`;
(5) tiles are the closed translates `g • D̄`. -/
theorem prop_good_neighbours (hlf : LocallyFinite fun g : Γ => S.tile g)
    {g₀ : Γ} {P : E} {ℓ : E →L[ℝ] ℝ} (hP : IsHalfSpaceAt (S.tile g₀) P ℓ)
    (hreg : S.IsRegular P) :
    ∃ g₁ : Γ, S.tile g₁ ≠ S.tile g₀ ∧
      (∃ V ∈ 𝓝 P, ∀ V' ∈ 𝓝 P, V' ⊆ V → ∀ g : Γ,
        (S.tile g ∩ V').Nonempty ↔ (S.tile g = S.tile g₀ ∨ S.tile g = S.tile g₁)) ∧
      ∃ W ∈ 𝓝 P, W ∩ {x | ℓ x = ℓ P} ⊆ S.tile g₀ ∩ S.tile g₁ := by
  obtain ⟨hℓ, U₁, hU₁, hU₁e⟩ := hP
  -- `U₀`: only tiles containing `P` meet `U₀` (local finiteness).
  have hU₀ := hlf.eventually_subset S.isClosed_tile P
  set U₀ := {y | {i | y ∈ S.tile i} ⊆ {i | P ∈ S.tile i}}
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra hc; push Not at hc; exact hℓ (ContinuousLinearMap.ext hc)
  set v := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by simp [v, hu]
  have hTmem : ∀ x ∈ U₁, ℓ x ≤ ℓ P → x ∈ S.tile g₀ := fun x hx hx' =>
    ((hU₁e ▸ (⟨hx, hx'⟩ : x ∈ U₁ ∩ {x | ℓ x ≤ ℓ P})) : x ∈ U₁ ∩ S.tile g₀).2
  have hTnot : ∀ x ∈ U₁, ℓ P < ℓ x → x ∉ S.tile g₀ := by
    intro x hx hx' hxT
    have : x ∈ U₁ ∩ {x | ℓ x ≤ ℓ P} := hU₁e ▸ (⟨hx, hxT⟩ : x ∈ U₁ ∩ S.tile g₀)
    exact absurd this.2 (not_le.mpr hx')
  -- interior points of `T` on the inner side
  have hTint : ∀ N ⊆ U₁, ∀ x ∈ interior N, ℓ x < ℓ P → x ∈ interior (S.tile g₀) := by
    intro N hN x hx hx'
    refine interior_maximal (t := interior N ∩ {y | ℓ y < ℓ P}) ?_
      (isOpen_interior.inter (isOpen_lt ℓ.continuous continuous_const)) ⟨hx, hx'⟩
    rintro y ⟨hy, hy'⟩
    exact hTmem y (hN (interior_subset hy)) hy'.le
  set N₁ := U₀ ∩ U₁
  have hN₁ : N₁ ∈ 𝓝 P := inter_mem hU₀ hU₁
  -- Step 1: a second tile `T' = g₁ • D̄` containing points on the outer side.
  obtain ⟨t, ht, htm⟩ := exists_pos_add_smul_mem (interior_mem_nhds.mpr hN₁) v
  set x := P + t • v
  have hxl : ℓ P < ℓ x := by simp [x, hv, ht]
  obtain ⟨g₁, hg₁⟩ := S.cover x
  have hxN : x ∈ N₁ := interior_subset htm
  have hPg₁ : P ∈ S.tile g₁ := hxN.1 hg₁
  have hne : S.tile g₁ ≠ S.tile g₀ := fun e => hTnot x hxN.2 hxl (e ▸ hg₁)
  have hdisj : ∀ y, y ∈ interior (S.tile g₀) → y ∉ interior (S.tile g₁) :=
    fun y h0 h1 => hne (S.tile_eq_of_mem_interior h1 h0)
  -- Step 2: `P` is not interior to `T'`, hence it is a facet point of `T'`.
  have hPnint : P ∉ interior (S.tile g₁) := by
    intro hPi
    have hM : interior (S.tile g₁) ∩ interior U₁ ∈ 𝓝 P :=
      inter_mem (isOpen_interior.mem_nhds hPi) (interior_mem_nhds.mpr hU₁)
    obtain ⟨s, hs, hsm⟩ := exists_pos_add_smul_mem hM (-v)
    have hl : ℓ (P + s • -v) < ℓ P := by simp [hv, hs]
    exact hdisj _ (hTint U₁ subset_rfl _ hsm.2 hl) hsm.1
  obtain ⟨ℓ', hℓ', U₂, hU₂, hU₂e⟩ := (hreg g₁ hPg₁).resolve_left hPnint
  have hT'mem : ∀ y ∈ U₂, ℓ' y ≤ ℓ' P → y ∈ S.tile g₁ := fun y hy hy' =>
    ((hU₂e ▸ (⟨hy, hy'⟩ : y ∈ U₂ ∩ {x | ℓ' x ≤ ℓ' P})) : y ∈ U₂ ∩ S.tile g₁).2
  -- Step 3: the two half-spaces are opposite.
  have hopp0 : ∀ w, ℓ w < 0 → 0 ≤ ℓ' w := by
    intro w hw
    by_contra hw'
    push Not at hw'
    have hM : interior U₁ ∩ interior U₂ ∈ 𝓝 P :=
      inter_mem (interior_mem_nhds.mpr hU₁) (interior_mem_nhds.mpr hU₂)
    obtain ⟨s, hs, hsm⟩ := exists_pos_add_smul_mem hM w
    have h1 : P + s • w ∈ interior (S.tile g₀) :=
      hTint U₁ subset_rfl _ hsm.1 (by simp [mul_neg_of_pos_of_neg hs hw])
    have h2 : P + s • w ∈ interior (S.tile g₁) := by
      refine interior_maximal (t := interior U₂ ∩ {y | ℓ' y < ℓ' P}) ?_
        (isOpen_interior.inter (isOpen_lt ℓ'.continuous continuous_const))
        ⟨hsm.2, by simp [mul_neg_of_pos_of_neg hs hw']⟩
      rintro y ⟨hy, hy'⟩
      exact hT'mem y (interior_subset hy) hy'.le
    exact hdisj _ h1 h2
  have hopp := opposite_halfspaces hℓ hopp0
  have hT'side : ∀ y ∈ U₂, ℓ P ≤ ℓ y → y ∈ S.tile g₁ := by
    intro y hy hy'
    have := hopp (y - P) (by rw [map_sub]; linarith)
    rw [map_sub] at this
    exact hT'mem y hy (by linarith)
  set N := N₁ ∩ U₂
  have hN : N ∈ 𝓝 P := inter_mem hN₁ hU₂
  -- interior points of `T'` on the outer side
  have hT'int : ∀ y ∈ interior N, ℓ P < ℓ y → y ∈ interior (S.tile g₁) := by
    intro y hy hy'
    refine interior_maximal (t := interior N ∩ {z | ℓ P < ℓ z}) ?_
      (isOpen_interior.inter (isOpen_lt continuous_const ℓ.continuous)) ⟨hy, hy'⟩
    rintro z ⟨hz, hz'⟩
    exact hT'side z (interior_subset hz).2 hz'.le
  -- Step 4: no third tile.
  have hthird : ∀ g : Γ, P ∈ S.tile g → S.tile g = S.tile g₀ ∨ S.tile g = S.tile g₁ := by
    intro g hPg
    rw [S.tile_eq_closure] at hPg
    have hO : IsOpen (interior N ∩ g • S.D) :=
      isOpen_interior.inter (S.interior_tile g ▸ isOpen_interior)
    obtain ⟨y, hyN, hyD⟩ := (mem_closure_iff_nhds.mp hPg) _ (interior_mem_nhds.mpr hN)
    obtain ⟨z, ⟨hzN, hzD⟩, hz⟩ : ∃ z ∈ interior N ∩ g • S.D, ℓ z ≠ ℓ P := by
      by_cases hy : ℓ y = ℓ P
      · obtain ⟨s, hs, hsm⟩ := exists_pos_add_smul_mem (hO.mem_nhds ⟨hyN, hyD⟩) v
        refine ⟨_, hsm, ?_⟩
        simp only [map_add, map_smul, hv, hy, smul_eq_mul, mul_one]
        linarith
      · exact ⟨y, ⟨hyN, hyD⟩, hy⟩
    have hzg : z ∈ interior (S.tile g) := (S.interior_tile g).symm ▸ hzD
    rcases lt_or_gt_of_ne hz with h | h
    · left
      exact S.tile_eq_of_mem_interior hzg (hTint N (fun _ h => h.1.2) z hzN h)
    · right
      exact S.tile_eq_of_mem_interior hzg (hT'int z hzN h)
  have hPT0 : P ∈ S.tile g₀ := hTmem P (mem_of_mem_nhds hU₁) le_rfl
  refine ⟨g₁, hne, ⟨N, hN, fun V' hV' hV'N g => ⟨?_, ?_⟩⟩, N, hN, ?_⟩
  · rintro ⟨y, hy, hyV⟩
    exact hthird g ((hV'N hyV).1.1 hy)
  · rintro (e | e)
    · exact ⟨P, by rw [e]; exact hPT0, mem_of_mem_nhds hV'⟩
    · exact ⟨P, by rw [e]; exact hPg₁, mem_of_mem_nhds hV'⟩
  · rintro y ⟨hyN, hy⟩
    exact ⟨hTmem y hyN.1.2 hy.le, hT'side y hyN.2 hy.ge⟩

/-- One regular facet point suffices: if `P ∈ D̄ ∩ γ D̄` is a facet point of `D̄` and a
regular point, and `γ D ≠ D`, then every tile containing `P` is `D̄` or `γ D̄`. -/
theorem tile_eq_of_mem_of_regular (hlf : LocallyFinite fun g : Γ => S.tile g)
    {γ : Γ} {P : E} (hPγ : P ∈ S.tile γ) (hfac : IsFacetPoint (closure S.D) P)
    (hreg : S.IsRegular P) (hγ : γ • S.D ≠ S.D) {h : Γ} (hh : P ∈ S.tile h) :
    S.tile h = closure S.D ∨ S.tile h = S.tile γ := by
  obtain ⟨ℓ, hℓ⟩ := hfac
  have h1 : S.tile 1 = closure S.D := one_smul _ _
  obtain ⟨g₁, -, ⟨V, hV, hVe⟩, -⟩ := S.prop_good_neighbours hlf (g₀ := 1) (h1 ▸ hℓ) hreg
  have hmeet : ∀ g, P ∈ S.tile g → S.tile g = S.tile 1 ∨ S.tile g = S.tile g₁ :=
    fun g hg => (hVe V hV subset_rfl g).mp ⟨P, hg, mem_of_mem_nhds hV⟩
  rw [h1] at hmeet
  have hγ' : S.tile γ = S.tile g₁ := by
    refine (hmeet γ hPγ).resolve_left fun e => hγ ?_
    have := S.smul_D_eq_of_tile_eq (g := γ) (h := 1) (e.trans h1.symm)
    rwa [one_smul] at this
  rw [hγ']
  exact hmeet h hh

/-- **Remark `rem:subdivide-facets`** (auto tex, ~line 5283), consequence of
`prop:good-neighbours`: "`D̄ ∩ γ D̄` borders only the tiles `D̄` and `γ D̄`", in the form of
the `borders` field of `TileSetup` (`CliffAuto/Presentations/Walk.lean`), for a family of
subdivided facets `F i ⊆ D̄ ∩ γ i • D̄`.

Divergence: "`D̄ ∩ γ_i D̄` has dimension `n`" (the definition of subdivided facet) is
replaced by what the Remark uses of it: `γ_i D ≠ D` (dimension not `n+1`), and `F i`
contains a point `P` which is a facet point of `D̄` and lies in no face of codimension 2
of any tile (`IsRegular`). In the paper such a `P` exists because the codimension-2 faces
form a locally finite union of sets of dimension `≤ n-1`. -/
theorem borders_of_regular (hlf : LocallyFinite fun g : Γ => S.tile g)
    {ι : Type*} (F : ι → Set E) (γ : ι → Γ)
    (hF : ∀ i, F i ⊆ closure S.D ∩ γ i • closure S.D) (hγ : ∀ i, γ i • S.D ≠ S.D)
    (hP : ∀ i, ∃ P ∈ F i, IsFacetPoint (closure S.D) P ∧ S.IsRegular P)
    (i : ι) (h : Γ) (hsub : F i ⊆ h • closure S.D) :
    h • closure S.D = closure S.D ∨ h • closure S.D = γ i • closure S.D := by
  obtain ⟨P, hPF, hfac, hreg⟩ := hP i
  exact S.tile_eq_of_mem_of_regular hlf (hF i hPF).2 hfac hreg (hγ i) (hsub hPF)

/-- `prop:good-neighbours` / `rem:subdivide-facets` in the form of the `borders_only`
field of `FacetSetup` (`CliffAuto/Presentations/Switch.lean`). Same divergences as
`borders_of_regular`. -/
theorem borders_only_of_regular (hlf : LocallyFinite fun g : Γ => S.tile g)
    {ι : Type*} (F : ι → Set E) (γ : ι → Γ)
    (hF : ∀ i, F i ⊆ closure S.D ∩ γ i • closure S.D) (hγ : ∀ i, γ i • S.D ≠ S.D)
    (hP : ∀ i, ∃ P ∈ F i, IsFacetPoint (closure S.D) P ∧ S.IsRegular P)
    (i : ι) (g : Γ) (hsub : F i ⊆ g • closure S.D) :
    g • S.D = S.D ∨ g • S.D = γ i • S.D := by
  rcases S.borders_of_regular hlf F γ hF hγ hP i g hsub with e | e
  · left
    have := S.smul_D_eq_of_tile_eq (g := g) (h := 1) (e.trans (one_smul _ _).symm)
    rwa [one_smul] at this
  · exact Or.inr (S.smul_D_eq_of_tile_eq e)

/-- The `TileSetup` of `Walk.lean` built from a `TilingSetup` with subdivided facets
`facet i = D̄ ∩ side i • D̄`, discharging `borders` by `borders_of_regular`. -/
noncomputable def toTileSetup (hlf : LocallyFinite fun g : Γ => S.tile g) {m : ℕ}
    (side : Fin m → Γ) (hside : ∀ i, side i • S.D ≠ S.D)
    (hP : ∀ i, ∃ P ∈ closure S.D ∩ side i • closure S.D,
      IsFacetPoint (closure S.D) P ∧ S.IsRegular P) : TileSetup Γ E m where
  tile := closure S.D
  side := side
  facet i := closure S.D ∩ side i • closure S.D
  facet_eq _ := rfl
  free _ _ e := S.eq_of_tile_eq e
  borders := S.borders_of_regular hlf _ side (fun _ => subset_rfl) hside hP

/-- The `FacetSetup` of `Switch.lean` built from a `TilingSetup`, discharging
`borders_only` by `borders_only_of_regular`. -/
def toFacetSetup (hlf : LocallyFinite fun g : Γ => S.tile g) {ι : Type*}
    (F : ι → Set E) (γ : ι → Γ)
    (hF : ∀ i, F i ⊆ closure S.D ∩ γ i • closure S.D) (hγ : ∀ i, γ i • S.D ≠ S.D)
    (hP : ∀ i, ∃ P ∈ F i, IsFacetPoint (closure S.D) P ∧ S.IsRegular P) :
    FacetSetup Γ E ι where
  D := S.D
  isOpen_D := S.interior_closure ▸ isOpen_interior
  nonempty_D := S.nonempty_D
  cover := S.cover
  fund := S.fund
  F := F
  γ := γ
  facet_subset := hF
  neighbor_ne := hγ
  borders_only := S.borders_only_of_regular hlf F γ hF hγ hP

end TilingSetup

end CliffAuto.Presentations

