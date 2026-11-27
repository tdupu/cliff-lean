import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Switch relations (§8, `cor:switch-relations`)

Abstract version of the §8 Setup of the auto tex
(`cliff-revised-revision-01-auto.tex`, §8 "Generators and Relations", Setup and
Notation near lines 5247–5310): a group `Γ` acts on a space `E` with an open
fundamental domain `D` (`defn:fundamentalDomain`, line 5038), and the
(subdivided) facets `F i` of `closure D` come with side-pairing elements `γ i`
such that `γ i • D` is the neighbour of `D` across `F i`.

The structure `FacetSetup` below is defined locally. Another file
(`CliffAuto/Presentations/Walk.lean`) was being written concurrently with its
own setup for walks; it is deliberately not imported here, and the two setups
may be unified later.
-/

open Pointwise

namespace CliffAuto.Presentations

/-- Abstract §8 Setup: an open fundamental domain `D` for `Γ` acting on `E`
(`defn:fundamentalDomain`), together with subdivided facets `F i` of `closure D`
(Remark `rem:subdivide-facets`) and the elements `γ i` with `γ i • D = N i`
(Notation, §8.2).

Fields `facet_subset`, `neighbor_ne` and `borders_only` encode the geometric
input of Proposition `prop:good-neighbours` / Remark `rem:subdivide-facets`:
`F i = closure D ∩ γ i • closure D` "borders only the tiles `closure D` and
`γ i • closure D`", and the neighbour `N i` is a tile different from `D`
(edges of the tessellation graph join distinct tiles). In the paper these are
consequences of the hyperbolic geometry; here they are hypotheses. -/
structure FacetSetup (Γ E ι : Type*) [Group Γ] [MulAction Γ E] [TopologicalSpace E] where
  /-- The open fundamental domain. -/
  D : Set E
  isOpen_D : IsOpen D
  nonempty_D : D.Nonempty
  /-- `E = ⋃ γ, γ • closure D`. -/
  cover : ∀ x : E, ∃ g : Γ, x ∈ g • closure D
  /-- If `g • d ∈ D` for some `d ∈ D` then `g = 1`. -/
  fund : ∀ (g : Γ) (d : E), d ∈ D → g • d ∈ D → g = 1
  /-- The subdivided facets `F_i` of `closure D`. -/
  F : ι → Set E
  /-- The side pairings: `γ i • D = N_i` is the tile across `F i`. -/
  γ : ι → Γ
  facet_subset : ∀ i, F i ⊆ closure D ∩ γ i • closure D
  neighbor_ne : ∀ i, γ i • D ≠ D
  /-- `F i` borders only the tiles `D` and `N_i = γ i • D`. -/
  borders_only : ∀ i (g : Γ), F i ⊆ g • closure D → g • D = D ∨ g • D = γ i • D

namespace FacetSetup

variable {Γ E ι : Type*} [Group Γ] [MulAction Γ E] [TopologicalSpace E]
  (S : FacetSetup Γ E ι)

/-- A tile `g • D` equals `D` only for `g = 1` (from `defn:fundamentalDomain`). -/
theorem eq_one_of_smul_eq (g : Γ) (h : g • S.D = S.D) : g = 1 := by
  obtain ⟨d, hd⟩ := S.nonempty_D
  exact S.fund g d hd (h ▸ Set.smul_mem_smul_set hd)

/-- **Corollary `cor:switch-relations`** (auto tex, line 5416):
"Suppose that the facet $F_k$ of $D$ is labeled $F_{k',N_k}$ as a facet of
$N_k$. Then $\gamma_{k} \gamma_{k'} = 1$."

With the Notation of §8.2, `F_{i,T} = γ_T F_i` and `γ_{N_k} = γ_k`, so the
hypothesis "`F_k` is labeled `F_{k',N_k}`" is `F k = γ k • F k'`.

Divergences: the setup is abstract (`FacetSetup`): the Setup's geometric
hypotheses (hyperbolic space, proper discontinuity, convex polyhedron,
local finiteness) are replaced by the consequences the proof uses, namely the
fields `facet_subset`, `neighbor_ne`, `borders_only` (Proposition
`prop:good-neighbours`, Remark `rem:subdivide-facets`). The hypotheses
"`E` contractible" and "discrete orbits" of `defn:fundamentalDomain` are not
used and are omitted. -/
theorem switch_relation (k k' : ι) (hk : S.F k = S.γ k • S.F k') :
    S.γ k * S.γ k' = 1 := by
  -- `γ_k F_{k'} = F_k ⊆ closure D`, so `F_{k'} ⊆ γ_k⁻¹ • closure D`.
  have hsub : S.F k' ⊆ (S.γ k)⁻¹ • closure S.D := by
    intro x hx
    have : S.γ k • x ∈ closure S.D :=
      (S.facet_subset k (hk ▸ Set.smul_mem_smul_set hx)).1
    exact Set.mem_inv_smul_set_iff.mpr this
  rcases S.borders_only k' _ hsub with h | h
  · -- `γ_k⁻¹ D = D` would give `N_k = γ_k D = D`.
    exfalso
    apply S.neighbor_ne k
    conv_lhs => rw [← h]
    rw [smul_smul, mul_inv_cancel, one_smul]
  · -- `γ_k⁻¹ D = γ_{k'} D`: the tile across `F_{k',N_k}` from `N_k` is
    -- `γ_k γ_{k'} D`, and it is `D`.
    apply S.eq_one_of_smul_eq
    rw [mul_smul, ← h, smul_smul, mul_inv_cancel, one_smul]

end FacetSetup

end CliffAuto.Presentations
