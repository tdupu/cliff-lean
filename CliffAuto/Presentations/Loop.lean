/-
Copyright (c) 2026. Formalization by an AI agent (Claude Opus 5.5, Claude Code)
working for Taylor Dupuy. Not human-reviewed.
-/
import CliffAuto.Presentations.Walk

/-!
# Loop relations (`cor:loop-relations`)

Corollary `cor:loop-relations` of §8 of the auto tex `cliff-revised-revision-01-auto.tex`
(~line 5426), in the abstract `TileSetup` of `CliffAuto/Presentations/Walk.lean`.
-/

namespace CliffAuto.Presentations

open Pointwise

namespace TileSetup

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] {m : ℕ} (S : TileSetup Γ X m)

/-- The route `a_1, …, a_r` as a word in the free group on the generators
`γ_1, …, γ_m`. -/
def routeFreeWord (a : ℕ → Fin m) (r : ℕ) : FreeGroup (Fin m) :=
  ((List.range r).map fun j => FreeGroup.of (a (j + 1))).prod

/-- The free word maps to `γ_{a_1} ⋯ γ_{a_r}` under `γ_i ↦ side i`. -/
lemma lift_routeFreeWord (a : ℕ → Fin m) (r : ℕ) :
    FreeGroup.lift S.side (routeFreeWord a r) = S.routeWord a r := by
  simp [routeFreeWord, routeWord, map_list_prod, List.map_map, Function.comp_def]

/-- **Corollary `cor:loop-relations`** (auto tex, label `cor:loop-relations`, ~line 5426):
"Let `D = T_0, …, T_r = D` be a walk with route `a_1, …, a_r`. Then
`γ_{a_1} ⋯ γ_{a_r}` is a relation in `Γ`."

"Is a relation" is read as: the word `γ_{a_1} ⋯ γ_{a_r}` equals `1` in `Γ`; equivalently
(`cor_loop_relations_free`) the free-group word `a_1 ⋯ a_r` lies in the kernel of
`FreeGroup (Fin m) → Γ`, `i ↦ γ_i`.

Divergences: those of `prop_walk` (abstract `TileSetup`; closed tile `D̄` for `D`;
ℕ-indexed walk/route). The final step "conclude as in the previous proof" (an element
mapping `D` to `D` is the identity, Definition `defn:fundamentalDomain`) is the `free`
field of `TileSetup`. -/
theorem cor_loop_relations {T : ℕ → Set X} {r : ℕ} {a : ℕ → Fin m}
    (h0 : T 0 = S.tile) (hr : T r = S.tile) (hw : S.IsWalkWithRoute T r a) :
    S.routeWord a r = 1 := by
  have h := S.prop_walk h0 hw
  rw [hr] at h
  exact S.free _ _ (by rw [← h, one_smul])

/-- Free-group form of `cor_loop_relations`: the route word lies in the kernel of the
presentation map `FreeGroup (Fin m) →* Γ`, `i ↦ γ_i`. -/
theorem cor_loop_relations_free {T : ℕ → Set X} {r : ℕ} {a : ℕ → Fin m}
    (h0 : T 0 = S.tile) (hr : T r = S.tile) (hw : S.IsWalkWithRoute T r a) :
    routeFreeWord a r ∈ (FreeGroup.lift S.side).ker := by
  rw [MonoidHom.mem_ker, lift_routeFreeWord]
  exact S.cor_loop_relations h0 hr hw

end TileSetup

end CliffAuto.Presentations

