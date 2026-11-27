import CliffAuto.Mobius.IsometriesSphere

/-!
# `thm:isometries-and-mobius`, item 4: `GL₂(C_n) → GM(n)` is well-defined

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, theorem
`thm:isometries-and-mobius` (line 3899), item 4 (line 3904):

> If `(a b; c d) ∈ GL₂(C_n)`, then `g(x) = (ax+b)(cx+d)^{-1}` is an element of `GM(n)`.
> In particular, the map `GL₂(C_n) → GM(n)` is well-defined.

with `def:moebius` (line 3706): a Möbius transformation is a homeomorphism `S^n → S^n` of the
form `x ↦ (ax+b)(cx+d)^{-1}` for a matrix such that this formula induces a homeomorphism
`S^m → S^m` for all `m ≥ n`, the action going through `C_n ⊂ C_m`. In Lean the matrix condition
of `def:moebius` is `Inverses.IsMoebiusMatrix` (the reading of the paragraph before
`lem:inverses`, line 3736: `D_n ≠ ∅`, and for each `m = n + k` a homeomorphism `g_m` of
`S^m = OnePoint (E (p + k))` with `g_m(x) = (ax+b)(cx+d)^{-1} ∈ V_m` for `x ∈ D_m`).

`Isometries.item4` (PARTIAL) built the map `S^m → S^m` but not its continuity. This file
completes item 4: `item4_isMoebius` proves `IsMoebiusMatrix p g` for every `g ∈ GL₂(C_n)`,
for EVERY `m = n + k ≥ n`.

## Method

For `G ∈ GL₂(C_m)` (`m` arbitrary; `g.map (incl p k) ∈ GL₂(C_{n+k})` by `incl_mem_glgGL2`),
`exists_basic_factorization` writes `x ↦ (ax+b)(cx+d)^{-1}` on `D_m` as a composite of the basic
homeomorphisms of `S^m` built in `IsometriesSphere` (translations `transH`, the scaling of
`scaling_S`, a rotation `exists_rotH`, the inversion `invH`). This is the algebra of
`IsometriesSphere.item2_sphere_of_gl2` (copied from there, with the conclusion changed from
"equals a given homeomorphism" to "takes the value `(ax+b)(cx+d)^{-1}`"). A composite of
homeomorphisms is a homeomorphism (`homS`, `coe_homS`), which gives `g_m`.

## Divergences

* None in the statement: all `m ≥ n` are handled. As everywhere in the workspace, `S^m` is
  `OnePoint (E (p + k))` in the coordinates `E` of `V_m`, `C_n ⊂ C_m` is `incl p k`, and
  `def:moebius` is read as `IsMoebiusMatrix` (the homeomorphism is required to agree with the
  formula on `D_m`, the set where `cx + d` is invertible, as in line 3736).
* The proof is not the printed one: the tex proof shows `g(x) ∈ V_n` for `x ≠ -c^{-1}d` but
  does not argue that the induced map is a homeomorphism; here that follows from the
  factorization into basic homeomorphisms.
* The identification of the induced element of `GM(n)` (the homeomorphism `g_n`) is unique:
  `induced_unique` (two homeomorphisms agreeing with the formula on `D_n` are equal, by density
  of `D_n`), so the map `GL₂(C_n) → GM(n)` is well-defined as a map, not only as a relation.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code, NIGHT-QUEUE item 62) on 2026-11-16, working for Taylor Dupuy. All Lean statements
and proofs are AI-generated; the algebra of `exists_basic_factorization` is copied from
`IsometriesSphere.item2_sphere_of_gl2` (NIGHT-QUEUE item 51). The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

noncomputable section

namespace CliffAuto.Mobius.IsometriesItem4

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Mobius.Isometries CliffAuto.Mobius.IsometriesSO CliffAuto.Mobius.IsometriesSpecial
open CliffAuto.Mobius.IsometriesSphere
open Filter Topology OnePoint

variable {p : ℕ}

/-- The composite of a list of homeomorphisms of `S^n`, as a homeomorphism. -/
def homS : List (S p ≃ₜ S p) → S p ≃ₜ S p
  | [] => Homeomorph.refl _
  | f :: fs => (homS fs).trans f

theorem coe_homS (fs : List (S p ≃ₜ S p)) : ⇑(homS fs) = compS fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => funext z; simp [homS, compS_cons, ih]

/-- For `g ∈ GL₂(C_n)`, `x ↦ (ax+b)(cx+d)^{-1}` on `D_n` is the restriction of a composite of
basic homeomorphisms of `S^n`. The algebra is copied from
`IsometriesSphere.item2_sphere_of_gl2`. -/
theorem exists_basic_factorization {g : Matrix (Fin 2) (Fin 2) (C p)} (hG : g ∈ glgGL2 (Q p)) :
    ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧
      ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
        ∃ y : E p, compS fs (x : S p) = y ∧ vec p y = gmap g x := by
  obtain ⟨Δ, hΔ0, hΔ⟩ := pseudodet_real hG
  obtain ⟨h1, -, h3, h4⟩ := Magic.gl2_relations hG
  rw [hΔ] at h3 h4
  obtain ⟨-, -, ⟨ha3, -, hc3, -⟩, ⟨hac, -⟩, -, -⟩ := id hG
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  rcases zero_or_unit hc3 with hc0 | ⟨N, hN0, hN, hcu, hcinv⟩
  · -- `c = 0`
    have hpd : a * reverse d = algebraMap ℝ (C p) Δ := by
      rw [← hΔ, pseudodet, show g 1 0 = c from rfl, hc0]; simp [a, d]
    rcases zero_or_unit ha3 with ha0 | ⟨Na, hNa0, hNa, hau, -⟩
    · exfalso; rw [ha0, zero_mul] at hpd
      exact hΔ0 (GMtoGL2.algebraMap_C_injective (by rw [← hpd, map_zero]))
    have hdinv : Ring.inverse d = Δ⁻¹ • reverse a := by
      apply inverse_eq_of_mul_eq_one
      have := congrArg reverse hpd
      rw [reverse.map_mul, reverse_reverse, reverse.commutes] at this
      rw [mul_smul_comm, this, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hΔ0, map_one]
    have hd : IsUnit d := by
      have h0 := unit_or_pole hG (Submodule.zero_mem _)
      simp only [mul_zero, zero_add] at h0
      rcases h0 with h | ⟨h, -⟩
      · exact h
      · exact absurd (show IsUnit c from h) (hc0 ▸ not_isUnit_zero)
    have hbd : b * Ring.inverse d ∈ Vec (Q p) := by
      have := gx_mem_Vec hG (Submodule.zero_mem _) (by simpa [c, hc0] using hd)
      simpa [c, hc0] using this
    have key : ∀ x : E p, gmap g x =
        (Na / Δ) • (a * vec p x * Ring.inverse (involute a)) + b * Ring.inverse d := by
      intro x
      have e : a * vec p x * Ring.inverse d =
          (Na / Δ) • (a * vec p x * Ring.inverse (involute a)) := by
        rw [hdinv, reverse_eq_smul_inv hNa hNa0, smul_smul, mul_smul_comm, div_eq_inv_mul]
      rw [gmap, show g 1 0 = c from rfl, hc0, zero_mul, zero_add, add_mul]
      change a * vec p x * Ring.inverse d + b * Ring.inverse d = _
      rw [e]
    obtain ⟨μ, hμ⟩ := GMtoGL2.vec_of_mem hbd
    obtain ⟨fs, hfs, hfx⟩ := scaling_S (p := p) (div_ne_zero hNa0 hΔ0)
    obtain ⟨fr, hfr, hfrx⟩ := exists_rotH (p := p) (a := a) ⟨(entries_mon hG).1, hau⟩
    refine ⟨[transH μ] ++ fs ++ [fr], ?_, fun x _ => ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | hf) | rfl
      · exact isBasic_transH μ
      · exact hfs f hf
      · exact hfr
    · obtain ⟨y1, hy1G, hy1⟩ := hfrx x
      rw [compS_append, compS_append, compS_singleton, compS_singleton, hy1G, hfx, transH_coe]
      exact ⟨_, rfl, by rw [map_add, _root_.map_smul, hy1, hμ, key]⟩
  · -- `c ≠ 0`
    have hcd : Ring.inverse c * d ∈ Vec (Q p) := cinv_d_mem hG hcu
    have hac' : a * Ring.inverse c ∈ Vec (Q p) := by
      rw [hcinv, mul_smul_comm]; exact Submodule.smul_mem _ _ hac
    have hc'g : involute c ∈ cliffordGroup (Q p) :=
      involute_mem_group ⟨(entries_mon hG).2.2.1, hcu⟩
    have key : ∀ x : E p, IsUnit (c * vec p x + d) → gmap g x =
        (Δ / N) • (involute c * -Ring.inverse (vec p x + Ring.inverse c * d) * Ring.inverse c) +
          a * Ring.inverse c := by
      intro x hw
      set X := vec p x
      have hw' : c * X + d = c * (X + Ring.inverse c * d) := by
        rw [mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
      have hinvw : Ring.inverse (c * X + d) =
          Ring.inverse (X + Ring.inverse c * d) * Ring.inverse c := by
        rw [hw', Ring.inverse_mul (Or.inl hcu)]
      have hnum : a * X + b = a * Ring.inverse c * (c * X + d) + (b - a * Ring.inverse c * d) := by
        rw [mul_add, ← mul_assoc (a * Ring.inverse c), mul_assoc a, Ring.inverse_mul_cancel _ hcu,
          mul_one]; abel
      have hic : involute c * reverse c = algebraMap ℝ (C p) N := by
        have := congrArg involute hN
        rwa [nrd, map_mul, bar_apply, involute_involute, AlgHom.commutes] at this
      have hinvl : (N⁻¹ • involute c) * reverse c = 1 := by
        rw [smul_mul_assoc, hic, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hN0, map_one]
      have hcad : reverse c * (a * Ring.inverse c * d) = reverse a * d := by
        rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (reverse a) c, Ring.mul_inverse_cancel _ hcu,
          mul_one]
      have hcs : reverse c * (b - a * Ring.inverse c * d) = -algebraMap ℝ (C p) Δ := by
        rw [mul_sub, hcad, ← h4]; abel
      have hb : b - a * Ring.inverse c * d = -((Δ / N) • involute c) := by
        calc b - a * Ring.inverse c * d
            = (N⁻¹ • involute c) * reverse c * (b - a * Ring.inverse c * d) := by
              rw [hinvl, one_mul]
          _ = -((Δ / N) • involute c) := by
              rw [mul_assoc, hcs, mul_neg, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
                div_eq_mul_inv]
      change (a * X + b) * Ring.inverse (c * X + d) = _
      rw [hnum, add_mul, mul_assoc (a * Ring.inverse c), Ring.mul_inverse_cancel _ hw, mul_one, hb,
        hinvw]
      simp only [smul_mul_assoc, mul_neg, neg_mul, mul_assoc, smul_neg]
      abel
    obtain ⟨wE, hwE⟩ := GMtoGL2.vec_of_mem hcd
    obtain ⟨aE, haE⟩ := GMtoGL2.vec_of_mem hac'
    obtain ⟨fs, hfs, hfx⟩ := scaling_S (p := p) (div_ne_zero hΔ0 hN0)
    obtain ⟨fr, hfr, hfrx⟩ := exists_rotH hc'g
    refine ⟨[transH aE] ++ fs ++ [fr, invH, transH wE], ?_, fun x hx => ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | hf) | rfl | rfl | rfl
      · exact isBasic_transH aE
      · exact hfs f hf
      · exact hfr
      · exact isBasic_invH
      · exact isBasic_transH wE
    · have hne : x + wE ≠ 0 := by
        intro h0
        have h1' : c * vec p (x + wE) = c * vec p x + d := by
          rw [map_add, hwE, mul_add, ← mul_assoc, Ring.mul_inverse_cancel _ hcu, one_mul]
        rw [← h1', h0, map_zero, mul_zero] at hx
        exact not_isUnit_zero hx
      obtain ⟨y2, hy2G, hy2⟩ := hfrx (invE (x + wE))
      have hc : compS ([transH aE] ++ fs ++ [fr, invH, transH wE]) (x : S p) =
          transH aE (compS fs (fr (invH (transH wE (x : S p))))) := by
        rw [compS_append, compS_append, compS_singleton]; rfl
      rw [hc, transH_coe, invH_coe hne, hy2G, hfx, transH_coe]
      refine ⟨_, rfl, ?_⟩
      rw [map_add, _root_.map_smul, hy2, vec_invE hne, map_add, hwE, haE, involute_involute,
        key x hx]

/-- For `g ∈ GL₂(C_n)` there is a homeomorphism of `S^n` agreeing with `(ax+b)(cx+d)^{-1}` on
`D_n`; it is a composite of basic homeomorphisms. -/
theorem exists_homeo_of_gl2 {g : Matrix (Fin 2) (Fin 2) (C p)} (hG : g ∈ glgGL2 (Q p)) :
    ∃ H : S p ≃ₜ S p, (∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, H (x : S p) = y ∧ vec p y = gmap g x) ∧
      ∃ fs : List (S p ≃ₜ S p), (∀ f ∈ fs, IsBasicS ⇑f) ∧ ⇑H = compS fs := by
  obtain ⟨fs, hfs, hfx⟩ := exists_basic_factorization hG
  exact ⟨homS fs, by rw [coe_homS]; exact hfx, fs, hfs, coe_homS fs⟩

/-- **`thm:isometries-and-mobius`, item 4** (auto tex `cliff-revised-revision-01-auto.tex`,
theorem `thm:isometries-and-mobius` line 3899, item 4 line 3904):

> If `(a b; c d) ∈ GL₂(C_n)`, then `g(x) = (ax+b)(cx+d)^{-1}` is an element of `GM(n)`.
> In particular, the map `GL₂(C_n) → GM(n)` is well-defined.

Every `g ∈ GL₂(C_n)` (`glgGL2 (Q p)`, `n = p + 1`) satisfies the condition of `def:moebius`
(`IsMoebiusMatrix p g`): `D_n ≠ ∅`, and for EVERY `m = n + k ≥ n` the formula
`x ↦ (ax+b)(cx+d)^{-1}`, with the entries pushed into `C_m` by `C_n ⊂ C_m`, is (on `D_m`) the
restriction of a homeomorphism of `S^m = OnePoint (E (p + k))`. The element of `GM(n)` is the
case `k = 0`; it is unique by `induced_unique`.

Divergences: none beyond the workspace reading of `def:moebius` as `IsMoebiusMatrix` (agreement
with the formula on `D_m`). -/
theorem item4_isMoebius {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) :
    IsMoebiusMatrix p g where
  nonempty := by
    have h := (dense_D hg).nonempty
    exact h.of_image
  homeo k := by
    obtain ⟨H, hH, -⟩ := exists_homeo_of_gl2 (incl_mem_glgGL2 hg k)
    exact ⟨H, fun x hx => hH x hx⟩

/-- Uniqueness of the induced element of `GM(n)`: for `g ∈ GL₂(C_n)`, two homeomorphisms of
`S^n` agreeing with `(ax+b)(cx+d)^{-1}` on `D_n` are equal (`D_n` is dense in `S^n`). -/
theorem induced_unique {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p))
    (H H' : S p ≃ₜ S p)
    (hH : ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, H (x : S p) = y ∧ vec p y = gmap g x)
    (hH' : ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, H' (x : S p) = y ∧ vec p y = gmap g x) : H = H' := by
  refine Homeomorph.ext (congrFun (Continuous.ext_on (dense_D hg) H.continuous H'.continuous ?_))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hvy⟩ := hH x hx
  obtain ⟨y', hy', hvy'⟩ := hH' x hx
  rw [hy, hy', vec_injective' (hvy.trans hvy'.symm)]

/-- Item 4 with its "in particular": the map `GL₂(C_n) → GM(n)`, `g ↦ g_n`, is well-defined:
every `g ∈ GL₂(C_n)` is as in `def:moebius`, and it induces exactly one homeomorphism `g_n` of
`S^n` agreeing with `(ax+b)(cx+d)^{-1}` on `D_n`. -/
theorem item4 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : g ∈ glgGL2 (Q p)) :
    IsMoebiusMatrix p g ∧ ∃! H : S p ≃ₜ S p, ∀ x : E p, IsUnit (g 1 0 * vec p x + g 1 1) →
      ∃ y : E p, H (x : S p) = y ∧ vec p y = gmap g x := by
  obtain ⟨H, hH, -⟩ := exists_homeo_of_gl2 hg
  exact ⟨item4_isMoebius hg, H, hH, fun H' hH' => induced_unique hg H' H hH' hH⟩

end CliffAuto.Mobius.IsometriesItem4
