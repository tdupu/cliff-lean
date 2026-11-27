import CliffAuto.Domains.SiegelHeights
import CliffAuto.Algorithms.L5750

/-!
# `T:fundamental-domain`: the open fundamental domain `D = B° ∩ π⁻¹(F)` for `PSL_2(O)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`T:fundamental-domain` (L5123-5129, proof L5130-5156), with `defn:fundamentalDomain`
(L5038-5044), `def:bubble-domain` (L5031-5037), `T:characterization-of-bubble-domain` (L5060),
`T:siegel-heights` (L5101) and `lem:stabilizer-of-infinity` (L4617).

Main declarations: `IsOpenFundamentalDomain` (`defn:fundamentalDomain`), `domainD` (the set `D`),
`fundamental_domain` (the theorem).

Auxiliary results: `ht_act_inf`, `piV_act_inf`, `act_inf` (`Γ_∞` preserves heights and
`π(γx) = γπ(x)`), `mem_B_of_orbit_le`, `mem_B_of_ht_eq`, `closure_domainD` (the closure
formula), `tiling`, `disjoint`.

Reused: `Domains/BubbleDomain.lean` (`bubbleDomain`, `Core`, `Nval`, `ht`, `zpart`,
`characterization_of_bubble_domain`, `mem_interior_of_strict`, `core_zero`),
`Domains/SiegelHeights.lean` (`siegel_heights`), `Algorithms/L5750.lean` (`act`, `act_spec`,
`act_comp`, `act_inv`, `gmap_act`, `isSL2O_mul`, `isSL2O_adj`, `nval_mul_eq_one`),
`Domains/Stabilizer.lean` (`moeb_none_iff`), `Mobius/MagicCor.lean` (`gx_mem_Vec`, `vec_split`).

## Conventions

* As in `Domains/BubbleDomain.lean`: `C_n = C p` (`n = p + 1`), `V_n` has coordinates `E p`,
  `ℋ^{n+1} = {x : E (p + 1) | 0 < ht x}`, `γ(x)` is `act γ x` (written `gact` here, to avoid a
  clash with `CliffAuto.Domains.act`), `B` is `bubbleDomain O`.
* `Γ = PSL_2(O)` is represented by its matrices in `SL_2(O)` (`gammaSet`); `±γ` act identically,
  and `γ = e_Γ` is `γ = ±1` (`IsPMOne`). `Γ_∞` is represented by the matrices `γ ∈ SL_2(O)` with
  `γ(∞) = ∞` (`gammaInfSet`, i.e. `c = 0`).
* `Γ_∞` acts on `V_n` by `u ↦ (au + b)(cu + d)^{-1} = (au + b)d^{-1}` (`bact`, the Möbius action
  on `V_n = ∂ℋ^{n+1} ∖ {∞}`).
* `π(x) = x_0 + ⋯ + x_{n-1} i_{n-1}` is `piV x : E p`; `F ⊆ E p`; `F̄ = closure F`.
* `IsOpenFundamentalDomain E Γ act IsId D`: `D` is open, `D ⊆ E`, `γ D̄ ⊆ E` and
  `E = ⋃_γ γ D̄` (with `D̄ = closure D ∩ E`, the closure in the subspace `E`), and
  `γ d ∈ D`, `d ∈ D` imply `IsId γ`.
* `D̄` in the conclusion is the closure in `ℋ^{n+1}`: `closure D ∩ ℋ^{n+1}`.

## Divergences

* Hypotheses on `O`: a Clifford-stable subring of `C_n` which is discrete (`IsDiscrete`), as in
  `characterization_of_bubble_domain`, in place of a Clifford-stable order (the implication
  "order ⟹ discrete" is not formalized).
* `defn:fundamentalDomain` opens with "Let `E` be a contractible space and let `Γ` act on `E`
  with discrete orbits". These are standing assumptions on the setting, not conditions on `D`;
  they are not part of `IsOpenFundamentalDomain` and are not proved here (for `ℋ^{n+1}` or
  for `V_n`).
* The polytope hypothesis ("interior of a compact convex polytope", `IsPolytopeInterior`) is
  carried but not used: the proof needs only that `F` is an open fundamental domain for `Γ_∞`.
* `thm:borel-harish-chandra` is not needed and is not assumed. In the printed proof it enters
  only through proper discontinuity in the bullet "Finite Fixed Points in the Quotient", which
  proves a finiteness statement that is not part of `defn:fundamentalDomain`; that bullet is
  not formalized.
* Proof route. Tiling: as printed (`T:siegel-heights`, item (3) of
  `T:characterization-of-bubble-domain`, then a `Γ_∞`-translate). Closure: instead of
  convexity of `B` and `B = closure B°`, a point of `B ∩ π⁻¹(F̄)` is pushed up by `t > 0` into
  `B°` (all `|μx + ν|²` with `μ ≠ 0` strictly increase) and then moved horizontally into `F`.
  Disjointness: as printed up to `γ ∈ Γ_∞`; then `γ = ±1` follows directly from `F` being a
  fundamental domain for `Γ_∞`, since `π(x), γπ(x) ∈ F`.
* The printed proof asserts that `Γ_∞` preserves `h(x) = x_n` (L5132). For `x ↦ txt^*` this
  needs `|t| = 1`; here it is derived from discreteness (`|d|² |a^*|² = 1` with both `≥ 1`,
  `ht_act_inf`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains.BubbleDomain CliffAuto.Algorithms.L5750

noncomputable section

namespace CliffAuto.Domains.FundamentalDomain

/-- `defn:fundamentalDomain` (L5038-5044). -/
def IsOpenFundamentalDomain {X G : Type*} [TopologicalSpace X] (E : Set X) (Γ : Set G)
    (act : G → X → X) (IsId : G → Prop) (D : Set X) : Prop :=
  IsOpen D ∧ D ⊆ E ∧
    (∀ γ ∈ Γ, ∀ y ∈ closure D ∩ E, act γ y ∈ E) ∧
    (∀ x ∈ E, ∃ γ ∈ Γ, ∃ y ∈ closure D ∩ E, act γ y = x) ∧
    (∀ γ ∈ Γ, ∀ d ∈ D, act γ d ∈ D → IsId γ)

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)
local notation "gact" => CliffAuto.Algorithms.L5750.act

/-- `Γ = PSL_2(O)`, through its representing matrices in `SL_2(O)`. -/
def gammaSet (O : Subring (C p)) : Set M₂ := {γ | IsSL2O (Q p) O γ}

/-- `Γ_∞`: the matrices of `SL_2(O)` fixing `∞`. -/
def gammaInfSet (O : Subring (C p)) : Set M₂ :=
  {γ | IsSL2O (Q p) O γ ∧ CliffAuto.Cusps.moeb (Q p) γ none = none}

/-- `γ = e_Γ` in `PSL_2(O)`: `γ = ±1`. -/
def IsPMOne (γ : M₂) : Prop := γ = 1 ∨ γ = -1

/-- `π(x) = x_0 + ⋯ + x_{n-1} i_{n-1}`, in coordinates. -/
def piV (x : E (p + 1)) : E p := (x.1, Fin.init x.2)

/-- The Möbius action `u ↦ (au + b)(cu + d)^{-1}` on `V_n`, in coordinates. -/
def bact (γ : M₂) (u : E p) : E p := vecInv p (gmap γ u)

/-- The point `u + s i_n` of `V_{n+1}`. -/
def mk (u : E p) (s : ℝ) : E (p + 1) := stepE p u + s • CliffAuto.Mobius.Isometries.eN p

/-- The set `D = {x ∈ B° : π(x) ∈ F}`. -/
def domainD (O : Subring (C p)) (F : Set (E p)) : Set (E (p + 1)) :=
  interior (bubbleDomain O) ∩ piV ⁻¹' F

/-- `F` is the interior of a compact convex polytope. -/
def IsPolytopeInterior (F : Set (E p)) : Prop :=
  ∃ (k : ℕ) (ℓ : Fin k → E p →L[ℝ] ℝ) (c : Fin k → ℝ),
    IsCompact {u | ∀ i, ℓ i u ≤ c i} ∧ Convex ℝ {u | ∀ i, ℓ i u ≤ c i} ∧
      F = interior {u | ∀ i, ℓ i u ≤ c i}

/-! ### Coordinates -/

theorem zpart_eq (x : E (p + 1)) : zpart x = vec p (piV x) := rfl

theorem piV_mk (u : E p) (s : ℝ) : piV (mk u s) = u := by
  ext i
  · simp [piV, mk, stepE, CliffAuto.Mobius.Isometries.eN]
  · simp [piV, mk, stepE, CliffAuto.Mobius.Isometries.eN, Fin.init, snocL_apply,
      Fin.castSucc_ne_last]

theorem ht_mk (u : E p) (s : ℝ) : ht (mk u s) = s := by
  simp [ht, mk, stepE, CliffAuto.Mobius.Isometries.eN, snocL_apply]

theorem vec_mk (u : E p) (s : ℝ) : vec (p + 1) (mk u s) = step p (vec p u) + s • e p := by
  rw [mk, map_add, map_smul, step_vec, e_eq_vec]; rfl

theorem eq_of_piV_ht {x y : E (p + 1)} (h1 : piV x = piV y) (h2 : ht x = ht y) : x = y := by
  apply vec_injective
  rw [vec_split x, vec_split y]
  have e1 : (x.1, Fin.init x.2) = (y.1, Fin.init y.2) := h1
  have e2 : x.2 (Fin.last p) = y.2 (Fin.last p) := h2
  rw [e1, e2]

theorem mk_piV_ht (x : E (p + 1)) : mk (piV x) (ht x) = x :=
  eq_of_piV_ht (piV_mk _ _) (ht_mk _ _)

theorem continuous_piV : Continuous (piV : E (p + 1) → E p) := by
  unfold piV
  refine continuous_fst.prodMk (continuous_pi fun i => ?_)
  exact (continuous_apply _).comp continuous_snd

theorem continuous_mk_left (s : ℝ) : Continuous fun u : E p => mk u s :=
  ((stepE p).continuous_of_finiteDimensional).add continuous_const

theorem continuous_mk_right (u : E p) : Continuous fun s : ℝ => mk u s :=
  continuous_const.add (continuous_id.smul continuous_const)

/-! ### `Γ_∞` preserves heights and is compatible with `π` -/

theorem adj_c_zero {γ : M₂} (hc : γ 1 0 = 0) : cliffordAdj (Q p) γ 1 0 = 0 := by
  simp [cliffordAdj, hc]

/-- For `γ ∈ Γ_∞`, `|d|² = 1`, so `γ(x)_n = x_n`. -/
theorem ht_act_inf {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {γ : M₂} (hγ : IsSL2O (Q p) O γ) (hc : γ 1 0 = 0) {x : E (p + 1)} (hx : 0 < ht x) :
    ht (gact γ x) = ht x := by
  set h := cliffordAdj (Q p) γ
  have hh : IsSL2O (Q p) O h := isSL2O_adj hO hγ
  have hhg : h * γ = 1 := adj_mul_one hγ.1
  have h1 := nval_mul_eq_one hγ.1 hh.1 hhg hx
  have hh0 : h 1 0 = 0 := adj_c_zero hc
  have r1 := row_of_sl2 hh
  have r2 := row_of_sl2 hγ
  rw [hh0] at r1 h1
  rw [hc] at r2 h1
  have b1 := core_zero hO hdisc r1 (gact γ x)
  have b2 := core_zero hO hdisc r2 x
  have hN : Nval 0 (γ 1 1) x = 1 := by nlinarith
  obtain ⟨-, hyn, -, -⟩ := act_spec hγ.1 hx
  rw [hyn, hc, hN, inv_one, one_mul]

/-- For `γ ∈ Γ_∞`, `π(γ(x)) = γ(π(x))`. -/
theorem piV_act_inf {O : Subring (C p)} {γ : M₂} (hγ : IsSL2O (Q p) O γ) (hc : γ 1 0 = 0)
    {x : E (p + 1)} (hx : 0 < ht x) : piV (gact γ x) = bact γ (piV x) := by
  set a := γ 0 0
  set b := γ 0 1
  set d := γ 1 1
  have hdet : a * reverse d = 1 := by
    have := hγ.1.det
    simpa [pseudodet, hc] using this
  have h2 : reverse d * a = 1 := mul_eq_one_symm_of_finite (R := ℝ) hdet
  have hd1 : d * reverse a = 1 := by
    have := congrArg reverse hdet
    simpa [reverse.map_mul] using this
  have hd2 : reverse a * d = 1 := by
    have := congrArg reverse h2
    simpa [reverse.map_mul] using this
  have hu : IsUnit d := ⟨⟨d, reverse a, hd1, hd2⟩, rfl⟩
  have hinv : Ring.inverse d = reverse a := by
    rw [show d = ((⟨d, reverse a, hd1, hd2⟩ : (C p)ˣ) : C p) from rfl, Ring.inverse_unit]; rfl
  obtain ⟨r, hr⟩ := inMon_isScalar (hγ.1.mon 0 0)
  have hκ : involute a * reverse a = algebraMap ℝ (C p) r := by
    have := congrArg involute hr
    rwa [nrd, map_mul, bar_apply, involute_involute, AlgHom.commutes] at this
  -- `γ(π x) ∈ V_n`
  have hW : gmap γ (piV x) ∈ Vec (Q p) := by
    have hw : IsUnit (γ 1 0 * zpart x + γ 1 1) := by rw [hc, zero_mul, zero_add]; exact hu
    exact gx_mem_Vec (isSL2_glg hγ.1) (zpart_mem x) hw
  have hWeq : gmap γ (piV x) = (a * vec p (piV x) + b) * reverse a := by
    rw [gmap, hc, zero_mul, zero_add, hinv]
  obtain ⟨r0, w0, hrw⟩ := (mem_Vec_iff (Q p) _).1 hW
  have hW' : gmap γ (piV x) = vec p (r0, w0) := by rw [vec_apply]; exact hrw
  -- `γ(x) = γ(π x) + (x_n r) i_n`
  have key : step p a * e p * step p (reverse a) = r • e p := by
    rw [step_mul_e, mul_assoc, ← map_mul, hκ, AlgHom.commutes, Algebra.smul_def,
      Algebra.commutes]
  have hv : vec (p + 1) (gact γ x) = vec (p + 1) (mk (r0, w0) (ht x * r)) := by
    rw [(act_spec hγ.1 hx).1, vec_mk, ← hW', hWeq, gmap]
    simp only [Matrix.map_apply, incl_one]
    rw [hc, map_zero, zero_mul, zero_add, CliffAuto.Mobius.Isometries.step_ringInverse hu, hinv, vec_split x]
    change (step p a * (step p (vec p (piV x)) + ht x • e p) + step p b) * step p (reverse a) = _
    have : (step p a * (step p (vec p (piV x)) + ht x • e p) + step p b) * step p (reverse a) =
        step p ((a * vec p (piV x) + b) * reverse a) +
          ht x • (step p a * e p * step p (reverse a)) := by
      simp only [map_mul, map_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      abel
    rw [this, key, smul_smul]
  have hact := vec_injective _ hv
  rw [hact, piV_mk, bact, hW', vecInv_vec]

theorem act_inf {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {γ : M₂} (hγ : IsSL2O (Q p) O γ) (hc : γ 1 0 = 0) {x : E (p + 1)} (hx : 0 < ht x) :
    gact γ x = mk (bact γ (piV x)) (ht x) :=
  eq_of_piV_ht (by rw [piV_mk, piV_act_inf hγ hc hx]) (by rw [ht_mk, ht_act_inf hO hdisc hγ hc hx])

/-! ### Heights and the bubble domain -/

theorem ht_act_le {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {y : E (p + 1)} (hy : y ∈ bubbleDomain O) {δ : M₂} (hδ : IsSL2O (Q p) O δ) :
    ht (gact δ y) ≤ ht y := by
  have hH := ((characterization_of_bubble_domain hO hdisc y hy.1).1.out 1 3).1 hy
  exact hH δ hδ _ (act_spec hδ.1 hy.1).1

/-- If no translate of `x` is higher than `g(x)`, then `g(x) ∈ B`. -/
theorem mem_B_of_orbit_le {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {g : M₂} (hg : IsSL2O (Q p) O g) {x : E (p + 1)} (hx : 0 < ht x)
    (H : ∀ γ : M₂, IsSL2O (Q p) O γ → ∀ y : E (p + 1),
      vec (p + 1) y = gmap (γ.map (incl p 1)) x → ht y ≤ ht (gact g x)) :
    gact g x ∈ bubbleDomain O := by
  have hpos := (act_spec hg.1 hx).2.2.2
  refine ((characterization_of_bubble_domain hO hdisc _ hpos).1.out 1 3).2 ?_
  intro δ hδ y' hy'
  rw [gmap_act hδ.1 hg.1 hx] at hy'
  exact H _ (isSL2O_mul hδ hg) y' hy'

theorem mem_B_of_ht_eq {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {g : M₂} (hg : IsSL2O (Q p) O g) {x : E (p + 1)}
    (hB : x ∈ bubbleDomain O) (hh : ht (gact g x) = ht x) : gact g x ∈ bubbleDomain O := by
  refine mem_B_of_orbit_le hO hdisc hg hB.1 fun γ hγ y hy => ?_
  rw [hh]
  have hH := ((characterization_of_bubble_domain hO hdisc x hB.1).1.out 1 3).1 hB
  exact hH γ hγ y hy

/-! ### The closure of `D` -/

theorem isClosed_core (O : Subring (C p)) : IsClosed {y : E (p + 1) | Core O y} := by
  have : {y : E (p + 1) | Core O y} =
      ⋂ μ : C p, ⋂ ν : C p, ⋂ (_ : RightUnimodular O μ ν), {y | 1 ≤ Nval μ ν y} := by
    ext y; simp [Core]
  rw [this]
  exact isClosed_iInter fun μ => isClosed_iInter fun ν => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_Nval μ ν)

theorem domainD_subset {O : Subring (C p)} {F : Set (E p)} :
    domainD O F ⊆ bubbleDomain O := fun _ hy => interior_subset hy.1

/-- Moving `x ∈ B` up by `t > 0` lands in `B°`. -/
theorem mk_up_mem_interior {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {x : E (p + 1)} (hB : x ∈ bubbleDomain O) {t : ℝ} (ht0 : 0 < t) :
    mk (piV x) (ht x + t) ∈ interior (bubbleDomain O) := by
  set y := mk (piV x) (ht x + t)
  have hyh : ht y = ht x + t := ht_mk _ _
  have hyz : zpart y = zpart x := by rw [zpart_eq, zpart_eq, piV_mk]
  have hpos : 0 < ht y := by rw [hyh]; linarith [hB.1]
  have hC := (mem_bubble_iff_core hO hdisc hB.1).1 hB
  refine mem_interior_of_strict hO hdisc hpos fun μ ν h hμ => ?_
  have h1 := hC μ ν h
  have hμp : 0 < normSq (ι := Fin p) μ := normSq_pos (ι := Fin p) hμ
  have hx0 := hB.1
  simp only [Nval] at h1 ⊢
  rw [hyh, hyz]
  have : ht x ^ 2 * normSq (ι := Fin p) μ < (ht x + t) ^ 2 * normSq (ι := Fin p) μ := by
    apply mul_lt_mul_of_pos_right _ hμp
    nlinarith
  linarith

/-- `D̄ = {x ∈ B : π(x) ∈ F̄}`, the closure taken in `ℋ^{n+1}`. -/
theorem closure_domainD {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) (F : Set (E p)) :
    closure (domainD O F) ∩ {x | 0 < ht x} = bubbleDomain O ∩ piV ⁻¹' closure F := by
  ext x
  constructor
  · rintro ⟨hx, hpos⟩
    refine ⟨?_, ?_⟩
    · have hsub : domainD O F ⊆ {y | Core O y} := fun y hy =>
        (mem_bubble_iff_core hO hdisc (domainD_subset hy).1).1 (domainD_subset hy)
      have := (isClosed_core O).closure_subset_iff.2 hsub hx
      exact (mem_bubble_iff_core hO hdisc hpos).2 this
    · exact map_mem_closure continuous_piV hx fun y hy => hy.2
  · rintro ⟨hB, hF⟩
    refine ⟨?_, hB.1⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    have hxU : x ∈ interior U := mem_interior_iff_mem_nhds.2 hU
    -- go up a little, staying in `interior U`
    have hφ : Continuous fun t : ℝ => mk (piV x) (ht x + t) :=
      (continuous_mk_right (piV x)).comp (continuous_const.add continuous_id)
    have h0 : mk (piV x) (ht x + 0) = x := by rw [add_zero, mk_piV_ht]
    have hnhds : (fun t : ℝ => mk (piV x) (ht x + t)) ⁻¹' interior U ∈ nhds (0 : ℝ) :=
      hφ.continuousAt.preimage_mem_nhds (by rw [h0]; exact isOpen_interior.mem_nhds hxU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
    set t := ε / 2
    set y := mk (piV x) (ht x + t)
    have hyU : y ∈ interior U := hball hmem
    have hyB : y ∈ interior (bubbleDomain O) := mk_up_mem_interior hO hdisc hB (half_pos hε)
    -- then move horizontally into `F`
    set V := interior U ∩ interior (bubbleDomain O)
    have hV : IsOpen V := isOpen_interior.inter isOpen_interior
    have hψ := continuous_mk_left (p := p) (ht x + t)
    have hpre : IsOpen ((fun u => mk u (ht x + t)) ⁻¹' V) := hV.preimage hψ
    have hxpre : piV x ∈ (fun u => mk u (ht x + t)) ⁻¹' V := ⟨hyU, hyB⟩
    obtain ⟨u, hu1, hu2⟩ := (mem_closure_iff.1 hF) _ hpre hxpre
    exact ⟨mk u (ht x + t), interior_subset hu1.1, hu1.2, by rw [Set.mem_preimage, piV_mk]; exact hu2⟩

/-! ### Tiling and disjointness -/

theorem isOpen_domainD {O : Subring (C p)} {F : Set (E p)} (hF : IsOpen F) :
    IsOpen (domainD O F) :=
  isOpen_interior.inter (hF.preimage continuous_piV)

theorem tiling {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)}
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F)
    {x : E (p + 1)} (hx : 0 < ht x) :
    ∃ γ ∈ gammaSet O, ∃ y ∈ closure (domainD O F) ∩ {x | 0 < ht x}, gact γ y = x := by
  obtain ⟨hbdd, γ, hγ, y, hy, hyh⟩ := CliffAuto.Domains.SiegelHeights.siegel_heights hdisc x hx
  have hyact : gact γ x = y := act_eq_of_vec hγ.1 hx hy
  subst hyact
  -- `γ(x)` has maximal height, so lies in `B`
  have hyB : gact γ x ∈ bubbleDomain O := by
    refine mem_B_of_orbit_le hO hdisc hγ hx fun δ hδ y' hy' => ?_
    rw [hyh]
    exact le_csSup hbdd ⟨δ, hδ, y', hy', rfl⟩
  set y := gact γ x
  -- translate by `Γ_∞` so that `π` lands in `F̄`
  obtain ⟨-, -, -, hcov, -⟩ := hF
  obtain ⟨t, ⟨ht1, ht2⟩, u, ⟨hu, -⟩, htu⟩ := hcov (piV y) (Set.mem_univ _)
  have htc : t 1 0 = 0 := (CliffAuto.Domains.moeb_none_iff (q := Q p) t).1 ht2
  set w := mk u (ht y)
  have hw : 0 < ht w := by rw [ht_mk]; exact hyB.1
  have htw : gact t w = y := by
    rw [act_inf hO hdisc ht1 htc hw, piV_mk, htu, ht_mk, mk_piV_ht]
  set h := cliffordAdj (Q p) t
  have hh : IsSL2O (Q p) O h := isSL2O_adj hO ht1
  have hhw : gact h y = w := by
    rw [← htw]; exact act_inv hh.1 ht1.1 (adj_mul_one ht1.1) hw
  have hwB : w ∈ bubbleDomain O := by
    rw [← hhw]
    refine mem_B_of_ht_eq hO hdisc hh hyB ?_
    exact ht_act_inf hO hdisc hh (adj_c_zero htc) hyB.1
  have hwD : w ∈ closure (domainD O F) ∩ {x | 0 < ht x} := by
    rw [closure_domainD hO hdisc F]
    exact ⟨hwB, by rw [Set.mem_preimage, piV_mk]; exact hu⟩
  set g := cliffordAdj (Q p) γ
  have hg : IsSL2O (Q p) O g := isSL2O_adj hO hγ
  refine ⟨g * t, isSL2O_mul hg ht1, w, hwD, ?_⟩
  rw [← act_comp hg.1 ht1.1 hw, htw]
  exact act_inv hg.1 hγ.1 (adj_mul_one hγ.1) hx

theorem disjoint {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)}
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F)
    {γ : M₂} (hγ : IsSL2O (Q p) O γ) {x : E (p + 1)} (hx : x ∈ domainD O F)
    (hγx : gact γ x ∈ domainD O F) : IsPMOne γ := by
  have hxB := domainD_subset hx
  have hyB := domainD_subset hγx
  have hpos := hxB.1
  have hle1 : ht (gact γ x) ≤ ht x := ht_act_le hO hdisc hxB hγ
  set h := cliffordAdj (Q p) γ
  have hh : IsSL2O (Q p) O h := isSL2O_adj hO hγ
  have hle2 : ht (gact h (gact γ x)) ≤ ht (gact γ x) := ht_act_le hO hdisc hyB hh
  rw [act_inv hh.1 hγ.1 (adj_mul_one hγ.1) hpos] at hle2
  have hinf : CliffAuto.Cusps.moeb (Q p) γ none = none := by
    by_contra hne
    have hstrict := ((characterization_of_bubble_domain hO hdisc x hpos).2).1 hx.1
    have := hstrict γ hγ hne _ (act_spec hγ.1 hpos).1
    linarith
  have hc : γ 1 0 = 0 := (CliffAuto.Domains.moeb_none_iff (q := Q p) γ).1 hinf
  obtain ⟨-, -, -, -, hdis⟩ := hF
  refine hdis γ ⟨hγ, hinf⟩ (piV x) hx.2 ?_
  rw [← piV_act_inf hγ hc hpos]
  exact hγx.2

/-! ### The theorem -/

/-- **`T:fundamental-domain`** (auto tex `cliff-revised-revision-01-auto.tex`, label
`T:fundamental-domain`, line 5123):

> Let `F` be an open fundamental domain for `Γ_∞` acting on `V_n` which is the interior of a
> compact convex polytope (for example a Dirichlet domain for `Γ_∞` [Ratcliffe2019, §6.6]).
> The open set `D ⊂ ℋ^{n+1}` given by
> `D = {x_0 + x_1 i_1 + ⋯ + x_n i_n ∈ B° : x_0 + x_1 i_1 + ⋯ + x_{n-1} i_{n-1} ∈ F}`
> is an open fundamental domain for `Γ = PSL_2(O)` acting on `ℋ^{n+1}`, and
> `D̄ = {x ∈ B : x_0 + ⋯ + x_{n-1} i_{n-1} ∈ F̄}`.

`defn:fundamentalDomain` is `IsOpenFundamentalDomain`. Conventions and divergences are in the
module docstring: `Γ` and `Γ_∞` are represented by their matrices in `SL_2(O)` (`e_Γ` is `±1`),
`D̄` is the closure in `ℋ^{n+1}`, `O` is a Clifford-stable discrete subring, and the polytope
hypothesis `_hpoly` is carried but not used. -/
theorem fundamental_domain {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)} (_hpoly : IsPolytopeInterior F)
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F) :
    IsOpenFundamentalDomain {x : E (p + 1) | 0 < ht x} (gammaSet O) gact IsPMOne
        (domainD O F) ∧
      closure (domainD O F) ∩ {x | 0 < ht x} = bubbleDomain O ∩ piV ⁻¹' closure F := by
  refine ⟨⟨isOpen_domainD hF.1, fun x hx => (domainD_subset hx).1, ?_, ?_, ?_⟩,
    closure_domainD hO hdisc F⟩
  · rintro γ hγ y ⟨-, hy⟩
    exact (act_spec hγ.1 hy).2.2.2
  · intro x hx
    exact tiling hO hdisc hF hx
  · intro γ hγ d hd hγd
    exact disjoint hO hdisc hF hγ hd hγd

end CliffAuto.Domains.FundamentalDomain
