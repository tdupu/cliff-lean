import CliffAuto.Domains.FundamentalDomain
import CliffAuto.Algorithms.L5712
import CliffAuto.Orders.WeakEuclidean

/-!
# `T:fundamental-domain-finiteness`: `Σ` is finite, the tiles are locally finite, `D̄` has finitely many sides

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`T:fundamental-domain-finiteness` (L5164-5168, proof L5169-5237), the strengthened statement of
D1 Edit 12.1 (decision D28(a)). It uses `T:fundamental-domain` (L5123), item (3) of
`T:characterization-of-bubble-domain` (L5060), `T:siegel-heights` (L5101), the Magic Formula
`thm:magic` and `E:cx+d` (L5174), and the bubbles `B_g` (L5704-5710).

Main declaration: `fundamental_domain_finiteness`. Supporting: `Dbar` (`D̄`), `ReductionData` and
`CuspDatum` (the input of Step 2), `bubblesMeeting`, `sideRows`.

Proof, following the printed steps:

* `finite_box`: proper discontinuity on boxes `a ≤ x_n ≤ b`, `|π(x)|² ≤ M`, proved directly from
  discreteness of `O` (rows of `γ` and of `Sγ`, `S = (0 -1; 1 0)`, are bounded). This replaces the
  citation [Ratcliffe2019, Thm 5.3.5].
* Step 1: `finite_inf` (`Σ ∩ Γ_∞`, by moving to height 1), `finite_high` (`Σ ∖ Γ_∞` from points
  of height `≥ ε`; such points have height `≤ 1`).
* Step 2: `low_rep` (from `ReductionData`).
* Step 3: `finite_cols` (finitely many first columns `(A, C)` of the `ρ ∈ Γσ_j`).
* Step 4: `near_center` (`|π(w) - p_ρ|² ≤ R_j²`).
* Step 5: `finite_low`; then `sigma_finite`.
* Local finiteness: `locally_finite`, as printed.
* Bubbles and sides: `bubble_of_sigma`, `bubbles_finite`, `Dbar_eq_sides`, `closure_poly`.

Reused: `Domains/FundamentalDomain.lean` (`domainD`, `closure_domainD`, `gammaSet`,
`gammaInfSet`, `bact`, `piV`, `mk`, `act_inf`, `ht_act_inf`, `piV_act_inf`, `ht_act_le`,
`mem_B_of_ht_eq`, `IsPolytopeInterior`, `IsOpenFundamentalDomain`),
`Domains/BubbleDomain.lean` (`Nval`, `Core`, `mem_bubble_iff_core`, `core_zero`,
`one_le_normSq`, `row_facts`), `Domains/SiegelHeights.lean` (`nval_zero_one`),
`Algorithms/L5750.lean` (`act`, `act_spec`, `act_comp`, `act_inv`, `adj_mul_one`, `isSL2O_mul`,
`isSL2O_adj`, `eq_adj_of_mul_eq_one`), `Algorithms/L5712.lean` (`center`, `nval_eq_center`,
`isUnit_of_inMon`).

## Conventions

Those of `Domains/FundamentalDomain.lean`: `C_n = C p` (`n = p + 1`),
`ℋ^{n+1} = {x : E (p + 1) | 0 < ht x}`, `γ(x) = act γ x`, `Γ = PSL_2(O)` represented by its
matrices in `SL_2(O)` (`gammaSet`). `D̄ = Dbar O F = closure D ∩ ℋ^{n+1}`
(`= B ∩ π^{-1}(F̄)` by `closure_domainD`). `Σ` is the set of matrices `γ ∈ SL_2(O)` with
`γD̄ ∩ D̄ ≠ ∅`; this is finite iff its image in `PSL_2(O)` is.

## Divergences

* Hypotheses on `O` and `F`: as in `fundamental_domain` (`O` a Clifford-stable discrete subring;
  `F` the interior of a compact convex polytope and an open fundamental domain for `Γ_∞`).
* **Step 2 is an explicit hypothesis** (`hred : ReductionData O`). The printed Step 2 quotes
  [Elstrodt1988, Prop. 6.3] (this pinpoint has not been checked) and uses `σ_j ∈ SL_2(K)` and
  that `O` is an order. Neither reduction theory nor `K = O ⊗ ℚ` is available here, so
  `ReductionData` records exactly what the proof uses: the covering
  `ℋ^{n+1} = Γ(𝒦 ∪ {h ≥ r} ∪ ⋃_j σ_j{h ≥ r})` (the sets `Q_j` are dropped, since the proof does
  not use them), and per cusp (`CuspDatum`): a discrete set `L` (the lattice `N^{-1}O`) containing
  the entries of `Γσ_j` and of `Γ'_j = σ_j^{-1}Γσ_j`, `C ≠ 0` on `Γσ_j`, and a translation lattice
  `Λ_j ⊂ Γ'_j` with finite covering radius. This follows the precedent of `cor:class-set-finite`.
* "Convex polyhedron with finitely many sides" is formalized as: `D̄` is the intersection of
  finitely many closed half-spaces, namely `ℓ_i(π(x)) ≤ c_i` (vertical half-spaces over the
  polytope `F̄`) and `|cx + d| ≥ 1` (closed exteriors of bubbles, `core_iff_sphere`). That these
  are hyperbolic half-spaces, and that each one gives a side, is not formalized.
* Proof route, where it differs from the printed proof:
  - Proper discontinuity is proved directly (`finite_box`), not cited.
  - Step 3: the lower bound uses `ρ_0 = σ_j` instead of an element with minimal `|C_0|`; any
    fixed element works. The bound on `|A|` uses `ρ^{-1} = (D^* -B^*; -C^* A^*)` mapping `x` to
    `w`, instead of the horoball `H_ρ`.
  - Step 5: representatives are chosen per first column `(A, C)` (a finite set by Step 3),
    rather than per cusp `ρ(∞) = AC^{-1}`. Then `ρ_t^{-1}ρ` and `ρ_{t'}^{-1}γρ_t` have first column
    `(1, 0)`, so they are translations `(1 b; 0 1)` (`same_col`), and the step "`|a| = 1` on
    `Γ'_{j,∞}`" is not needed.
  - Sides: the printed argument follows a geodesic from a point of `D` to `p`. Here a vertical
    ray from `p` is used: the highest point where it leaves the bubbles containing `p` lies on
    one of them and in `D̄`; since `|μx + ν|²` increases with the height, `p` is inside that
    bubble.

## Notes on the printed proof (D1 Edit 12.1, not yet checked by a human)

No step of the printed argument was found to be false. The gaps found while formalizing:

* Step 1 asserts that only finitely many `γ ∈ Γ_∞` have `γF̄ ∩ F̄ ≠ ∅` "because `F̄` is compact";
  this needs proper discontinuity of `Γ_∞` on `V_n`, which is not stated (here it is reduced to
  `finite_box` at height 1).
* Step 5 writes `x = ρ_c(w)` with the representative `ρ_c` directly. This needs the change
  `w ↦ ρ_c^{-1}ρ(w)` and that `Γ'_{j,∞}` preserves heights (`|a| = 1`, shown in Step 2).
* Step 3 calls `m_j` a minimum; only a fixed `ρ_0 ∈ Γσ_j` is needed.
* Sides: "leaves `D̄` through a bubble meeting `D̄`, and it stays inside that bubble afterwards"
  needs that only finitely many bubbles meet a neighbourhood of the exit point, so that a single
  bubble contains the points just after it. This is true (bubbles reaching height `h/2` have
  radius `≥ h/2`) but not said.
* The citation [Elstrodt1988, Prop. 6.3] could not be checked here.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Mobius.Inverses CliffAuto.Mobius.MagicCor
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.ProperInputs
open CliffAuto.Domains.BubbleDomain CliffAuto.Algorithms.L5750
open CliffAuto.Domains.FundamentalDomain

noncomputable section

namespace CliffAuto.Domains.Finiteness

variable {p : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) (C p)
local notation "gact" => CliffAuto.Algorithms.L5750.act
local notation "nsq" => normSq (ι := Fin p)

/-! ### Preliminaries on norms and matrices -/

theorem normSq_reverse {x : C p} (hx : InMon (Q p) x) : nsq (reverse x) = nsq x := by
  have hS := inMon_isScalar hx
  have hb := bar_mul_self_eq (ι := Fin p) hS
  have h1 : nrd (Q p) (reverse x) = algebraMap ℝ (C p) (nsq x) := by
    have e : nrd (Q p) (reverse x) = reverse (bar (Q p) x * x) := by
      rw [nrd, bar_apply, reverse_reverse, reverse.map_mul, bar_apply, reverse_involute,
        reverse_reverse]
    rw [e, show bar (Q p) x * x = algebraMap ℝ (C p) (nsq x) from hb, reverse.commutes]
  have h2 : IsScalar (Q p) (nrd (Q p) (reverse x)) := ⟨_, h1⟩
  exact algebraMap_inj' (ι := Fin p) ((nrd_eq_normSq (ι := Fin p) h2).symm.trans h1)

theorem normSq_add_le (a b : Clf (sumSq (Fin p))) : nsq (a + b) ≤ 2 * nsq a + 2 * nsq b := by
  simp only [normSq, map_add, Finsupp.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by
    nlinarith [sq_nonneg ((iBasis (Fin p)).repr a s - (iBasis (Fin p)).repr b s)]

theorem normSq_neg_gen' {ι : Type*} [Fintype ι] [LinearOrder ι] (d : Clf (sumSq ι)) :
    normSq (-d) = normSq d := by
  simp [normSq]

theorem normSq_neg_C (d : C p) : nsq (-d) = nsq d := normSq_neg_gen' (ι := Fin p) d

theorem isSL2_mul {A B : M₂} (hA : IsSL2 (Q p) A) (hB : IsSL2 (Q p) B) : IsSL2 (Q p) (A * B) :=
  (isSL2O_mul (O := ⊤) ⟨hA, fun _ _ => trivial⟩ ⟨hB, fun _ _ => trivial⟩).1

theorem isSL2_adj {A : M₂} (hA : IsSL2 (Q p) A) : IsSL2 (Q p) (cliffordAdj (Q p) A) :=
  (isSL2O_adj CliffAuto.Algorithms.L5712.isCliffordStable_top ⟨hA, fun _ _ => trivial⟩).1

theorem mul_adj {A : M₂} (hA : IsSL2 (Q p) A) : A * cliffordAdj (Q p) A = 1 :=
  mul_adj_one (isSL2_glg hA) hA.det

theorem adj_mul_eq {A B : M₂} (hA : IsSL2 (Q p) A) (hB : IsSL2 (Q p) B) :
    cliffordAdj (Q p) (A * B) = cliffordAdj (Q p) B * cliffordAdj (Q p) A := by
  refine (eq_adj_of_mul_eq_one (isSL2_mul hA hB) ?_).symm
  rw [mul_assoc, ← mul_assoc (cliffordAdj (Q p) A), adj_mul_one hA, one_mul, adj_mul_one hB]

theorem one_mem_gamma (O : Subring (C p)) : (1 : M₂) ∈ gammaSet O := by
  rw [Matrix.one_fin_two]; exact CliffAuto.Orders.WeakEuclidean.isSL2O_one O

/-- The matrix `S = (0 -1; 1 0) ∈ SL_2(O)`. -/
theorem isSL2O_S (O : Subring (C p)) : IsSL2O (Q p) O !![0, -1; 1, 0] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [CliffAuto.Orders.WeakEuclidean.inMon_zero, CliffAuto.Orders.WeakEuclidean.inMon_one,
        inMon_neg CliffAuto.Orders.WeakEuclidean.inMon_one]
  · simp [pseudodet]
  · simp [zero_mem]
  · simp [zero_mem]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [zero_mem, one_mem]

theorem vec_vecInv {v : C p} (hv : v ∈ Vec (Q p)) : vec p (vecInv p v) = v := by
  obtain ⟨r, w, hrw⟩ := (mem_Vec_iff (Q p) v).1 hv
  have e : v = vec p (r, w) := by rw [vec_apply]; exact hrw
  rw [e, vecInv_vec]

theorem mem_Vec_of_top {κ : M₂} (hκ : IsSL2 (Q p) κ) (h00 : κ 0 0 = 1) : κ 0 1 ∈ Vec (Q p) := by
  have h := hκ.vec_top
  rw [h00, one_mul] at h
  have := transpose_eq_self_of_mem_Vec (q := Q p) h
  rw [transpose_transpose] at this
  rw [this]; exact h

/-- A matrix `(1 b; 0 1) ∈ SL_2(C_n)` acts on `ℋ^{n+1}` by `x ↦ x + b`. -/
theorem act_unipotent {κ : M₂} (hκ : IsSL2 (Q p) κ) (h00 : κ 0 0 = 1) (h10 : κ 1 0 = 0)
    (h11 : κ 1 1 = 1) {u : E (p + 1)} (hu : 0 < ht u) :
    ht (gact κ u) = ht u ∧ zpart (gact κ u) = zpart u + κ 0 1 := by
  have hN : Nval (κ 1 0) (κ 1 1) u = 1 := by
    rw [h10, h11]; exact CliffAuto.Domains.SiegelHeights.nval_zero_one u
  obtain ⟨-, hyn, -, -⟩ := act_spec hκ hu
  refine ⟨by rw [hyn, hN, inv_one, one_mul], ?_⟩
  have hpi := piV_act_inf (O := ⊤) ⟨hκ, fun _ _ => trivial⟩ h10 hu
  have hv : zpart u + κ 0 1 ∈ Vec (Q p) := add_mem (zpart_mem u) (mem_Vec_of_top hκ h00)
  rw [zpart_eq, hpi, bact, gmap, h00, h10, h11, zero_mul, zero_add, Ring.inverse_one, mul_one,
    one_mul, ← zpart_eq]
  exact vec_vecInv hv

/-- Bounds on a row `(μ, ν)` from a bound on `|μx + ν|²`. -/
theorem row_bound {μ ν : C p} (hμ : InMon (Q p) μ) {x : E (p + 1)} {a N M : ℝ} (ha : 0 < a)
    (hx : a ≤ ht x) (hz : nsq (zpart x) ≤ M) (hN : Nval μ ν x ≤ N) :
    nsq μ ≤ N / a ^ 2 ∧ nsq ν ≤ 2 * N + 2 * (N / a ^ 2 * M) := by
  have hμ0 := normSq_nonneg (ι := Fin p) μ
  have hw0 := normSq_nonneg (ι := Fin p) (μ * zpart x + ν)
  have hNdef : Nval μ ν x = ht x ^ 2 * nsq μ + nsq (μ * zpart x + ν) := rfl
  have ha2 : a ^ 2 ≤ ht x ^ 2 := pow_le_pow_left₀ ha.le hx 2
  have h1 : nsq μ ≤ N / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : nsq ν ≤ 2 * nsq (μ * zpart x + ν) + 2 * nsq (μ * zpart x) :=
    normSq_le_add (ι := Fin p) _ _
  have h3 : nsq (μ * zpart x) = nsq μ * nsq (zpart x) :=
    normSq_mul_vec (ι := Fin p) (inMon_isScalar hμ) (zpart_mem x)
  have hz0 := normSq_nonneg (ι := Fin p) (zpart x)
  have h4 : nsq μ * nsq (zpart x) ≤ N / a ^ 2 * M := mul_le_mul h1 hz hz0 (le_trans hμ0 h1)
  have h5 : nsq (μ * zpart x + ν) ≤ N := by nlinarith [sq_nonneg (ht x)]
  nlinarith

/-- `|cx + d|² = x_n / g(x)_n`, bounded by `b / a` when `x_n ≤ b` and `g(x)_n ≥ a`. -/
theorem nval_le_of_act {g : M₂} (hg : IsSL2 (Q p) g) {x : E (p + 1)} (hx : 0 < ht x)
    {a b : ℝ} (ha : 0 < a) (hxb : ht x ≤ b) (hya : a ≤ ht (gact g x)) :
    Nval (g 1 0) (g 1 1) x ≤ b / a := by
  obtain ⟨-, hyn, hN, -⟩ := act_spec hg hx
  have e : Nval (g 1 0) (g 1 1) x * ht (gact g x) = ht x := by
    rw [hyn, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  rw [le_div_iff₀ ha]
  nlinarith

/-- The points with `a ≤ x_n ≤ b` and `|π(x)|² ≤ M`. -/
def Box (a b M : ℝ) : Set (E (p + 1)) := {x | a ≤ ht x ∧ ht x ≤ b ∧ nsq (zpart x) ≤ M}

theorem finite_matrices {S : Set (C p)} (hS : S.Finite) : {γ : M₂ | ∀ i j, γ i j ∈ S}.Finite := by
  have h := Set.Finite.pi (t := fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => S)
    fun _ => Set.Finite.pi fun _ => hS
  refine h.subset fun γ hγ => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  exact hγ

theorem nval_one_zero (y : E (p + 1)) : Nval (1 : C p) 0 y = ht y ^ 2 + nsq (zpart y) := by
  have h1 : normSq (1 : Clf (sumSq (Fin p))) = 1 := by simpa using normSq_algebraMap (ι := Fin p) 1
  unfold Nval
  erw [h1]
  simp only [mul_one, one_mul, add_zero]

/-- **Proper discontinuity on boxes.** Only finitely many `γ ∈ SL_2(O)` move a point of a box
`a ≤ x_n ≤ b`, `|π(x)|² ≤ M` (`a > 0`) into the same box. -/
theorem finite_box {O : Subring (C p)} (hdisc : IsDiscrete O) {a b M : ℝ} (ha : 0 < a) :
    {γ : M₂ | γ ∈ gammaSet O ∧ ∃ x ∈ Box a b M, gact γ x ∈ Box a b M}.Finite := by
  set N1 := b / a
  set N2 := b * (b ^ 2 + M) / a
  set K := max (max (N1 / a ^ 2) (2 * N1 + 2 * (N1 / a ^ 2 * M)))
    (max (N2 / a ^ 2) (2 * N2 + 2 * (N2 / a ^ 2 * M)))
  refine (finite_matrices (hdisc K)).subset ?_
  rintro γ ⟨hγ, x, ⟨hxa, hxb, hxM⟩, ⟨hya, hyb, hyM⟩⟩
  have hx0 : 0 < ht x := lt_of_lt_of_le ha hxa
  set y := gact γ x
  have hy0 : 0 < ht y := lt_of_lt_of_le ha hya
  have hN1 : Nval (γ 1 0) (γ 1 1) x ≤ N1 := nval_le_of_act hγ.1 hx0 ha hxb hya
  -- the matrix `Sγ` has lower row `(a, b)`
  set S : M₂ := !![0, -1; 1, 0]
  have hS : IsSL2O (Q p) O S := isSL2O_S O
  have hSγ : IsSL2 (Q p) (S * γ) := isSL2_mul hS.1 hγ.1
  have hrow0 : (S * γ) 1 0 = γ 0 0 := by simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hrow1 : (S * γ) 1 1 = γ 0 1 := by simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSy : gact (S * γ) x = gact S y := (act_comp hS.1 hγ.1 hx0).symm
  obtain ⟨-, hSyn, hSN, -⟩ := act_spec hS.1 hy0
  have hS10 : S 1 0 = 1 := by simp [S]
  have hS11 : S 1 1 = 0 := by simp [S]
  rw [hS10, hS11, nval_one_zero] at hSyn hSN
  have hN2 : Nval (γ 0 0) (γ 0 1) x ≤ N2 := by
    obtain ⟨-, hzn, hzN, -⟩ := act_spec hSγ hx0
    rw [hrow0, hrow1, hSy, hSyn] at hzn
    rw [hrow0, hrow1] at hzN
    set T := ht y ^ 2 + nsq (zpart y)
    have hT : T ≤ b ^ 2 + M := by
      have : ht y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0.le hyb 2
      linarith
    have e : Nval (γ 0 0) (γ 0 1) x * ht y = ht x * T := by
      field_simp at hzn
      linarith
    rw [le_div_iff₀ ha]
    have hb0 : 0 ≤ b := le_trans hx0.le hxb
    nlinarith [mul_le_mul hxb hT hSN.le hb0]
  have r1 := row_bound (hγ.1.mon 1 0) ha hxa hxM hN1
  have r2 := row_bound (hγ.1.mon 0 0) ha hxa hxM hN2
  intro i j
  refine ⟨hγ.2 i j, ?_⟩
  fin_cases i <;> fin_cases j
  · exact le_trans r2.1 (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans r2.2 (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans r1.1 (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans r1.2 (le_trans (le_max_right _ _) (le_max_left _ _))

/-! ### The closed fundamental domain -/

/-- `D̄`, the closure of `D` in `ℋ^{n+1}`. -/
def Dbar (O : Subring (C p)) (F : Set (E p)) : Set (E (p + 1)) :=
  closure (domainD O F) ∩ {x | 0 < ht x}

theorem mem_Dbar {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} {x : E (p + 1)} :
    x ∈ Dbar O F ↔ x ∈ bubbleDomain O ∧ piV x ∈ closure F := by
  rw [Dbar, closure_domainD hO hdisc F]; rfl

theorem isCompact_closure_of_poly {F : Set (E p)} (hpoly : IsPolytopeInterior F) :
    IsCompact (closure F) := by
  obtain ⟨k, ℓ, c, hK, -, rfl⟩ := hpoly
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hK.isClosed)

/-- `|u|²` is bounded on `F̄`. -/
theorem bound_closure {F : Set (E p)} (hpoly : IsPolytopeInterior F) :
    ∃ M, ∀ u ∈ closure F, nsq (vec p u) ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closure_of_poly hpoly).bddAbove_image
    (continuous_normSq_linear (ι := Fin p) (vec p)).continuousOn
  exact ⟨M, fun u hu => hM ⟨u, hu, rfl⟩⟩

/-- Two points of `B` in one orbit have the same height (item (3) of
`T:characterization-of-bubble-domain`). -/
theorem ht_eq_of_mem_B {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {γ : M₂} (hγ : γ ∈ gammaSet O) {x : E (p + 1)}
    (hx : x ∈ bubbleDomain O) (hy : gact γ x ∈ bubbleDomain O) : ht (gact γ x) = ht x := by
  have h1 := ht_act_le hO hdisc hx hγ
  have h2 := ht_act_le hO hdisc hy (isSL2O_adj hO hγ)
  rw [act_inv (isSL2_adj hγ.1) hγ.1 (adj_mul_one hγ.1) hx.1] at h2
  linarith

/-- For `γ ∈ Γ ∖ Γ_∞`: `γ(x)_n x_n ≤ 1` (from `|c| ≥ 1` and `E:cx+d`). -/
theorem ht_mul_le_one {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {γ : M₂} (hγ : γ ∈ gammaSet O) (hc : γ 1 0 ≠ 0) {x : E (p + 1)} (hx : 0 < ht x) :
    ht (gact γ x) * ht x ≤ 1 := by
  obtain ⟨-, hyn, hN, -⟩ := act_spec hγ.1 hx
  have hc1 : 1 ≤ nsq (γ 1 0) :=
    one_le_normSq (ι := Fin p) hO.2 hdisc (hγ.2 1 0) hc (inMon_isScalar (hγ.1.mon 1 0))
  have hw := normSq_nonneg (ι := Fin p) (γ 1 0 * zpart x + γ 1 1)
  have hNge : ht x ^ 2 ≤ Nval (γ 1 0) (γ 1 1) x := by
    show ht x ^ 2 ≤ ht x ^ 2 * nsq (γ 1 0) + nsq (γ 1 0 * zpart x + γ 1 1)
    nlinarith [sq_nonneg (ht x)]
  rw [hyn, mul_assoc, ← sq, inv_mul_le_iff₀ hN, mul_one]
  exact hNge

/-- `Γ_∞ ∩ Σ` is finite. -/
theorem finite_inf {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (hpoly : IsPolytopeInterior F) :
    {γ : M₂ | γ ∈ gammaSet O ∧ γ 1 0 = 0 ∧ ∃ x ∈ Dbar O F, gact γ x ∈ Dbar O F}.Finite := by
  obtain ⟨MF, hMF⟩ := bound_closure hpoly
  refine (finite_box (M := MF) (b := 1) hdisc one_pos).subset ?_
  rintro γ ⟨hγ, hc, x, hx, hy⟩
  rw [mem_Dbar hO hdisc] at hx hy
  have h1 : (0 : ℝ) < 1 := one_pos
  set x' := mk (piV x) 1
  have hx' : 0 < ht x' := by rw [ht_mk]; exact h1
  refine ⟨hγ, x', ⟨(ht_mk _ _).ge, (ht_mk _ _).le, ?_⟩, ?_⟩
  · rw [zpart_eq, piV_mk]; exact hMF _ hx.2
  · rw [act_inf hO hdisc hγ hc hx', piV_mk, ← piV_act_inf hγ hc hx.1.1]
    refine ⟨by simp [x', ht_mk], by simp [x', ht_mk], ?_⟩
    rw [zpart_eq, piV_mk]; exact hMF _ hy.2

/-- Step 1: for `ε > 0`, the `γ ∈ Σ ∖ Γ_∞` coming from points of height `≥ ε` are finitely
many. -/
theorem finite_high {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (hpoly : IsPolytopeInterior F) {ε : ℝ} (hε : 0 < ε) :
    {γ : M₂ | γ ∈ gammaSet O ∧ γ 1 0 ≠ 0 ∧
      ∃ x ∈ Dbar O F, ε ≤ ht x ∧ gact γ x ∈ Dbar O F}.Finite := by
  obtain ⟨MF, hMF⟩ := bound_closure hpoly
  refine (finite_box (M := MF) (b := 1) hdisc hε).subset ?_
  rintro γ ⟨hγ, hc, x, hx, hεx, hy⟩
  rw [mem_Dbar hO hdisc] at hx hy
  have he := ht_eq_of_mem_B hO hdisc hγ hx.1 hy.1
  have hm := ht_mul_le_one hO hdisc hγ hc hx.1.1
  rw [he] at hm
  have hx1 : ht x ≤ 1 := by nlinarith [hx.1.1]
  refine ⟨hγ, x, ⟨hεx, hx1, ?_⟩, ⟨by rw [he]; exact hεx, by rw [he]; exact hx1, ?_⟩⟩
  · rw [zpart_eq]; exact hMF _ hx.2
  · rw [zpart_eq]; exact hMF _ hy.2

/-- **Local finiteness**: a compact subset of `ℋ^{n+1}` meets only finitely many tiles
`γ D̄`. -/
theorem locally_finite {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (hpoly : IsPolytopeInterior F) {K : Set (E (p + 1))} (hK : IsCompact K)
    (hKH : K ⊆ {x | 0 < ht x}) :
    {γ : M₂ | γ ∈ gammaSet O ∧ ∃ x ∈ Dbar O F, gact γ x ∈ K}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨MF, hMF⟩ := bound_closure hpoly
  obtain ⟨k0, hk0, hmin⟩ := hK.exists_isMinOn hne continuous_ht.continuousOn
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_ht.continuousOn
  obtain ⟨MK, hMK⟩ := hK.bddAbove_image (continuous_normSq_zpart (p := p)).continuousOn
  set ε := ht k0
  have hε : 0 < ε := hKH hk0
  refine (finite_box (M := max MK MF) (b := max R (1 / ε)) hdisc hε).subset ?_
  rintro γ ⟨hγ, x, hx, hyK⟩
  rw [mem_Dbar hO hdisc] at hx
  set y := gact γ x
  have hεy : ε ≤ ht y := hmin hyK
  have hyx : ht y ≤ ht x := ht_act_le hO hdisc hx.1 hγ
  have hyR : ht y ≤ R := hR ⟨y, hyK, rfl⟩
  have hxb : ht x ≤ max R (1 / ε) := by
    by_cases hc : γ 1 0 = 0
    · have := ht_act_inf hO hdisc hγ hc hx.1.1
      exact le_trans (by rw [← this]; exact hyR) (le_max_left _ _)
    · have hm := ht_mul_le_one hO hdisc hγ hc hx.1.1
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hε]
      nlinarith [hx.1.1]
  refine ⟨hγ, x, ⟨by linarith, hxb, ?_⟩, ⟨hεy, le_trans hyR (le_max_left _ _), ?_⟩⟩
  · rw [zpart_eq]; exact le_trans (hMF _ hx.2) (le_max_right _ _)
  · exact le_trans (hMK ⟨y, hyK, rfl⟩) (le_max_left _ _)

/-! ### Translations, centres and matrices with equal first columns -/

/-- The translation `τ_λ = (1 λ; 0 1)`, `x ↦ x + λ`. -/
def trans (l : E p) : M₂ := !![1, vec p l; 0, 1]

theorem isSL2_trans (l : E p) : IsSL2 (Q p) (trans l) := by
  have hv : vec p l ∈ Vec (Q p) := CliffAuto.Mobius.AffineMoebius.vec_mem_Vec l
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [trans, CliffAuto.Orders.WeakEuclidean.inMon_zero,
        CliffAuto.Orders.WeakEuclidean.inMon_one]
    exact CliffAuto.Orders.WeakEuclidean.inMon_of_mem_Vec
      (CliffAuto.Mobius.AffineMoebius.Q_anisotropic p) hv
  · simp [trans, pseudodet]
  · simp only [trans, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
    rw [transpose_eq_self_of_mem_Vec (q := Q p) hv]; exact hv
  · simp [trans, zero_mem]

theorem act_trans (l : E p) {u : E (p + 1)} (hu : 0 < ht u) :
    ht (gact (trans l) u) = ht u ∧ zpart (gact (trans l) u) = zpart u + vec p l :=
  act_unipotent (isSL2_trans l) (by simp [trans]) (by simp [trans]) (by simp [trans]) hu

open CliffAuto.Algorithms.L5712 in
theorem center_mem {g : M₂} (hg : IsSL2 (Q p) g) (hc : g 1 0 ≠ 0) :
    center g ∈ Vec (Q p) :=
  (Vec (Q p)).neg_mem (CliffAuto.Mobius.Isometries.cinv_d_mem (isSL2_glg hg)
    (isUnit_of_inMon (hg.mon 1 0) hc))

open CliffAuto.Algorithms.L5712 in
/-- `E:cx+d` around the centre: `|cx + d|² = |c|² (|π(x) + c^{-1}d|² + x_n²)`. -/
theorem nval_center {g : M₂} (hg : IsSL2 (Q p) g) (hc : g 1 0 ≠ 0) (x : E (p + 1)) :
    Nval (g 1 0) (g 1 1) x = nsq (g 1 0) * (nsq (zpart x - center g) + ht x ^ 2) := by
  rw [nval_eq_center hg hc x]
  congr 1
  exact Real.sq_sqrt (add_nonneg (normSq_nonneg (ι := Fin p) _) (sq_nonneg _))

/-- If `A, B ∈ SL_2(C_n)` have the same first column, then `A^{-1}B = (1 b; 0 1)`. -/
theorem same_col {A B : M₂} (hA : IsSL2 (Q p) A) (hB : IsSL2 (Q p) B) (h0 : A 0 0 = B 0 0)
    (h1 : A 1 0 = B 1 0) :
    IsSL2 (Q p) (cliffordAdj (Q p) A * B) ∧ (cliffordAdj (Q p) A * B) 0 0 = 1 ∧
      (cliffordAdj (Q p) A * B) 1 0 = 0 ∧ (cliffordAdj (Q p) A * B) 1 1 = 1 ∧
      A * (cliffordAdj (Q p) A * B) = B := by
  set τ := cliffordAdj (Q p) A * B
  have hτ : IsSL2 (Q p) τ := isSL2_mul (isSL2_adj hA) hB
  have hcol : ∀ i, τ i 0 = (cliffordAdj (Q p) A * A) i 0 := by
    intro i
    simp only [τ, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  have e0 : τ 0 0 = 1 := by rw [hcol, adj_mul_one hA]; rfl
  have e1 : τ 1 0 = 0 := by rw [hcol, adj_mul_one hA]; rfl
  have e2 : τ 1 1 = 1 := by
    have hd := hτ.det
    simp only [pseudodet, e0, e1, one_mul, map_zero, mul_zero, sub_zero] at hd
    rw [← transpose_transpose (Q p) (τ 1 1), hd, transpose_one']
  refine ⟨hτ, e0, e1, e2, ?_⟩
  rw [← mul_assoc, mul_adj hA, one_mul]

/-! ### Reduction theory (the input of Step 2) -/

/-- The data attached to one cusp class `σ_j(∞)`, `j ≥ 2`, in Step 2 of the printed proof
(from [Elstrodt1988, Prop. 6.3] as cited there, with `σ_j ∈ SL_2(K)`):

* `σ` is `σ_j`;
* `L` is the lattice `N^{-1}O` (`discrete`), with `Γσ_j ∪ Γ'_j ⊆ M_2(N^{-1}O)` (`entries`,
  `conj_entries`), where `Γ'_j = σ_j^{-1}Γσ_j`;
* `ne_zero`: the lower left entry of `ρ ∈ Γσ_j` is nonzero ("`ρ(∞)` is not `Γ`-equivalent to
  `∞`");
* `Λ` is the lattice `Λ_j` of translations of `Γ'_j` (`translations`), with covering radius
  `√R` (`covering`). -/
structure CuspDatum (O : Subring (C p)) where
  σ : M₂
  isSL2 : IsSL2 (Q p) σ
  L : Set (C p)
  discrete : ∀ R : ℝ, {z | z ∈ L ∧ nsq z ≤ R}.Finite
  entries : ∀ g ∈ gammaSet O, ∀ i j, (g * σ) i j ∈ L
  conj_entries : ∀ g ∈ gammaSet O, ∀ i j, (cliffordAdj (Q p) σ * g * σ) i j ∈ L
  ne_zero : ∀ g ∈ gammaSet O, (g * σ) 1 0 ≠ 0
  Λ : Set (E p)
  R : ℝ
  covering : ∀ v : E p, ∃ l ∈ Λ, nsq (vec p v + vec p l) ≤ R
  translations : ∀ l ∈ Λ, ∃ g ∈ gammaSet O, g * σ = σ * trans l

/-- The conclusion of [Elstrodt1988, Prop. 6.3] as used in Step 2: a compact `𝒦 ⊂ ℋ^{n+1}`,
`r > 0` and cusp data `σ_2, …, σ_m` (`σ_1 = 1`) with
`ℋ^{n+1} = Γ(𝒦 ∪ {h ≥ r} ∪ ⋃_{j ≥ 2} σ_j{h ≥ r})`. (The printed version also confines `π(w)`
to compact sets `Q_j`; the proof does not use this.) -/
structure ReductionData (O : Subring (C p)) where
  m : ℕ
  cusp : Fin m → CuspDatum O
  K : Set (E (p + 1))
  compact : IsCompact K
  K_sub : K ⊆ {x | 0 < ht x}
  r : ℝ
  r_pos : 0 < r
  covering : ∀ x : E (p + 1), 0 < ht x → ∃ g ∈ gammaSet O,
    gact g x ∈ K ∨ r ≤ ht (gact g x) ∨ ∃ j w, r ≤ ht w ∧ gact g x = gact (cusp j).σ w

/-- `ε_0`: below every height on `𝒦` and below `r`. -/
theorem exists_eps0 {O : Subring (C p)} (D : ReductionData O) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ D.r ∧ ∀ k ∈ D.K, ε0 ≤ ht k := by
  rcases D.K.eq_empty_or_nonempty with h | hne
  · exact ⟨D.r, D.r_pos, le_rfl, by simp [h]⟩
  obtain ⟨k0, hk0, hmin⟩ := D.compact.exists_isMinOn hne continuous_ht.continuousOn
  exact ⟨min D.r (ht k0), lt_min D.r_pos (D.K_sub hk0), min_le_left _ _,
    fun k hk => le_trans (min_le_right _ _) (hmin hk)⟩

/-- Step 2: a point of `B` of height `< ε_0` is `ρ(w)` with `ρ ∈ Γσ_j`, `h(w) ≥ r`. -/
theorem low_rep {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    (D : ReductionData O) {ε0 : ℝ} (h1 : ε0 ≤ D.r) (h2 : ∀ k ∈ D.K, ε0 ≤ ht k)
    {x : E (p + 1)} (hx : x ∈ bubbleDomain O) (hlow : ht x < ε0) :
    ∃ j, ∃ g ∈ gammaSet O, ∃ w, D.r ≤ ht w ∧ x = gact (g * (D.cusp j).σ) w := by
  obtain ⟨g, hg, hcase⟩ := D.covering x hx.1
  have hle := ht_act_le hO hdisc hx hg
  rcases hcase with hK | hr | ⟨j, w, hw, he⟩
  · linarith [h2 _ hK]
  · linarith
  · have hw0 : 0 < ht w := lt_of_lt_of_le D.r_pos hw
    refine ⟨j, cliffordAdj (Q p) g, isSL2O_adj hO hg, w, hw, ?_⟩
    rw [← act_comp (isSL2_adj hg.1) (D.cusp j).isSL2 hw0, ← he,
      act_inv (isSL2_adj hg.1) hg.1 (adj_mul_one hg.1) hx.1]

/-! ### Steps 3 and 4 -/

/-- Bounds on the second entry of a row when the first is bounded. -/
theorem row_bound2 {μ ν : C p} (hμ : InMon (Q p) μ) {x : E (p + 1)} {N M : ℝ}
    (hz : nsq (zpart x) ≤ M) (hN : Nval μ ν x ≤ N) :
    nsq ν ≤ 2 * N + 2 * (nsq μ * M) := by
  have hμ0 := normSq_nonneg (ι := Fin p) μ
  have h2 : nsq ν ≤ 2 * nsq (μ * zpart x + ν) + 2 * nsq (μ * zpart x) :=
    normSq_le_add (ι := Fin p) _ _
  have h3 : nsq (μ * zpart x) = nsq μ * nsq (zpart x) :=
    normSq_mul_vec (ι := Fin p) (inMon_isScalar hμ) (zpart_mem x)
  have h4 : nsq μ * nsq (zpart x) ≤ nsq μ * M := mul_le_mul_of_nonneg_left hz hμ0
  have h5 : nsq (μ * zpart x + ν) ≤ N := by
    have : Nval μ ν x = ht x ^ 2 * nsq μ + nsq (μ * zpart x + ν) := rfl
    nlinarith [sq_nonneg (ht x)]
  nlinarith

/-- The key comparison of Steps 3 and 4: for `ρ = gσ` with `ρ(u) ∈ B`, `ρ' = g'σ` and
`λ ∈ Λ`, the point `ρ'τ_λ(u)` lies in the orbit of `ρ(u)`, so it is not higher. -/
theorem ht_trans_le {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    (Cd : CuspDatum O) {g g' : M₂} (hg : g ∈ gammaSet O) (hg' : g' ∈ gammaSet O)
    {u : E (p + 1)} (hu : 0 < ht u) (hB : gact (g * Cd.σ) u ∈ bubbleDomain O) {l : E p}
    (hl : l ∈ Cd.Λ) :
    ht (gact (g' * Cd.σ) (gact (trans l) u)) ≤ ht (gact (g * Cd.σ) u) := by
  obtain ⟨gl, hgl, hgle⟩ := Cd.translations l hl
  have hσ := Cd.isSL2
  set h := g' * gl * cliffordAdj (Q p) g
  have hh : h ∈ gammaSet O := isSL2O_mul (isSL2O_mul hg' hgl) (isSL2O_adj hO hg)
  have e : gact (g' * Cd.σ) (gact (trans l) u) = gact h (gact (g * Cd.σ) u) := by
    rw [act_comp (isSL2_mul hg'.1 hσ) (isSL2_trans l) hu, act_comp hh.1 (isSL2_mul hg.1 hσ) hu]
    congr 1
    simp only [h, Matrix.mul_assoc]
    rw [← hgle, ← Matrix.mul_assoc (cliffordAdj (Q p) g) g, adj_mul_one hg.1, Matrix.one_mul]
  rw [e]; exact ht_act_le hO hdisc hB hh

/-- Comparison of `|cx+d|²` at `u` and at `τ_λ(u)`. -/
theorem nval_le_trans {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    (Cd : CuspDatum O) {g g' : M₂} (hg : g ∈ gammaSet O) (hg' : g' ∈ gammaSet O)
    {u : E (p + 1)} (hu : 0 < ht u) (hB : gact (g * Cd.σ) u ∈ bubbleDomain O) {l : E p}
    (hl : l ∈ Cd.Λ) :
    Nval ((g * Cd.σ) 1 0) ((g * Cd.σ) 1 1) u ≤
      Nval ((g' * Cd.σ) 1 0) ((g' * Cd.σ) 1 1) (gact (trans l) u) := by
  have hle := ht_trans_le hO hdisc Cd hg hg' hu hB hl
  obtain ⟨h1, -⟩ := act_trans l hu
  have hu' : 0 < ht (gact (trans l) u) := by rw [h1]; exact hu
  obtain ⟨-, hy1, hN1, -⟩ := act_spec (isSL2_mul hg'.1 Cd.isSL2) hu'
  obtain ⟨-, hy2, hN2, -⟩ := act_spec (isSL2_mul hg.1 Cd.isSL2) hu
  rw [hy1, hy2, h1] at hle
  exact (inv_le_inv₀ hN1 hN2).1 (le_of_mul_le_mul_right hle hu)

open CliffAuto.Algorithms.L5712 in
/-- **Step 4 (bounded links).** If `ρ = gσ` and `ρ(u) ∈ B`, then `|π(u) - p_ρ|² ≤ R`, where
`p_ρ = -C^{-1}D` and `√R` is the covering radius of `Λ`. -/
theorem near_center {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    (Cd : CuspDatum O) {g : M₂} (hg : g ∈ gammaSet O) {u : E (p + 1)} (hu : 0 < ht u)
    (hB : gact (g * Cd.σ) u ∈ bubbleDomain O) :
    nsq (zpart u - center (g * Cd.σ)) ≤ Cd.R := by
  have hρ : IsSL2 (Q p) (g * Cd.σ) := isSL2_mul hg.1 Cd.isSL2
  have hc : (g * Cd.σ) 1 0 ≠ 0 := Cd.ne_zero g hg
  have hv : zpart u - center (g * Cd.σ) ∈ Vec (Q p) :=
    sub_mem (zpart_mem u) (center_mem hρ hc)
  obtain ⟨l, hl, hR⟩ := Cd.covering (vecInv p (zpart u - center (g * Cd.σ)))
  rw [vec_vecInv hv] at hR
  have hNle := nval_le_trans hO hdisc Cd hg hg hu hB hl
  obtain ⟨h1, h2⟩ := act_trans l hu
  rw [nval_center hρ hc, nval_center hρ hc, h1, h2] at hNle
  have hc0 : 0 < nsq ((g * Cd.σ) 1 0) := normSq_pos (ι := Fin p) hc
  have h3 := le_of_mul_le_mul_left hNle hc0
  have e : zpart u + vec p l - center (g * Cd.σ) = zpart u - center (g * Cd.σ) + vec p l := by
    abel
  rw [e] at h3
  linarith

/-- The pairs `(ρ, w)` of Step 2 with `ρ(w) ∈ D̄` of height `< ε_0`. -/
def Good (O : Subring (C p)) (F : Set (E p)) (Cd : CuspDatum O) (r ε0 : ℝ) (ρ : M₂)
    (w : E (p + 1)) : Prop :=
  (∃ g ∈ gammaSet O, ρ = g * Cd.σ) ∧ r ≤ ht w ∧ gact ρ w ∈ Dbar O F ∧ ht (gact ρ w) < ε0

open CliffAuto.Algorithms.L5712 in
/-- **Step 3 (finitely many cusps).** The first columns `(A, C)` of the `ρ` of Step 2 lie in a
finite set. -/
theorem finite_cols {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (hpoly : IsPolytopeInterior F) (Cd : CuspDatum O) {r ε0 : ℝ} (hr : 0 < r) :
    {t : C p × C p | ∃ ρ w, Good O F Cd r ε0 ρ w ∧ t = (ρ 0 0, ρ 1 0)}.Finite := by
  obtain ⟨MF, hMF⟩ := bound_closure hpoly
  have hσ := Cd.isSL2
  have hc0 : Cd.σ 1 0 ≠ 0 := by
    have := Cd.ne_zero 1 (one_mem_gamma O); rwa [Matrix.one_mul] at this
  set C0 := nsq (Cd.σ 1 0)
  set MC := C0 * (Cd.R / r ^ 2) + C0
  set MA := 2 * (ε0 / r) + 2 * (MC * MF)
  refine ((Cd.discrete MA).prod (Cd.discrete MC)).subset ?_
  rintro t ⟨ρ, w, ⟨⟨g, hg, rfl⟩, hrw, hxD, hlow⟩, rfl⟩
  have hw0 : 0 < ht w := lt_of_lt_of_le hr hrw
  rw [mem_Dbar hO hdisc] at hxD
  have hρ : IsSL2 (Q p) (g * Cd.σ) := isSL2_mul hg.1 hσ
  have hMF0 : 0 ≤ MF := le_trans (normSq_nonneg (ι := Fin p) _) (hMF _ hxD.2)
  -- the bound on `C`
  have hC : nsq ((g * Cd.σ) 1 0) ≤ MC := by
    have hv : zpart w - center Cd.σ ∈ Vec (Q p) := sub_mem (zpart_mem w) (center_mem hσ hc0)
    obtain ⟨l, hl, hR⟩ := Cd.covering (vecInv p (zpart w - center Cd.σ))
    rw [vec_vecInv hv] at hR
    have hNle := nval_le_trans hO hdisc Cd hg (one_mem_gamma O) hw0 hxD.1 hl
    rw [Matrix.one_mul] at hNle
    obtain ⟨h1, h2⟩ := act_trans l hw0
    rw [nval_center hσ hc0, h1, h2] at hNle
    have e : zpart w + vec p l - center Cd.σ = zpart w - center Cd.σ + vec p l := by abel
    rw [e] at hNle
    have hge : ht w ^ 2 * nsq ((g * Cd.σ) 1 0) ≤ Nval ((g * Cd.σ) 1 0) ((g * Cd.σ) 1 1) w := by
      have : Nval ((g * Cd.σ) 1 0) ((g * Cd.σ) 1 1) w = ht w ^ 2 * nsq ((g * Cd.σ) 1 0) +
          nsq ((g * Cd.σ) 1 0 * zpart w + (g * Cd.σ) 1 1) := rfl
      linarith [normSq_nonneg (ι := Fin p) ((g * Cd.σ) 1 0 * zpart w + (g * Cd.σ) 1 1)]
    have hC0 : 0 ≤ C0 := normSq_nonneg (ι := Fin p) _
    have hr2 : r ^ 2 ≤ ht w ^ 2 := pow_le_pow_left₀ hr.le hrw 2
    have hR0 : 0 ≤ Cd.R := le_trans (normSq_nonneg (ι := Fin p) _) hR
    have hh2 : 0 < ht w ^ 2 := by positivity
    have key : nsq ((g * Cd.σ) 1 0) * ht w ^ 2 ≤ C0 * Cd.R + C0 * ht w ^ 2 := by
      have := mul_le_mul_of_nonneg_left hR hC0
      nlinarith
    have h4 : nsq ((g * Cd.σ) 1 0) ≤ C0 * Cd.R / ht w ^ 2 + C0 := by
      rw [div_add' _ _ _ hh2.ne', le_div_iff₀ hh2]; linarith
    have h5 : C0 * Cd.R / ht w ^ 2 ≤ C0 * (Cd.R / r ^ 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hR0 (by positivity) hr2) hC0
    linarith
  -- the bound on `A`, from `ρ^{-1} = (D^* -B^*; -C^* A^*)` mapping `ρ(w)` to `w`
  have hA : nsq ((g * Cd.σ) 0 0) ≤ MA := by
    have hadj := isSL2_adj hρ
    have hinv : gact (cliffordAdj (Q p) (g * Cd.σ)) (gact (g * Cd.σ) w) = w :=
      act_inv hadj hρ (adj_mul_one hρ) hw0
    have hN := nval_le_of_act hadj hxD.1.1 hr hlow.le (by rw [hinv]; exact hrw)
    have e10 : cliffordAdj (Q p) (g * Cd.σ) 1 0 = -reverse ((g * Cd.σ) 1 0) := by
      simp [cliffordAdj]
    have e11 : cliffordAdj (Q p) (g * Cd.σ) 1 1 = reverse ((g * Cd.σ) 0 0) := by
      simp [cliffordAdj]
    have hm : InMon (Q p) (-reverse ((g * Cd.σ) 1 0)) := by rw [← e10]; exact hadj.mon 1 0
    have hb := row_bound2 (μ := -reverse ((g * Cd.σ) 1 0)) (ν := reverse ((g * Cd.σ) 0 0))
      (N := ε0 / r) hm (hMF _ hxD.2) (by rw [← e10, ← e11]; exact hN)
    have r1 : nsq (-reverse ((g * Cd.σ) 1 0) : C p) = nsq ((g * Cd.σ) 1 0) := by
      rw [normSq_neg_C]; exact normSq_reverse (hρ.mon 1 0)
    have r2 : nsq (reverse ((g * Cd.σ) 0 0) : C p) = nsq ((g * Cd.σ) 0 0) :=
      normSq_reverse (hρ.mon 0 0)
    rw [r1, r2] at hb
    have := mul_le_mul_of_nonneg_right hC hMF0
    linarith
  exact ⟨⟨Cd.entries g hg 0 0, hA⟩, ⟨Cd.entries g hg 1 0, hC⟩⟩

open CliffAuto.Algorithms.L5712 in
/-- **Step 5.** The `γ ∈ Σ` coming from points `x = ρ(w)` of Step 2 (one cusp class) are
finitely many: with representatives `ρ_t` of the finitely many first columns `t` (Step 3),
`γ = ρ_{t'} (1 b; 0 1) ρ_t^{-1}`, and `b` is bounded by Step 4. -/
theorem finite_low {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (hpoly : IsPolytopeInterior F) (Cd : CuspDatum O) {r ε0 : ℝ}
    (hr : 0 < r) :
    {γ : M₂ | γ ∈ gammaSet O ∧ ∃ x ∈ Dbar O F, ht x < ε0 ∧ gact γ x ∈ Dbar O F ∧
      ∃ g ∈ gammaSet O, ∃ w, r ≤ ht w ∧ x = gact (g * Cd.σ) w}.Finite := by
  set T := {t : C p × C p | ∃ ρ w, Good O F Cd r ε0 ρ w ∧ t = (ρ 0 0, ρ 1 0)}
  have hT : T.Finite := finite_cols hO hdisc hpoly Cd hr
  have hσ := Cd.isSL2
  have hrep : ∀ t : T, ∃ g ∈ gammaSet O, (g * Cd.σ) 0 0 = t.1.1 ∧ (g * Cd.σ) 1 0 = t.1.2 := by
    rintro ⟨t, ρ, w, ⟨⟨g, hg, rfl⟩, -⟩, rfl⟩
    exact ⟨g, hg, rfl, rfl⟩
  choose gr hgr hgr0 hgr1 using hrep
  classical
  let rep : C p × C p → M₂ := fun t => if h : t ∈ T then gr ⟨t, h⟩ * Cd.σ else 1
  have rep_spec : ∀ t (h : t ∈ T), rep t = gr ⟨t, h⟩ * Cd.σ := fun t h => by simp [rep, h]
  obtain ⟨Mc, hMc⟩ := (hT.image fun t => nsq (center (rep t))).bddAbove
  set MB := 8 * Cd.R + 8 * Mc
  have hBf : {b | b ∈ Cd.L ∧ nsq b ≤ MB}.Finite := Cd.discrete MB
  refine ((hT.prod (hT.prod hBf)).image fun z : (C p × C p) × (C p × C p) × C p =>
      rep z.2.1 * !![1, z.2.2; 0, 1] * cliffordAdj (Q p) (rep z.1)).subset ?_
  rintro γ ⟨hγ, x, hxD, hlow, hyD, g, hg, w, hrw, rfl⟩
  have hw0 : 0 < ht w := lt_of_lt_of_le hr hrw
  have hρ : IsSL2 (Q p) (g * Cd.σ) := isSL2_mul hg.1 hσ
  have hxB := ((mem_Dbar hO hdisc).1 hxD).1
  have hyB := ((mem_Dbar hO hdisc).1 hyD).1
  have hht := ht_eq_of_mem_B hO hdisc hγ hxB hyB
  -- the two first columns
  set t : C p × C p := ((g * Cd.σ) 0 0, (g * Cd.σ) 1 0)
  have htT : t ∈ T := ⟨g * Cd.σ, w, ⟨⟨g, hg, rfl⟩, hrw, hxD, hlow⟩, rfl⟩
  have e' : gact ((γ * g) * Cd.σ) w = gact γ (gact (g * Cd.σ) w) := by
    rw [act_comp hγ.1 hρ hw0, Matrix.mul_assoc]
  set t' : C p × C p := (((γ * g) * Cd.σ) 0 0, ((γ * g) * Cd.σ) 1 0)
  have ht'T : t' ∈ T := ⟨(γ * g) * Cd.σ, w, ⟨⟨γ * g, isSL2O_mul hγ hg, rfl⟩, hrw,
    by rw [e']; exact hyD, by rw [e', hht]; exact hlow⟩, rfl⟩
  set gt := gr ⟨t, htT⟩
  set gt' := gr ⟨t', ht'T⟩
  have hgt : gt ∈ gammaSet O := hgr _
  have hgt' : gt' ∈ gammaSet O := hgr _
  have hρt : IsSL2 (Q p) (gt * Cd.σ) := isSL2_mul hgt.1 hσ
  have hρt' : IsSL2 (Q p) (gt' * Cd.σ) := isSL2_mul hgt'.1 hσ
  have c0 : (gt * Cd.σ) 0 0 = (g * Cd.σ) 0 0 := hgr0 ⟨t, htT⟩
  have c1 : (gt * Cd.σ) 1 0 = (g * Cd.σ) 1 0 := hgr1 ⟨t, htT⟩
  -- `ρ = ρ_t τ` with `τ` unipotent
  obtain ⟨hτ, τ00, τ10, τ11, hρτ⟩ := same_col hρt hρ c0 c1
  set τ := cliffordAdj (Q p) (gt * Cd.σ) * (g * Cd.σ)
  set u := gact τ w
  obtain ⟨hu1, -⟩ := act_unipotent hτ τ00 τ10 τ11 hw0
  have hu0 : 0 < ht u := by rw [hu1]; exact hw0
  have hxu : gact (gt * Cd.σ) u = gact (g * Cd.σ) w := by
    rw [act_comp hρt hτ hw0, hρτ]
  -- `γ ρ_t = ρ_{t'} κ` with `κ` unipotent
  have hγρt : IsSL2 (Q p) (γ * (gt * Cd.σ)) := isSL2_mul hγ.1 hρt
  have hcol : ∀ i, (γ * (g * Cd.σ)) i 0 = (γ * (gt * Cd.σ)) i 0 := fun i => by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, c0, c1]
  have d0 : (gt' * Cd.σ) 0 0 = (γ * (gt * Cd.σ)) 0 0 := by
    rw [hgr0 ⟨t', ht'T⟩, ← hcol, ← Matrix.mul_assoc]
  have d1 : (gt' * Cd.σ) 1 0 = (γ * (gt * Cd.σ)) 1 0 := by
    rw [hgr1 ⟨t', ht'T⟩, ← hcol, ← Matrix.mul_assoc]
  obtain ⟨hκ, κ00, κ10, κ11, hρκ⟩ := same_col hρt' hγρt d0 d1
  set κ := cliffordAdj (Q p) (gt' * Cd.σ) * (γ * (gt * Cd.σ))
  have hκeta : κ = !![1, κ 0 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [κ00, κ10, κ11]
  have hγeq : γ = gt' * Cd.σ * κ * cliffordAdj (Q p) (gt * Cd.σ) := by
    rw [hρκ, Matrix.mul_assoc, mul_adj hρt, Matrix.mul_one]
  -- `b = κ_{01} ∈ L`
  have hκL : κ 0 1 ∈ Cd.L := by
    have hh : cliffordAdj (Q p) gt' * γ * gt ∈ gammaSet O :=
      isSL2O_mul (isSL2O_mul (isSL2O_adj hO hgt') hγ) hgt
    have e : κ = cliffordAdj (Q p) Cd.σ * (cliffordAdj (Q p) gt' * γ * gt) * Cd.σ := by
      simp only [κ, adj_mul_eq hgt'.1 hσ, Matrix.mul_assoc]
    rw [e]; exact Cd.conj_entries _ hh 0 1
  -- `b` is bounded (Step 4 twice)
  obtain ⟨-, hz⟩ := act_unipotent hκ κ00 κ10 κ11 hu0
  have hn1 := near_center hO hdisc Cd hgt hu0 (by rw [hxu]; exact hxB)
  have hκu : gact (gt' * Cd.σ) (gact κ u) = gact γ (gact (g * Cd.σ) w) := by
    rw [act_comp hρt' hκ hu0, hρκ, ← act_comp hγ.1 hρt hu0, hxu]
  have hκu0 : 0 < ht (gact κ u) := (act_spec hκ hu0).2.2.2
  have hn2 := near_center hO hdisc Cd hgt' hκu0 (by rw [hκu]; exact hyB)
  have hc1 : nsq (center (gt * Cd.σ)) ≤ Mc := by
    have := hMc ⟨t, htT, rfl⟩; simp only at this; rwa [rep_spec t htT] at this
  have hc2 : nsq (center (gt' * Cd.σ)) ≤ Mc := by
    have := hMc ⟨t', ht'T, rfl⟩; simp only at this; rwa [rep_spec t' ht'T] at this
  have hb : nsq (κ 0 1) ≤ MB := by
    set X := zpart (gact κ u) - center (gt' * Cd.σ)
    set Y := zpart u - center (gt * Cd.σ)
    set Z := center (gt' * Cd.σ) - center (gt * Cd.σ)
    have e : κ 0 1 = (X - Y) + Z := by simp only [X, Y, Z, hz]; abel
    have h1 : nsq ((X - Y) + Z) ≤ 2 * nsq (X - Y) + 2 * nsq Z := normSq_add_le _ _
    have h2 : nsq (X - Y) ≤ 2 * nsq X + 2 * nsq Y := normSq_sub_le (ι := Fin p) _ _
    have h3 : nsq Z ≤ 2 * nsq (center (gt' * Cd.σ)) + 2 * nsq (center (gt * Cd.σ)) :=
      normSq_sub_le (ι := Fin p) _ _
    rw [e]
    linarith
  refine ⟨(t, t', κ 0 1), ⟨htT, ht'T, hκL, hb⟩, ?_⟩
  show rep t' * !![1, κ 0 1; 0, 1] * cliffordAdj (Q p) (rep t) = γ
  rw [rep_spec t htT, rep_spec t' ht'T, ← hκeta, hγeq]

/-- **`Σ` is finite** (Steps 1-5). -/
theorem sigma_finite {O : Subring (C p)} (hO : IsCliffordStable (Q p) O) (hdisc : IsDiscrete O)
    {F : Set (E p)} (hpoly : IsPolytopeInterior F) (D : ReductionData O) :
    {γ : M₂ | γ ∈ gammaSet O ∧ ∃ x ∈ Dbar O F, gact γ x ∈ Dbar O F}.Finite := by
  obtain ⟨ε0, hε0, h1, h2⟩ := exists_eps0 D
  refine (((finite_inf hO hdisc hpoly).union (finite_high hO hdisc hpoly hε0)).union
    (Set.finite_iUnion fun j => finite_low hO hdisc hpoly (D.cusp j) (ε0 := ε0)
      D.r_pos)).subset ?_
  rintro γ ⟨hγ, x, hx, hy⟩
  by_cases hc : γ 1 0 = 0
  · exact Or.inl (Or.inl ⟨hγ, hc, x, hx, hy⟩)
  by_cases hh : ε0 ≤ ht x
  · exact Or.inl (Or.inr ⟨hγ, hc, x, hx, hh, hy⟩)
  push Not at hh
  obtain ⟨j, g, hg, w, hw, hxw⟩ := low_rep hO hdisc D h1 h2 ((mem_Dbar hO hdisc).1 hx).1 hh
  exact Or.inr (Set.mem_iUnion.2 ⟨j, hγ, x, hx, hh, hy, g, hg, w, hw, hxw⟩)

/-! ### Bubbles and sides -/

/-- A bubble `{|μy + ν| = 1}` meeting `D̄` is the bubble of some `γ ∈ Σ`: with `η` completing
`(μ, ν)` and `t ∈ Γ_∞` moving `η(x)` into `D̄`, `γ = tη` has `|c_γ y + d_γ| = |μy + ν|` on
`ℋ^{n+1}`. -/
theorem bubble_of_sigma {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)}
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F) {μ ν : C p}
    (h : RightUnimodular O μ ν) {y : E (p + 1)} (hy : y ∈ Dbar O F)
    (hyb : Nval μ ν y = 1) :
    ∃ γ ∈ gammaSet O, (∃ x ∈ Dbar O F, gact γ x ∈ Dbar O F) ∧
      ∀ z : E (p + 1), 0 < ht z → Nval (γ 1 0) (γ 1 1) z = Nval μ ν z := by
  obtain ⟨a, b, hη⟩ := h
  set η : M₂ := !![a, b; μ, ν]
  have hη10 : η 1 0 = μ := by simp [η]
  have hη11 : η 1 1 = ν := by simp [η]
  rw [mem_Dbar hO hdisc] at hy
  have hy0 := hy.1.1
  obtain ⟨-, hyn, -, -⟩ := act_spec hη.1 hy0
  rw [hη10, hη11, hyb, inv_one, one_mul] at hyn
  have hηB : gact η y ∈ bubbleDomain O := mem_B_of_ht_eq hO hdisc hη hy.1 hyn
  obtain ⟨-, -, -, hcov, -⟩ := hF
  obtain ⟨t, ⟨ht1, ht2⟩, u, ⟨hu, -⟩, htu⟩ := hcov (piV (gact η y)) (Set.mem_univ _)
  have htc : t 1 0 = 0 := (CliffAuto.Domains.moeb_none_iff (q := Q p) t).1 ht2
  set w := mk u (ht (gact η y))
  have hw : 0 < ht w := by rw [ht_mk]; exact hηB.1
  have htw : gact t w = gact η y := by
    rw [act_inf hO hdisc ht1 htc hw, piV_mk, htu, ht_mk, mk_piV_ht]
  set k := cliffordAdj (Q p) t
  have hk : IsSL2O (Q p) O k := isSL2O_adj hO ht1
  have hk0 : k 1 0 = 0 := adj_c_zero htc
  have hkw : gact k (gact η y) = w := by
    rw [← htw]; exact act_inv hk.1 ht1.1 (adj_mul_one ht1.1) hw
  have hwB : w ∈ bubbleDomain O := by
    rw [← hkw]
    exact mem_B_of_ht_eq hO hdisc hk hηB (ht_act_inf hO hdisc hk hk0 hηB.1)
  have hwD : w ∈ Dbar O F := (mem_Dbar hO hdisc).2 ⟨hwB, by rw [piV_mk]; exact hu⟩
  refine ⟨k * η, isSL2O_mul hk hη, ⟨y, (mem_Dbar hO hdisc).2 hy, ?_⟩, fun z hz => ?_⟩
  · rw [← act_comp hk.1 hη.1 hy0, hkw]; exact hwD
  · obtain ⟨-, h1, hN1, -⟩ := act_spec (isSL2_mul hk.1 hη.1) hz
    obtain ⟨-, h2, hN2, hpos⟩ := act_spec hη.1 hz
    have h3 := ht_act_inf hO hdisc hk hk0 hpos
    rw [act_comp hk.1 hη.1 hz, h1, h2] at h3
    rw [hη10, hη11] at h3 hN2
    have := mul_right_cancel₀ hz.ne' h3
    exact inv_injective this

/-- The bubbles meeting `D̄`. -/
def bubblesMeeting (O : Subring (C p)) (F : Set (E p)) : Set (Set (E (p + 1))) :=
  {S | ∃ μ ν : C p, RightUnimodular O μ ν ∧ μ ≠ 0 ∧
    S = {z | 0 < ht z ∧ Nval μ ν z = 1} ∧ (S ∩ Dbar O F).Nonempty}

theorem bubbles_finite {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)} (hpoly : IsPolytopeInterior F)
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F)
    (D : ReductionData O) : (bubblesMeeting O F).Finite := by
  refine ((sigma_finite hO hdisc hpoly D).image
    fun γ => {z : E (p + 1) | 0 < ht z ∧ Nval (γ 1 0) (γ 1 1) z = 1}).subset ?_
  rintro S ⟨μ, ν, h, -, rfl, y, ⟨-, hyb⟩, hyD⟩
  obtain ⟨γ, hγ, hSig, heq⟩ := bubble_of_sigma hO hdisc hF h hyD hyb
  refine ⟨γ, ⟨hγ, hSig⟩, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hz, h1⟩ => ⟨hz, by rw [← heq z hz]; exact h1⟩,
    fun ⟨hz, h1⟩ => ⟨hz, by rw [heq z hz]; exact h1⟩⟩

/-- The rows `(c, d)` of the `γ ∈ Σ ∖ Γ_∞`: the bubbles bounding `D̄`. -/
def sideRows (O : Subring (C p)) (F : Set (E p)) : Set (C p × C p) :=
  {w | ∃ γ ∈ gammaSet O, (∃ x ∈ Dbar O F, gact γ x ∈ Dbar O F) ∧ γ 1 0 ≠ 0 ∧
    w = (γ 1 0, γ 1 1)}

/-- Points of bounded height below a bubble: finitely many rows `(μ, ν)` with `|μx+ν| < 1`. -/
theorem finite_below {O : Subring (C p)} (hdisc : IsDiscrete O) {x : E (p + 1)}
    (hx : 0 < ht x) :
    {w : C p × C p | RightUnimodular O w.1 w.2 ∧ Nval w.1 w.2 x < 1}.Finite := by
  set M := nsq (zpart x)
  refine ((hdisc (1 / ht x ^ 2)).prod (hdisc (2 * 1 + 2 * (1 / ht x ^ 2 * M)))).subset ?_
  rintro ⟨μ, ν⟩ ⟨h, hlt⟩
  obtain ⟨hμ, -, hμO, hνO, -, -⟩ := row_facts h
  have hb := row_bound hμ hx le_rfl le_rfl hlt.le
  exact ⟨⟨hμO, hb.1⟩, hνO, hb.2⟩

/-- `D̄` is cut out of `π^{-1}(F̄)` by the closed exteriors `|cx + d| ≥ 1` of the bubbles of
`Σ ∖ Γ_∞`. -/
theorem Dbar_eq_sides {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)}
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F) :
    Dbar O F = {x | 0 < ht x ∧ piV x ∈ closure F ∧
      ∀ w ∈ sideRows O F, 1 ≤ Nval w.1 w.2 x} := by
  ext x
  constructor
  · intro hx
    have hx' := (mem_Dbar hO hdisc).1 hx
    have hC := (mem_bubble_iff_core hO hdisc hx'.1.1).1 hx'.1
    refine ⟨hx'.1.1, hx'.2, ?_⟩
    rintro _ ⟨γ, hγ, -, -, rfl⟩
    exact hC _ _ (row_of_sl2 hγ)
  rintro ⟨hx0, hxF, hrows⟩
  refine (mem_Dbar hO hdisc).2 ⟨?_, hxF⟩
  refine (mem_bubble_iff_core hO hdisc hx0).2 ?_
  by_contra hcon
  simp only [Core, not_forall, not_le] at hcon
  obtain ⟨μ1, ν1, h1, hlt1⟩ := hcon
  set P := {w : C p × C p | RightUnimodular O w.1 w.2 ∧ Nval w.1 w.2 x < 1}
  have hP : P.Finite := finite_below hdisc hx0
  have hPne : ∀ w ∈ P, w.1 ≠ 0 := by
    rintro ⟨μ, ν⟩ ⟨h, hlt⟩ (rfl : μ = 0)
    have := core_zero hO hdisc h x
    linarith
  set e : C p × C p → ℝ := fun w => (1 - nsq (w.1 * zpart x + w.2)) / nsq w.1
  obtain ⟨w0, hw0P, hmax⟩ :=
    hP.toFinset.exists_max_image e ⟨(μ1, ν1), hP.mem_toFinset.2 ⟨h1, hlt1⟩⟩
  rw [Set.Finite.mem_toFinset] at hw0P
  have hmax' : ∀ w ∈ P, e w ≤ e w0 := fun w hw => hmax w (hP.mem_toFinset.2 hw)
  have hμ0 : 0 < nsq w0.1 := normSq_pos (ι := Fin p) (hPne w0 hw0P)
  have hN0 : ht x ^ 2 * nsq w0.1 + nsq (w0.1 * zpart x + w0.2) < 1 := hw0P.2
  have he0 : ht x ^ 2 < e w0 := by
    show ht x ^ 2 < (1 - nsq (w0.1 * zpart x + w0.2)) / nsq w0.1
    rw [lt_div_iff₀ hμ0]; linarith
  have he0pos : 0 < e w0 := lt_of_le_of_lt (sq_nonneg _) he0
  set s := Real.sqrt (e w0)
  have hs2 : s ^ 2 = e w0 := Real.sq_sqrt he0pos.le
  have hxs : ht x ^ 2 ≤ s ^ 2 := by rw [hs2]; exact he0.le
  set q := mk (piV x) s
  have hqz : zpart q = zpart x := by rw [zpart_eq, zpart_eq, piV_mk]
  have hqh : ht q = s := ht_mk _ _
  have hs0 : 0 < s := Real.sqrt_pos.2 he0pos
  have hNq : ∀ μ ν : C p, Nval μ ν q = s ^ 2 * nsq μ + nsq (μ * zpart x + ν) := by
    intro μ ν
    show ht q ^ 2 * nsq μ + nsq (μ * zpart q + ν) = _
    rw [hqz, hqh]
  -- `q` lies on the bubble of `w0`
  have hq1 : Nval w0.1 w0.2 q = 1 := by
    rw [hNq, hs2]
    show (1 - nsq (w0.1 * zpart x + w0.2)) / nsq w0.1 * nsq w0.1 + _ = 1
    field_simp; ring
  -- `q ∈ B`
  have hqB : q ∈ bubbleDomain O := by
    refine (mem_bubble_iff_core hO hdisc (by rw [hqh]; exact hs0)).2 fun μ ν h => ?_
    by_contra hlt
    push Not at hlt
    have hlt' := hlt
    rw [hNq] at hlt'
    have hμn := normSq_nonneg (ι := Fin p) μ
    have hxlt : Nval μ ν x < 1 := by
      show ht x ^ 2 * nsq μ + nsq (μ * zpart x + ν) < 1
      nlinarith [mul_le_mul_of_nonneg_right hxs hμn]
    have hwP : (μ, ν) ∈ P := ⟨h, hxlt⟩
    have hμp : 0 < nsq μ := normSq_pos (ι := Fin p) (hPne _ hwP)
    have hle := hmax' _ hwP
    have : s ^ 2 < e (μ, ν) := by
      show s ^ 2 < (1 - nsq (μ * zpart x + ν)) / nsq μ
      rw [lt_div_iff₀ hμp]; linarith
    linarith
  have hqD : q ∈ Dbar O F := (mem_Dbar hO hdisc).2 ⟨hqB, by rw [piV_mk]; exact hxF⟩
  obtain ⟨γ, hγ, hSig, heq⟩ := bubble_of_sigma hO hdisc hF hw0P.1 hqD hq1
  have hγx : Nval (γ 1 0) (γ 1 1) x < 1 := by rw [heq x hx0]; exact hw0P.2
  by_cases hc : γ 1 0 = 0
  · have := core_zero hO hdisc (by rw [← hc]; exact row_of_sl2 hγ) x
    rw [hc] at hγx
    linarith
  · have := hrows _ ⟨γ, hγ, hSig, hc, rfl⟩
    linarith

theorem sideRows_finite {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)} (hpoly : IsPolytopeInterior F)
    (D : ReductionData O) : (sideRows O F).Finite := by
  refine ((sigma_finite hO hdisc hpoly D).image fun γ => (γ 1 0, γ 1 1)).subset ?_
  rintro _ ⟨γ, hγ, hSig, -, rfl⟩
  exact ⟨γ, ⟨hγ, hSig⟩, rfl⟩

/-- `F̄` is the compact convex polytope `{u : ℓ_i(u) ≤ c_i}`. -/
theorem closure_poly {O : Subring (C p)} {F : Set (E p)}
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F)
    {k : ℕ} {ℓ : Fin k → E p →L[ℝ] ℝ} {c : Fin k → ℝ}
    (hconv : Convex ℝ {u | ∀ i, ℓ i u ≤ c i}) (hFe : F = interior {u | ∀ i, ℓ i u ≤ c i}) :
    closure F = {u | ∀ i, ℓ i u ≤ c i} := by
  have hclosed : IsClosed {u : E p | ∀ i, ℓ i u ≤ c i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (ℓ i).continuous continuous_const
  have hne : F.Nonempty := by
    obtain ⟨-, -, -, hcov, -⟩ := hF
    obtain ⟨-, -, y, ⟨hy, -⟩, -⟩ := hcov 0 (Set.mem_univ _)
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, closure_empty] at hy
    exact hy
  rw [hFe, hconv.closure_interior_eq_closure_of_nonempty_interior (hFe ▸ hne),
    hclosed.closure_eq]

/-! ### The theorem -/

/-- **`T:fundamental-domain-finiteness`** (auto tex `cliff-revised-revision-01-auto.tex`, label
`T:fundamental-domain-finiteness`, line 5164; proof L5169-5237):

> Let `D` be as in Theorem `T:fundamental-domain`. Then the set
> `Σ = {γ ∈ Γ : γD̄ ∩ D̄ ≠ ∅}` is finite, and the tiles `γD̄`, `γ ∈ Γ`, form a locally finite
> family. In particular, the closed fundamental domain `D̄` intersects finitely many bubbles on
> its boundary, and `D̄` is a convex polyhedron with finitely many sides.

The four conjuncts:

1. `Σ` is finite (as a set of matrices of `SL_2(O)`, which is stronger than in `PSL_2(O)`);
2. local finiteness: every compact `K ⊆ ℋ^{n+1}` meets `γD̄` for finitely many `γ` (the
   definition used in §8 Setup, L5249);
3. the set of bubbles `{y : |μy + ν| = 1}` (`(μ, ν)` right unimodular, `μ ≠ 0`) that meet `D̄` is
   finite;
4. `D̄` is the intersection of finitely many closed half-spaces: the vertical half-spaces
   `ℓ_i(π(x)) ≤ c_i` of the polytope `F̄` and the closed exteriors `|cx + d| ≥ 1` of the finitely
   many bubbles of `Σ ∖ Γ_∞` (`sideRows`).

Hypotheses and divergences (see also the module docstring): `O` is a Clifford-stable discrete
subring (as in `fundamental_domain`); `F` is as in `fundamental_domain`; and the input of Step 2,
[Elstrodt1988, Prop. 6.3] together with `σ_j ∈ SL_2(K)`, is the explicit hypothesis
`hred : ReductionData O`, since reduction theory is in neither Mathlib nor Tau Ceti. -/
theorem fundamental_domain_finiteness {O : Subring (C p)} (hO : IsCliffordStable (Q p) O)
    (hdisc : IsDiscrete O) {F : Set (E p)} (hpoly : IsPolytopeInterior F)
    (hF : IsOpenFundamentalDomain Set.univ (gammaInfSet O) bact IsPMOne F)
    (hred : ReductionData O) :
    {γ : M₂ | γ ∈ gammaSet O ∧ ∃ x ∈ Dbar O F, gact γ x ∈ Dbar O F}.Finite ∧
    (∀ K : Set (E (p + 1)), IsCompact K → K ⊆ {x | 0 < ht x} →
      {γ : M₂ | γ ∈ gammaSet O ∧ ∃ x ∈ Dbar O F, gact γ x ∈ K}.Finite) ∧
    (bubblesMeeting O F).Finite ∧
    ∃ (k : ℕ) (ℓ : Fin k → E p →L[ℝ] ℝ) (c : Fin k → ℝ),
      IsCompact {u | ∀ i, ℓ i u ≤ c i} ∧ Convex ℝ {u | ∀ i, ℓ i u ≤ c i} ∧
      (sideRows O F).Finite ∧ (∀ w ∈ sideRows O F, RightUnimodular O w.1 w.2 ∧ w.1 ≠ 0) ∧
      Dbar O F = {x | 0 < ht x ∧ (∀ i, ℓ i (piV x) ≤ c i) ∧
        ∀ w ∈ sideRows O F, 1 ≤ Nval w.1 w.2 x} := by
  refine ⟨sigma_finite hO hdisc hpoly hred,
    fun K hK hKH => locally_finite hO hdisc hpoly hK hKH,
    bubbles_finite hO hdisc hpoly hF hred, ?_⟩
  obtain ⟨k, ℓ, c, hcpt, hconv, hFe⟩ := hpoly
  have hcl := closure_poly hF hconv hFe
  refine ⟨k, ℓ, c, hcpt, hconv, sideRows_finite hO hdisc ⟨k, ℓ, c, hcpt, hconv, hFe⟩ hred,
    ?_, ?_⟩
  · rintro _ ⟨γ, hγ, -, hc, rfl⟩
    exact ⟨row_of_sl2 hγ, hc⟩
  · rw [Dbar_eq_sides hO hdisc hF, hcl]
    rfl

end CliffAuto.Domains.Finiteness
