import CliffAuto.Domains.BubbleDomain

/-!
# `lem:singly-dominated` (Exclusion Lemma): one hemisphere under another

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`lem:singly-dominated` (L5561-5567, proof L5569-5582), §9 "Bubble Algorithm".

Main declarations:

* `exclusion_lemma`: the statement for a boundary `V` that is any real normed space (the paper's
  boundary `∂ℋ^n = ℝ^{n-1}` is `EuclideanSpace ℝ (Fin (n - 1))`, see `exclusion_lemma_euclidean`).
* `exclusion_lemma_euclidean`: the case `V = ℝ^m`, `ℋ^{m+1} = ℝ^m × ℝ_{>0}`.
* `exclusion_lemma_bubble`: the same statement in the coordinates of
  `Domains/BubbleDomain.lean` and `Domains/Spheres.lean`: centres `P, Q ∈ V_n = Vec(CC_n)`,
  points `x = z + i_n ζ` with `z ∈ V_n`, `ζ > 0`, and `|x - c| = distBdry z ζ c`.

All three follow from `dominated_iff`, stated for a "distance" `‖f x - f y‖` coming from a linear
map `f : V → W` into a real normed space (so that it applies both to `f = id` and to the
coordinate map `V_n → ℝ^{2^{n-1}}`, `z ↦ (z_S)_S`, whose norm is `|z|`).

## Conventions

* A hemisphere of radius `r` and centre `P ∈ ∂ℋ` is
  `H_P = {(R, h) : h > 0, d(R, P)² + h² = r²}` (`hemi`), a subset of `V × ℝ`, the second
  coordinate being the height. The points of the boundary (`h = 0`) are not on the hemisphere,
  as `ℋ` is the open upper half-space.
* "The point `(R, h)` is equal to or beneath the point `(R', h')`" is `R' = R` and `h ≤ h'`
  (beneath means vertically below, which is how the proof reads it: "the height of the point of
  `H_P` above `R`"). "Every point of `H_Q` is equal to or beneath a point of `H_P`" is
  `Dominated`.

## Divergences

* Generalization only: `V` may be any real normed space (the proof uses only the triangle
  inequality and the half-line from `P` through `Q`), and for `dominated_iff` the distance is
  pulled back along a linear map. No hypothesis is added beyond the printed `r, s > 0`.
* Proof route as printed. For "only if" with `P ≠ Q` the point `R` is taken on the half-line
  from `P` through `Q` at distance `t = max(r - d(P,Q), 0) < s` beyond `Q`, which is one choice of
  "a distance slightly less than `s`"; for `P = Q` (or `d(P,Q) = 0`) we take `R = Q` instead of
  an arbitrary half-line (the top of `H_Q` already forces `s ≤ r`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy.
-/

namespace CliffAuto.Algorithms

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Domains

section General

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The pulled-back distance `‖f x - f y‖`. -/
noncomputable def fd (f : V →ₗ[ℝ] W) (x y : V) : ℝ := ‖f x - f y‖

/-- The hemisphere of radius `r` and centre `P`: `{(R, h) : h > 0, d(R, P)² + h² = r²}`. -/
def hemi (f : V →ₗ[ℝ] W) (P : V) (r : ℝ) : Set (V × ℝ) :=
  {x | 0 < x.2 ∧ fd f x.1 P ^ 2 + x.2 ^ 2 = r ^ 2}

/-- Every point of `H_Q` (radius `s`) is equal to or beneath a point of `H_P` (radius `r`). -/
def Dominated (f : V →ₗ[ℝ] W) (P : V) (r : ℝ) (Q : V) (s : ℝ) : Prop :=
  ∀ x ∈ hemi f Q s, ∃ y ∈ hemi f P r, y.1 = x.1 ∧ x.2 ≤ y.2

theorem fd_nonneg (f : V →ₗ[ℝ] W) (x y : V) : 0 ≤ fd f x y := norm_nonneg _

theorem fd_comm (f : V →ₗ[ℝ] W) (x y : V) : fd f x y = fd f y x := norm_sub_rev _ _

theorem fd_triangle (f : V →ₗ[ℝ] W) (x y z : V) : fd f x z ≤ fd f x y + fd f y z := by
  unfold fd
  calc ‖f x - f z‖ = ‖(f x - f y) + (f y - f z)‖ := by abel_nf
    _ ≤ _ := norm_add_le _ _

theorem fd_self (f : V →ₗ[ℝ] W) (x : V) : fd f x x = 0 := by simp [fd]

/-- The core of `lem:singly-dominated`, for the distance `‖f x - f y‖`. -/
theorem dominated_iff (f : V →ₗ[ℝ] W) (P Q : V) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Dominated f P r Q s ↔ fd f P Q + s ≤ r := by
  constructor
  · intro hD
    by_contra hlt
    push Not at hlt
    set d := fd f P Q with hd
    have hd0 : 0 ≤ d := fd_nonneg f P Q
    rcases hd0.eq_or_lt with h0 | hpos
    · -- `d(P,Q) = 0`: compare the tops of the hemispheres, above `R = Q`.
      obtain ⟨y, ⟨hy0, hy⟩, hy1, hle⟩ :=
        hD (Q, s) ⟨hs, by simp [fd_self]⟩
      simp only at hy1 hle
      rw [hy1, fd_comm, ← hd, ← h0] at hy
      nlinarith
    · -- `d(P,Q) > 0`: `R` on the half-line from `P` through `Q`, at distance `t` beyond `Q`.
      set t := max (r - d) 0 with ht
      have ht0 : 0 ≤ t := le_max_right _ _
      have hts : t < s := max_lt (by linarith) hs
      have hdt : r ≤ d + t := by have := le_max_left (r - d) 0; linarith
      set R : V := Q + (t / d) • (Q - P) with hR
      have hw : ‖f Q - f P‖ = d := by rw [hd, fd_comm]; rfl
      have hRQ : fd f R Q = t := by
        have : f R - f Q = (t / d) • (f Q - f P) := by
          simp only [hR, map_add, map_smul, map_sub]; abel
        rw [fd, this, norm_smul, hw, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 hd0)]
        field_simp
      have hRP : fd f R P = d + t := by
        have : f R - f P = (1 + t / d) • (f Q - f P) := by
          simp only [hR, map_add, map_smul, map_sub, add_smul, one_smul]; abel
        rw [fd, this, norm_smul, hw, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + t / d)]
        field_simp
      have hh : 0 < s ^ 2 - t ^ 2 := by nlinarith
      obtain ⟨y, ⟨hy0, hy⟩, hy1, -⟩ :=
        hD (R, Real.sqrt (s ^ 2 - t ^ 2))
          ⟨Real.sqrt_pos.2 hh, by
            simp only; rw [hRQ, Real.sq_sqrt hh.le]; ring⟩
      simp only at hy1
      rw [hy1, hRP] at hy
      nlinarith
  · intro h x ⟨hx0, hx⟩
    set e := fd f x.1 Q
    set D := fd f x.1 P
    set d := fd f P Q
    have he0 : 0 ≤ e := fd_nonneg _ _ _
    have hD0 : 0 ≤ D := fd_nonneg _ _ _
    have hd0 : 0 ≤ d := fd_nonneg _ _ _
    have hes : e < s := by nlinarith
    have hDle : D ≤ e + d := by
      have := fd_triangle f x.1 Q P
      rwa [fd_comm f Q P] at this
    have hpos : 0 < r ^ 2 - D ^ 2 := by nlinarith
    refine ⟨(x.1, Real.sqrt (r ^ 2 - D ^ 2)), ⟨Real.sqrt_pos.2 hpos, ?_⟩, rfl, ?_⟩
    · simp only; rw [Real.sq_sqrt hpos.le]; ring
    · simp only
      apply Real.le_sqrt_of_sq_le
      nlinarith

end General

section Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The hemisphere `H_P` of radius `r` and centre `P ∈ V = ∂ℋ`, in `V × ℝ_{>0}`. -/
def Hemisphere (P : V) (r : ℝ) : Set (V × ℝ) :=
  {x | 0 < x.2 ∧ dist x.1 P ^ 2 + x.2 ^ 2 = r ^ 2}

/-- **`lem:singly-dominated` (Exclusion Lemma), L5561-5567.**
"Let `P, Q` be on the boundary of `ℋ^n`, and consider hemispheres `H_P, H_Q` of radius
`r, s > 0` and center `P, Q` respectively. Then every point of `H_Q` is equal to or beneath a
point of `H_P` if and only if `r ≥ d(P,Q) + s`, where `d` is the usual Euclidean distance."

Stated for a boundary `V` that is any real normed space (generalization; the paper's case is
`exclusion_lemma_euclidean`). "Equal to or beneath" is: same boundary coordinate, height `≤`. -/
theorem exclusion_lemma (P Q : V) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∀ x ∈ Hemisphere Q s, ∃ y ∈ Hemisphere P r, y.1 = x.1 ∧ x.2 ≤ y.2) ↔
      dist P Q + s ≤ r := by
  have hH : ∀ (c : V) (ρ : ℝ), Hemisphere c ρ = hemi (LinearMap.id : V →ₗ[ℝ] V) c ρ := by
    intro c ρ; ext x; simp [Hemisphere, hemi, fd, dist_eq_norm]
  have := dominated_iff (LinearMap.id : V →ₗ[ℝ] V) P Q hr hs
  simp only [Dominated, ← hH] at this
  simpa [fd, dist_eq_norm] using this

/-- `lem:singly-dominated` for the boundary `ℝ^m` of `ℋ^{m+1} = ℝ^m × ℝ_{>0}` (the paper's
`∂ℋ^n` with `n = m + 1`), with the Euclidean distance. -/
theorem exclusion_lemma_euclidean {m : ℕ} (P Q : EuclideanSpace ℝ (Fin m)) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (∀ x ∈ Hemisphere Q s, ∃ y ∈ Hemisphere P r, y.1 = x.1 ∧ x.2 ≤ y.2) ↔
      dist P Q + s ≤ r :=
  exclusion_lemma P Q hr hs

end Metric

section Bubble

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

local notation "𝐐" => sumSq ι
local notation "𝐂" => Clf (sumSq ι)

/-- The coordinate map `CC_n → ℝ^{2^{n-1}}`, `z ↦ (z_S)_S`, into Euclidean space. -/
noncomputable def coordE : 𝐂 →ₗ[ℝ] EuclideanSpace ℝ (Finset ι) :=
  (WithLp.linearEquiv 2 ℝ (Finset ι → ℝ)).symm.toLinearMap ∘ₗ (iBasis ι).equivFun.toLinearMap

theorem norm_coordE_sq (z : 𝐂) : ‖coordE z‖ ^ 2 = normSq z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [coordE, normSq, Real.norm_eq_abs, sq_abs]

/-- The hemisphere (bubble) with centre `c ∈ V_n` and radius `ρ`, in the coordinates of
`Domains/BubbleDomain.lean`: points `x = z + i_n ζ` with `z ∈ V_n`, `ζ > 0`, `|x - c| = ρ`. -/
def bubbleHemi (c : 𝐂) (ρ : ℝ) : Set (𝐂 × ℝ) :=
  {x | x.1 ∈ Vec 𝐐 ∧ 0 < x.2 ∧ distBdry x.1 x.2 c = ρ}

theorem mem_bubbleHemi {c : 𝐂} {ρ : ℝ} (hρ : 0 < ρ) {x : 𝐂 × ℝ} :
    x ∈ bubbleHemi c ρ ↔
      x.1 ∈ Vec 𝐐 ∧ 0 < x.2 ∧ ‖coordE x.1 - coordE c‖ ^ 2 + x.2 ^ 2 = ρ ^ 2 := by
  simp only [bubbleHemi, Set.mem_ofPred_eq, distBdry, ← map_sub, norm_coordE_sq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Real.sqrt_eq_iff_eq_sq (by positivity [normSq_nonneg (x.1 - c)]) hρ.le]

/-- **`lem:singly-dominated` in the bubble coordinates** of `Domains/BubbleDomain.lean`:
for `P, Q ∈ V_n` and `r, s > 0`, every point of the bubble `H_Q` of radius `s` is equal to or
beneath a point of the bubble `H_P` of radius `r` iff `r ≥ |P - Q| + s`. -/
theorem exclusion_lemma_bubble {P Q : 𝐂} (hP : P ∈ Vec 𝐐) (hQ : Q ∈ Vec 𝐐) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (∀ x ∈ bubbleHemi Q s, ∃ y ∈ bubbleHemi P r, y.1 = x.1 ∧ x.2 ≤ y.2) ↔
      Real.sqrt (normSq (P - Q)) + s ≤ r := by
  let f : ↥(Vec 𝐐) →ₗ[ℝ] EuclideanSpace ℝ (Finset ι) := coordE ∘ₗ (Vec 𝐐).subtype
  have hfd : fd f ⟨P, hP⟩ ⟨Q, hQ⟩ = Real.sqrt (normSq (P - Q)) := by
    rw [← norm_coordE_sq, Real.sqrt_sq (norm_nonneg _), map_sub]; rfl
  rw [← hfd, ← dominated_iff f ⟨P, hP⟩ ⟨Q, hQ⟩ hr hs]
  constructor
  · intro hD x hx
    obtain ⟨y, hy, hy1, hle⟩ := hD (x.1.1, x.2)
      ((mem_bubbleHemi hs).2 ⟨x.1.2, hx.1, hx.2⟩)
    obtain ⟨-, hy0, hyd⟩ := (mem_bubbleHemi hr).1 hy
    refine ⟨(x.1, y.2), ⟨hy0, ?_⟩, rfl, hle⟩
    simpa [fd, f, hy1] using hyd
  · intro hD x hx
    obtain ⟨hxV, hx0, hxd⟩ := (mem_bubbleHemi hs).1 hx
    obtain ⟨y, ⟨hy0, hyd⟩, hy1, hle⟩ := hD (⟨x.1, hxV⟩, x.2) ⟨hx0, by simpa [fd, f] using hxd⟩
    refine ⟨(x.1, y.2), (mem_bubbleHemi hr).2 ⟨hxV, hy0, ?_⟩, rfl, hle⟩
    rw [hy1] at hyd
    simpa [fd, f] using hyd

end Bubble

end CliffAuto.Algorithms
