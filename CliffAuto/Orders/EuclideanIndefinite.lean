import CliffAuto.Orders.EuclideanBridgeFull
import CliffAuto.Orders.InMonNondegenerate

/-!
# The copies of `def:clifford-euclidean` disagree for a nondegenerate indefinite form

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`def:clifford-euclidean` (L2947-2960). NIGHT-QUEUE item 22 (AUDIT-2026-11-13 §6 gap 2).
`EuclideanBridgeFull` shows that the three Lean copies agree when `InMon` and `cliffordMonoid`
agree on `𝒪`, in particular under strong anisotropy and for positive definite forms, and differ
for the zero form. This file settles the nondegenerate indefinite case **negatively**
(outcome (a)): nondegeneracy alone does not make the copies agree.

## Results

1. General mechanism (`covering_and_not_weak`): let `q` be any rational form and
   `e = clfι q w ≠ 0` with `q w = 0` (so `e² = 0`). On the `*`-stable subring
   `ℤ[e] = {a + b e}` (`nilO`):
   * `covering_nilO`: the `CoveringRadius` predicate (`cliffordMonoid` reading) holds for
     `N(a + b e) = |a|`. Remainders may be the nilpotent Clifford vectors `b e`, which lie in
     `cliffordMonoid`, are zero-divisors, and have `N = 0`.
   * `not_weak_nilO`: the `WeakEuclidean` predicate (`InMon = C^× ∪ {0}` reading) fails for
     every norm `N`. In that reading the remainder must be `0` or a unit, and dividing
     `a + (b+1) e` by `a + b e` with `|a| ≥ 2` gives an infinite descent of `N`.
2. `three_copies_d₂`: for the nondegenerate (`wSumSq_d₂_nondegenerate`), indefinite,
   isotropic form `x² - y²` (`wSumSq ![1, -1]`, `e = clfι (1, 1)`), the `Orders.Clifford`
   predicate holds on the corresponding subring `nilO'` of `CliffordAlgebra (mathlibForm d₂)`,
   the `CoveringRadius` predicate holds on `mapO d₂ nilO' = ℤ[e]`, and the `WeakEuclidean`
   predicate fails on it for every norm. The two `defn:CliffordGroup`-monoid copies agree here;
   the `C^× ∪ {0}` copy differs. `covering_and_not_weak_hyp`: the same for the hyperbolic plane
   `q = x y` of `InMonNondegenerate` (item 11), with `e = clfι (1, 0)`.
3. Anisotropic but indefinite forms. `IsStronglyAnisotropic q ρ` (`def:strongly-anisotropic`,
   the hypothesis of `weakWith_iff_coveringWith_of_strong`, together with `ρ 1 = 1` and
   nondegeneracy) asks that the big form `a ↦ ρ(a ā)` on the whole algebra `Clf q` is
   anisotropic. Anisotropy of `q` does not imply it. For `x² - 2y²` (`wSumSq ![1, -2]`):
   * `wSumSq_d₃_anisotropic`: it is anisotropic over `ℚ`;
   * `not_stronglyAnisotropic_d₃`: it is not strongly anisotropic for any `ρ`, because the
     Clifford vector `p = 1 + clfι (1, 1)` is nonzero with `p p̄ = 1 + q(1, 1) = 0`;
   * `inMon_ne_cliffordMonoid_d₃`: `p ∈ cliffordMonoid` but `p ∉ InMon`, so the monoid
     hypothesis of `weakWith_iff_coveringWith_of_mon` also fails.
   So `_of_strong` does not cover `x² - 2y²`. This file does not decide whether the
   Euclidean predicates themselves disagree for `x² - 2y²`: `p` is a zero-divisor with
   `p² = 2p`, not nilpotent, so the argument of (1) does not apply directly.

## Limits

`ℤ[e]` is a `*`-stable subring of rank `2`, not an order (an order in `Clf` of a binary form
has rank `4`). All three Lean predicates are stated for an arbitrary `Subring`, so they
genuinely disagree as Lean predicates. The manuscript states the definition only for
`*`-stable orders, and this file does not decide whether some *order* of an isotropic Clifford
algebra separates the copies.

## Manuscript bearing

* The manuscript's reading of `R^mon` in `def:clifford-euclidean` is `defn:CliffordGroup`
  (L2944 "Recall that `R^mon` denotes the Clifford monoid ... (Definition
  defn:CliffordGroup)"; also L639), that is the `CoveringRadius` / `Orders.Clifford` copy.
  `C^× ∪ {0}` (L404) is introduced only for the definite `C_n`. So the faithful copies are the
  two that agree here, and the `WeakEuclidean` copy should be used only under the
  hypotheses of `EuclideanBridgeFull` (strong anisotropy, or positive definite).
* No manuscript statement applies `def:clifford-euclidean` to an isotropic form. Every
  concrete use is positive definite: `thm:small-covering-radius-euclidean` (L3209, "positive
  definite"), `prop:lipschitz-euclidean` (L6191), the order `𝒪_4` in `(-1,-1,-1 / ℚ)`
  (L3165, L6635), and the definite quaternion examples (L3193-3194). Algorithm `alg:gcd`
  (L3000) explicitly assumes that `0` is the only zero-divisor in `R^mon`.
* `cor:Euclidean-implies-unimodular` (L3135-3137) carries no such hypothesis, but its proof
  (L3141-3150) runs the division chain "until `r_i = 0` is reached", which uses
  `N(r) = 0 ⇒ r = 0`. In the manuscript's reading this fails for isotropic forms, as the
  nilpotent remainders of `covering_nilO` show (`N(b e) = 0`, `b e ≠ 0`). The Lean version
  `WeakEuclidean.euclidean_implies_unimodular_rat` assumes the paravector norm is anisotropic.
  No manuscript claim is contradicted, because the corollary is only applied to definite
  orders, but the hypothesis is implicit.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker) on 2026-11-13, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated and checked by the Lean kernel; their fidelity to the
manuscript has NOT been reviewed by a human. Responsibility for the mathematics stays with the
human authors.
-/

namespace CliffAuto.Orders.EuclideanIndefinite

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation
open CliffAuto.Orders.ClosedUnderConj CliffAuto.Orders.EuclideanBridgeFull

section General

variable {W : Type*} [AddCommGroup W] [Module ℚ W] (q : QuadraticForm ℚ W) (w : W)

/-- `mk a b = a + b e` with `e = clfι q w`, for integers `a, b`. -/
def mk (a b : ℤ) : Clf q := a • (1 : Clf q) + b • clfι q w

variable {q w}

theorem mk_add (a b c d : ℤ) : mk q w a b + mk q w c d = mk q w (a + c) (b + d) := by
  simp only [mk, add_smul]; abel

theorem mk_neg (a b : ℤ) : -mk q w a b = mk q w (-a) (-b) := by
  simp only [mk, neg_smul, neg_add]

theorem mk_zero : mk q w 0 0 = 0 := by simp [mk]

theorem mk_one : mk q w 1 0 = 1 := by simp [mk]

theorem e_sq (hw : q w = 0) : clfι q w * clfι q w = 0 := by
  rw [clfι_sq, hw, map_zero, neg_zero]

theorem mk_mul (hw : q w = 0) (a b c d : ℤ) :
    mk q w a b * mk q w c d = mk q w (a * c) (a * d + b * c) := by
  simp only [mk, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, e_sq hw,
    smul_zero, add_zero, add_smul]
  rw [mul_comm b c]; abel

theorem e_mul_mk (hw : q w = 0) (a b : ℤ) : clfι q w * mk q w a b = a • clfι q w := by
  simp only [mk, mul_add, mul_smul_comm, mul_one, e_sq hw, smul_zero, add_zero]

theorem zsmul_e_eq_zero (hne : clfι q w ≠ 0) {n : ℤ} (h : n • clfι q w = 0) : n = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  rcases smul_eq_zero.1 h with h | h
  · exact_mod_cast h
  · exact absurd h hne

theorem mk_inj (hw : q w = 0) (hne : clfι q w ≠ 0) {a b c d : ℤ} :
    mk q w a b = mk q w c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg (clfι q w * ·) h
    simp only [e_mul_mk hw] at h1
    have hac : a = c := by
      have := zsmul_e_eq_zero hne (show (a - c) • clfι q w = 0 by rw [sub_smul, h1, sub_self])
      omega
    subst hac
    refine ⟨rfl, ?_⟩
    have h2 : (b - d) • clfι q w = 0 := by
      simp only [mk] at h
      rw [sub_smul]; exact sub_eq_zero.2 (add_left_cancel h)
    have := zsmul_e_eq_zero hne h2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem mk_eq_zero (hw : q w = 0) (hne : clfι q w ≠ 0) {a b : ℤ} :
    mk q w a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [show (0 : Clf q) = mk q w 0 0 from mk_zero.symm, mk_inj hw hne]

theorem mk_mem_Vec (a b : ℤ) : mk q w a b ∈ Vec q := by
  have h1 : (1 : Clf q) ∈ Vec q := by simpa using algebraMap_mem_Vec q (1 : ℚ)
  exact add_mem (zsmul_mem h1 _) (zsmul_mem (clfι_mem_Vec q w) _)

theorem transpose_mk (a b : ℤ) : transpose q (mk q w a b) = mk q w a b :=
  transpose_eq_self_of_mem_Vec q (mk_mem_Vec a b)

theorem mk_comm (hw : q w = 0) (a b c d : ℤ) :
    mk q w a b * mk q w c d = mk q w c d * mk q w a b := by
  rw [mk_mul hw, mk_mul hw, mul_comm a c, add_comm (a * d), mul_comm a d, mul_comm b c]

/-- The `*`-stable subring `ℤ[e] = {a + b e : a, b ∈ ℤ}` generated by a square-zero Clifford
vector `e = clfι q w` (`q w = 0`). It is not an order: it has rank `2`. -/
def nilO (hw : q w = 0) : Subring (Clf q) where
  carrier := {x | ∃ a b : ℤ, x = mk q w a b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, mk_mul hw a b c d⟩
  one_mem' := ⟨1, 0, mk_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, mk_add a b c d⟩
  zero_mem' := ⟨0, 0, mk_zero.symm⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, _, mk_neg a b⟩

theorem mem_nilO (hw : q w = 0) {x : Clf q} : x ∈ nilO hw ↔ ∃ a b : ℤ, x = mk q w a b :=
  Iff.rfl

theorem mk_mem_nilO (hw : q w = 0) (a b : ℤ) : mk q w a b ∈ nilO hw := ⟨a, b, rfl⟩

open Classical in
/-- The norm `N(a + b e) = |a|` on `ℤ[e]` (and `0` off `ℤ[e]`). -/
noncomputable def nilNorm (q : QuadraticForm ℚ W) (w : W) (x : Clf q) : ℕ :=
  if h : ∃ a b : ℤ, x = mk q w a b then h.choose.natAbs else 0

theorem nilNorm_mk (hw : q w = 0) (hne : clfι q w ≠ 0) (a b : ℤ) :
    nilNorm q w (mk q w a b) = a.natAbs := by
  have h : ∃ a' b' : ℤ, mk q w a b = mk q w a' b' := ⟨a, b, rfl⟩
  unfold nilNorm
  split
  next h' =>
    obtain ⟨b', hb'⟩ := h'.choose_spec
    rw [← ((mk_inj hw hne).1 hb').1]
  next h' => exact absurd h h'

theorem isZeroDivisor_mk_iff (hw : q w = 0) (hne : clfι q w ≠ 0) (a b : ℤ) :
    CoveringRadius.IsZeroDivisorIn q (nilO hw) (mk q w a b) ↔ a = 0 := by
  constructor
  · rintro ⟨y, ⟨c, d, rfl⟩, hy, h⟩
    by_contra ha
    have h' : mk q w a b * mk q w c d = 0 := h.elim id fun h => by rwa [mk_comm hw] at h
    rw [mk_mul hw, mk_eq_zero hw hne] at h'
    obtain ⟨h1, h2⟩ := h'
    have hc : c = 0 := (mul_eq_zero.1 h1).resolve_left ha
    subst hc
    have hd : d = 0 := by
      simp only [mul_zero, add_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_left ha
    exact hy ((mk_eq_zero hw hne).2 ⟨rfl, hd⟩)
  · rintro rfl
    refine ⟨mk q w 0 1, mk_mem_nilO hw 0 1, fun h => ?_, Or.inl ?_⟩
    · exact one_ne_zero ((mk_eq_zero hw hne).1 h).2
    · rw [mk_mul hw]; simp [mk_zero]

theorem weak_isZeroDivisor_mk_iff (hw : q w = 0) (hne : clfι q w ≠ 0) (a b : ℤ) :
    WeakEuclidean.IsZeroDivisorIn (nilO hw) (mk q w a b) ↔ a = 0 :=
  isZeroDivisor_mk_iff hw hne a b

theorem inMon_mk_of_ne (hw : q w = 0) {a : ℤ} (ha : a ≠ 0) (b : ℤ) : InMon q (mk q w a b) := by
  have hc : ((a * a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero ha ha
  have hval : mk q w (a * a) 0 = algebraMap ℚ (Clf q) ((a * a : ℤ) : ℚ) := by
    simp only [mk, zero_smul, add_zero, map_intCast, Int.smul_one_eq_cast]
  have h1 : mk q w a b * mk q w a (-b) = algebraMap ℚ (Clf q) ((a * a : ℤ) : ℚ) := by
    rw [mk_mul hw, ← hval]; congr 1; ring
  have h2 : mk q w a (-b) * mk q w a b = algebraMap ℚ (Clf q) ((a * a : ℤ) : ℚ) := by
    rw [mk_mul hw, ← hval]; congr 1; ring
  have hu := isUnit_of_mul_eq q hc h1 h2
  exact Or.inr ⟨hu.unit, Subgroup.subset_closure (show (hu.unit : Clf q) ∈ Vec q from
    mk_mem_Vec a b), rfl⟩

theorem eq_zero_of_inMon_of_sq {x : Clf q} (hx : InMon q x) (h : x * x = 0) : x = 0 := by
  rcases hx with h0 | ⟨u, -, rfl⟩
  · exact h0
  · calc (u : Clf q) = ↑u⁻¹ * (u * u) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h, mul_zero]

theorem not_inMon_mk_zero (hw : q w = 0) (hne : clfι q w ≠ 0) {b : ℤ} (hb : b ≠ 0) :
    ¬ InMon q (mk q w 0 b) := fun h => by
  have := eq_zero_of_inMon_of_sq h (by rw [mk_mul hw]; simp [mk_zero])
  exact hb ((mk_eq_zero hw hne).1 this).2

/-- **`CoveringRadius` holds.** For a square-zero vector `e = clfι q w ≠ 0`, the subring
`ℤ[e]` is right Clifford-Euclidean in the `cliffordMonoid` reading, for `N(a + b e) = |a|`:
divide `y = c + d e` by `x = a + b e` (`a ≠ 0`) with `t = ⌊c/a⌋`, remainder
`(c mod a) + (d - b t) e`, which lies in `cliffordMonoid` because it is a Clifford vector
(possibly a nilpotent one, of norm `0`). -/
theorem covering_nilO (hw : q w = 0) (hne : clfι q w ≠ 0) :
    CoveringRadius.IsRightCliffordEuclideanWith q (nilO hw) (nilNorm q w) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    rw [transpose_mk]; exact mk_mem_nilO hw a b
  · rintro _ ⟨a, b, rfl⟩ -
    rw [nilNorm_mk hw hne, isZeroDivisor_mk_iff hw hne]
    exact Int.natAbs_eq_zero
  · rintro _ ⟨a, b, rfl⟩ - _ ⟨c, d, rfl⟩ - hN -
    rw [nilNorm_mk hw hne] at hN
    have ha : a ≠ 0 := Int.natAbs_pos.1 hN
    refine ⟨mk q w (c / a) 0, ⟨mk_mem_nilO hw _ _, mk_mem_Vec _ _⟩,
      mk q w (c % a) (d - b * (c / a)), mk_mem_nilO hw _ _,
      para_mem_cliffordMonoid q (mk_mem_Vec _ _), ?_, ?_⟩
    · rw [mk_mul hw, mk_add, mk_inj hw hne]
      exact ⟨by linarith [Int.mul_ediv_add_emod c a], by ring⟩
    · rw [nilNorm_mk hw hne, nilNorm_mk hw hne]
      have h0 := Int.emod_nonneg c ha
      have h1 := Int.emod_lt c ha
      omega

/-- **`WeakEuclidean` fails for every norm.** For a square-zero vector `e = clfι q w ≠ 0`, the
subring `ℤ[e]` is not right Clifford-Euclidean in the `InMon` reading (`C^× ∪ {0}`), for any
`N`. Proof: on `ℤ[e] ∩ InMon` the elements `a + b e` with `a ≠ 0` are units, hence have
`N > 0`; the elements `b e` with `b ≠ 0` are not in `InMon`. Dividing `y = a + (b+1) e` by
`x = a + b e` with `|a| ≥ 2` forces a remainder `r = r₀ + r₁ e ∈ InMon` with `a ∣ r₀`; `r₀ = 0`
forces `r = 0` and then `a ∣ 1`, so `|r₀| ≥ |a| ≥ 2` and `N r < N x`: an infinite descent. -/
theorem not_weak_nilO (hw : q w = 0) (hne : clfι q w ≠ 0) :
    ¬ WeakEuclidean.IsRightCliffordEuclidean (nilO hw) := by
  rintro ⟨N, -, hzd, hdiv⟩
  have hpos : ∀ a b : ℤ, a ≠ 0 → 0 < N (mk q w a b) := fun a b ha =>
    Nat.pos_of_ne_zero fun h0 => ha ((weak_isZeroDivisor_mk_iff hw hne a b).1
      ((hzd _ (mk_mem_nilO hw a b) (inMon_mk_of_ne hw ha b)).1 h0))
  have step : ∀ a b : ℤ, 2 ≤ a.natAbs →
      ∃ a' b' : ℤ, 2 ≤ a'.natAbs ∧ N (mk q w a' b') < N (mk q w a b) := by
    intro a b ha
    have ha0 : a ≠ 0 := by omega
    obtain ⟨t, ht, -, r, hr, hrm, hy, hlt⟩ := hdiv _ (mk_mem_nilO hw a b)
      (inMon_mk_of_ne hw ha0 b) (mk q w a (b + 1)) (mk_mem_nilO hw _ _)
      (inMon_mk_of_ne hw ha0 _) (hpos a b ha0)
      (by rw [transpose_mk]; exact mul_mem (mk_mem_nilO hw _ _) (mk_mem_nilO hw _ _))
      (by rw [transpose_mk, mk_mul hw]; exact mk_mem_Vec _ _)
    obtain ⟨s, u, rfl⟩ := (mem_nilO hw).1 ht
    obtain ⟨r0, r1, rfl⟩ := (mem_nilO hw).1 hr
    rw [mk_mul hw, mk_add, mk_inj hw hne] at hy
    obtain ⟨h1, h2⟩ := hy
    by_cases hr0 : r0 = 0
    · subst hr0
      have hr1 : r1 = 0 := by
        by_contra h
        exact not_inMon_mk_zero hw hne h hrm
      subst hr1
      have hs : 1 - s = 0 := by
        have : a * (1 - s) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left ha0
      have hau : a * u = 1 := by
        have : s = 1 := by omega
        subst this; linarith
      exfalso
      have := congrArg Int.natAbs hau
      rw [Int.natAbs_mul, Int.natAbs_one] at this
      have := Nat.eq_one_of_mul_eq_one_right this
      omega
    · refine ⟨r0, r1, ?_, hlt⟩
      have hr0' : r0 = a * (1 - s) := by linarith
      have hs : 1 - s ≠ 0 := fun h => hr0 (by rw [hr0', h, mul_zero])
      have hpos' : 0 < (1 - s).natAbs := Int.natAbs_pos.2 hs
      rw [hr0', Int.natAbs_mul]
      nlinarith
  have key : ∀ n a b, N (mk q w a b) = n → 2 ≤ a.natAbs → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hn ha
      obtain ⟨a', b', ha', hlt⟩ := step a b ha
      exact ih _ (hn ▸ hlt) a' b' rfl ha'
  exact key _ 2 0 rfl (by decide)

/-- **The `InMon` and `cliffordMonoid` readings of `def:clifford-euclidean` disagree** on
`ℤ[e]` whenever `q` has a nonzero square-zero vector `e = clfι q w` (`q w = 0`):
the `CoveringRadius` predicate holds (for `N(a + b e) = |a|`) and the `WeakEuclidean` predicate
fails for every `N`. -/
theorem covering_and_not_weak (hw : q w = 0) (hne : clfι q w ≠ 0) :
    (∃ N, CoveringRadius.IsRightCliffordEuclideanWith q (nilO hw) N) ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean (nilO hw) :=
  ⟨⟨_, covering_nilO hw hne⟩, not_weak_nilO hw hne⟩

end General

/-! ### The form `x² - y²` in `wSumSq` form, and the three copies -/

section XSqMinusYSq

/-- The weights `(1, -1)`: `wSumSq d₂ = x² - y²` on `ℚ²` (nondegenerate, indefinite,
isotropic). In `Orders.Clifford` this is the paper's `(-1, 1 / ℚ)`. -/
def d₂ : Fin 2 → ℚ := ![1, -1]

/-- The isotropic vector `(1, 1)`. -/
def w₂ : Fin 2 → ℚ := ![1, 1]

theorem wSumSq_d₂_apply (v : Fin 2 → ℚ) : wSumSq d₂ v = v 0 * v 0 - v 1 * v 1 := by
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, d₂]; ring

theorem wSumSq_d₂_w₂ : wSumSq d₂ w₂ = 0 := by
  rw [wSumSq_d₂_apply]; simp [w₂]

/-- `x² - y²` is nondegenerate. -/
theorem wSumSq_d₂_nondegenerate : (wSumSq d₂).Nondegenerate := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro v hm
  obtain ⟨h0, h⟩ := QuadraticMap.mem_radical_iff'.1 hm
  have h1 := h ![1, 0]
  have h2 := h ![0, 1]
  simp only [wSumSq_d₂_apply, Pi.add_apply] at h0 h1 h2
  simp at h1 h2
  have ha : v 0 = 0 := by linear_combination (h1 - h0) / 2
  have hb : v 1 = 0 := by linear_combination (h0 - h2) / 2
  funext i; fin_cases i <;> simp [ha, hb]

/-- `x² - y²` is indefinite: it takes the values `1` and `-1`. -/
theorem wSumSq_d₂_indefinite : wSumSq d₂ ![1, 0] = 1 ∧ wSumSq d₂ ![0, 1] = -1 := by
  rw [wSumSq_d₂_apply, wSumSq_d₂_apply]; simp

/-- A representation of `Clf (wSumSq d₂)` on `ℚ²`: `v ↦ (0, v₁ - v₀; v₀ + v₁, 0)`. -/
def rep₂ : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun v := !![0, v 1 - v 0; v 0 + v 1, 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rep₂_sq (v : Fin 2 → ℚ) :
    rep₂ v * rep₂ v = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((-wSumSq d₂) v) := by
  rw [neg_apply, wSumSq_d₂_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal] <;> ring

theorem clfι_w₂_ne_zero : clfι (wSumSq d₂) w₂ ≠ 0 := by
  intro h
  have := congrArg (CliffordAlgebra.lift (-wSumSq d₂) ⟨rep₂, rep₂_sq⟩) h
  rw [clfι, lift_ι_apply, map_zero] at this
  have h10 := congrFun (congrFun this 1) 0
  simp [rep₂, w₂] at h10

/-- **Counterexample (`WeakEuclidean` vs `CoveringRadius`) for `x² - y²`.** For the
nondegenerate indefinite isotropic form `x² - y²` and `e = clfι (1, 1)`, the `*`-stable subring
`ℤ[e]` of `Clf (wSumSq d₂)` is right Clifford-Euclidean in the `cliffordMonoid` reading
(`CoveringRadius`) but not in the `InMon` reading (`WeakEuclidean`), for any norm. -/
theorem covering_and_not_weak_d₂ :
    (wSumSq d₂).Nondegenerate ∧
      (∃ N, CoveringRadius.IsRightCliffordEuclideanWith (wSumSq d₂) (nilO wSumSq_d₂_w₂) N) ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean (nilO wSumSq_d₂_w₂) :=
  ⟨wSumSq_d₂_nondegenerate, covering_and_not_weak wSumSq_d₂_w₂ clfι_w₂_ne_zero⟩

/-- The subring of `Orders.Clifford.Clf d₂ = CliffordAlgebra (mathlibForm d₂)` corresponding to
`ℤ[e]` under `Units.clfEquiv d₂`. -/
noncomputable def nilO' : Subring (CliffAuto.Orders.Clifford.Clf d₂) :=
  (nilO wSumSq_d₂_w₂).comap
    ((CliffAuto.Orders.Units.clfEquiv d₂).toRingEquiv :
      CliffAuto.Orders.Clifford.Clf d₂ →+* Clf (wSumSq d₂))

theorem mapO_nilO' : mapO d₂ nilO' = nilO wSumSq_d₂_w₂ := by
  ext y
  rw [mem_mapO, nilO', Subring.mem_comap]
  simp

/-- **The three copies of `def:clifford-euclidean` for `x² - y²`.** On the `*`-stable subring
`ℤ[e]`, `e = clfι (1, 1)` square-zero:
* the `Orders.Clifford` predicate holds (on the corresponding subring `nilO'` of
  `CliffordAlgebra (mathlibForm d₂)`);
* the `CoveringRadius` predicate holds;
* the `WeakEuclidean` predicate fails for every norm.
So the two `defn:CliffordGroup`-monoid copies agree here and the `C^× ∪ {0}` copy differs. -/
theorem three_copies_d₂ :
    (wSumSq d₂).Nondegenerate ∧
      CliffAuto.Orders.Clifford.IsRightCliffordEuclidean nilO' ∧
      (∃ N, CoveringRadius.IsRightCliffordEuclideanWith (wSumSq d₂) (mapO d₂ nilO') N) ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean (mapO d₂ nilO') := by
  have hw := wSumSq_d₂_w₂
  have hne := clfι_w₂_ne_zero
  refine ⟨wSumSq_d₂_nondegenerate, ?_, ?_, ?_⟩
  · let N' : CliffAuto.Orders.Clifford.Clf d₂ → ℕ := fun x =>
      nilNorm (wSumSq d₂) w₂ (CliffAuto.Orders.Units.clfEquiv d₂ x)
    have hN' : (fun z => N' ((CliffAuto.Orders.Units.clfEquiv d₂).symm z)) =
        nilNorm (wSumSq d₂) w₂ := funext fun z => by simp [N']
    have hzd : ∀ x ∈ mapO d₂ nilO', x ∈ cliffordMonoid (wSumSq d₂) →
        (CoveringRadius.IsZeroDivisorIn (wSumSq d₂) (mapO d₂ nilO') x ↔
          ∃ y ∈ mapO d₂ nilO', y ≠ 0 ∧ x * y = 0) := by
      rw [mapO_nilO']
      rintro _ ⟨a, b, rfl⟩ -
      constructor
      · rintro ⟨y, hy, hy0, h⟩
        obtain ⟨c, d, rfl⟩ := (mem_nilO hw).1 hy
        exact ⟨_, hy, hy0, h.elim id fun h => by rwa [mk_comm hw] at h⟩
      · rintro ⟨y, hy, hy0, h⟩
        exact ⟨y, hy, hy0, Or.inl h⟩
    refine ⟨N', (ordersWith_iff_coveringWith nilO' N' hzd).2 ?_⟩
    rw [hN', mapO_nilO']
    exact covering_nilO hw hne
  · rw [mapO_nilO']; exact ⟨_, covering_nilO hw hne⟩
  · rw [mapO_nilO']; exact not_weak_nilO hw hne

end XSqMinusYSq

/-! ### The hyperbolic plane of `InMonNondegenerate` -/

section Hyperbolic

open CliffAuto.Orders.InMonNondegenerate

theorem hyp_isotropic : hyp ((1, 0) : ℚ × ℚ) = 0 := by simp [hyp_apply]

/-- The same disagreement for the hyperbolic plane `q(x, y) = x y` of item 11, with
`e = clfι (1, 0)`. -/
theorem covering_and_not_weak_hyp :
    hyp.Nondegenerate ∧
      (∃ N, CoveringRadius.IsRightCliffordEuclideanWith hyp (nilO hyp_isotropic) N) ∧
      ¬ WeakEuclidean.IsRightCliffordEuclidean (nilO hyp_isotropic) :=
  ⟨hyp_nondegenerate, covering_and_not_weak hyp_isotropic clfι_hyp_ne_zero⟩

end Hyperbolic

/-! ### The anisotropic indefinite form `x² - 2y²` -/

section XSqMinusTwoYSq

/-- The weights `(1, -2)`: `wSumSq d₃ = x² - 2y²`. -/
def d₃ : Fin 2 → ℚ := ![1, -2]

theorem wSumSq_d₃_apply (v : Fin 2 → ℚ) : wSumSq d₃ v = v 0 * v 0 - 2 * (v 1 * v 1) := by
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, d₃]; ring

/-- `x² - 2y²` is anisotropic over `ℚ` (`√2` is irrational). -/
theorem wSumSq_d₃_anisotropic : (wSumSq d₃).Anisotropic := by
  intro v hv
  rw [wSumSq_d₃_apply] at hv
  have h1 : v 1 = 0 := by
    by_contra h1
    apply irrational_sqrt_two
    refine ⟨|v 0 / v 1|, ?_⟩
    have hsq : (v 0 / v 1) ^ 2 = 2 := by
      field_simp; linarith
    have hsqR : ((v 0 / v 1 : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast hsq
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hsqR]
  have h0 : v 0 = 0 := by
    rw [h1] at hv; simpa using (mul_self_eq_zero.1 (by linarith : v 0 * v 0 = 0))
  funext i; fin_cases i <;> simp [h0, h1]

/-- `x² - 2y²` is indefinite. -/
theorem wSumSq_d₃_indefinite : wSumSq d₃ ![1, 0] = 1 ∧ wSumSq d₃ ![0, 1] = -2 := by
  rw [wSumSq_d₃_apply, wSumSq_d₃_apply]; norm_num

/-- A representation of `Clf (wSumSq d₃)` on `ℚ²`: `v ↦ v₀ A + v₁ B` with
`A = (0, -1; 1, 0)`, `B = (1, 1; 1, -1)`, `A² = -1`, `B² = 2`, `AB = -BA`. -/
def rep₃ : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun v := !![v 1, v 1 - v 0; v 0 + v 1, -v 1]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rep₃_sq (v : Fin 2 → ℚ) :
    rep₃ v * rep₃ v = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((-wSumSq d₃) v) := by
  rw [neg_apply, wSumSq_d₃_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep₃, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_eq_diagonal] <;> ring

/-- The Clifford vector `p = 1 + clfι (1, 1)`, whose norm `p p̄ = 1 + q(1, 1) = 0`. -/
noncomputable def p₃ : Clf (wSumSq d₃) :=
  algebraMap ℚ (Clf (wSumSq d₃)) 1 + clfι (wSumSq d₃) ![1, 1]

theorem p₃_ne_zero : p₃ ≠ 0 := by
  intro h
  have := congrArg (CliffordAlgebra.lift (-wSumSq d₃) ⟨rep₃, rep₃_sq⟩) h
  rw [p₃, map_add, AlgHom.commutes, clfι, lift_ι_apply, map_zero] at this
  have h10 := congrFun (congrFun this 1) 0
  simp [rep₃, Matrix.algebraMap_eq_diagonal] at h10

theorem p₃_mul_bar : p₃ * bar (wSumSq d₃) p₃ = 0 := by
  rw [p₃, bar_para, map_one, add_mul, one_mul, mul_sub, mul_one, clfι_sq, wSumSq_d₃_apply]
  norm_num [map_ofNat]

theorem p₃_mem_Vec : p₃ ∈ Vec (wSumSq d₃) :=
  add_mem (algebraMap_mem_Vec _ _) (clfι_mem_Vec _ _)

/-- **`x² - 2y²` is not strongly anisotropic** (`def:strongly-anisotropic`, for any scalar
functional `ρ`), although it is anisotropic: the big form `a ↦ ρ(a ā)` vanishes at the
nonzero Clifford vector `p = 1 + clfι (1, 1)`. So `weakWith_iff_coveringWith_of_strong`
does not apply to it. -/
theorem not_stronglyAnisotropic_d₃ (ρ : Clf (wSumSq d₃) →ₗ[ℚ] ℚ) :
    ¬ IsStronglyAnisotropic (wSumSq d₃) ρ := fun h =>
  p₃_ne_zero (h p₃ (by rw [bigForm_apply, p₃_mul_bar, map_zero]))

/-- **The monoid hypothesis of `weakWith_iff_coveringWith_of_mon` fails for `x² - 2y²`.** The
Clifford vector `p = 1 + clfι (1, 1)` lies in `cliffordMonoid` but not in `InMon`: it is
nonzero and `p p̄ = 0`, so it is not a unit. -/
theorem inMon_ne_cliffordMonoid_d₃ :
    p₃ ∈ cliffordMonoid (wSumSq d₃) ∧ ¬ InMon (wSumSq d₃) p₃ := by
  refine ⟨para_mem_cliffordMonoid _ p₃_mem_Vec, ?_⟩
  rintro (h | ⟨u, -, hu⟩)
  · exact p₃_ne_zero h
  · apply p₃_ne_zero
    have hb : bar (wSumSq d₃) p₃ = 0 := by
      calc bar (wSumSq d₃) p₃ = ↑u⁻¹ * (p₃ * bar (wSumSq d₃) p₃) := by
            rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [p₃_mul_bar, mul_zero]
    rw [← bar_bar (wSumSq d₃) p₃, hb, map_zero]

end XSqMinusTwoYSq

end CliffAuto.Orders.EuclideanIndefinite
