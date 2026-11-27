import CliffAuto.Clifford.BigForm
import CliffAuto.Clifford.GL2Short
import CliffAuto.Orders.Basic

/-!
# `thm:small-covering-radius-euclidean`: small covering radius implies Clifford-Euclidean

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
`thm:small-covering-radius-euclidean` (L3400-3404), with `def:covering-radius` (L3393-3396),
`def:clifford-euclidean` (L3137-3150), `def:clifford-stable` (L2521-2525) and
`defn:CliffordGroup` (L1490-1509). Main declaration:
`CliffAuto.Orders.CoveringRadius.small_covering_radius_euclidean`.

This file re-states the claim for a general positive definite rational quadratic space and
proves it; it does not touch the stated-`sorry` version `CliffAuto.Orders.Clifford.
small_covering_radius_euclidean` (diagonal forms, rational covering hypothesis).

Sign convention: the paper's `Clf(W,q)` (`v² = -q(v)`) is Mathlib's `CliffordAlgebra (-q)`
(`CliffAuto.Clifford.Clf`). For `q` positive definite, `Clf(W,q)` sits inside the Clifford
numbers `CC_n` after an orthonormal change of basis over `ℝ`.

## The Euclidean structure on `Vec(K)` and the covering radius

A Clifford vector is `t + w` with `t ∈ ℚ`, `w ∈ W`; it is the image of `(t, w) ∈ ℚ × W` under
`vecMap q`. The Euclidean norm of `CC_n` restricts to `|t + w|² = t² + q(w)` (`vecForm q`);
this equals `(t + w)(t + w)‾`, which is the hypothesis "`N(x) = |x|²` for `x ∈ Vec(K)`".
The real space `Vec(K) ⊗ ℝ` is `ℝ ⊗[ℚ] (ℚ × W)` with the base-changed form, and the lattice
`Vec(O)` is `{λ ∈ ℚ × W : vecMap q λ ∈ O}`. The covering radius (`def:covering-radius`) is
`ρ = sup_x inf_λ |x - λ|`, valued in `ℝ≥0∞` so that the supremum is the true one.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent in Claude Code) on 2026-11-10, working for Taylor Dupuy. The Lean statement is
an AI translation of the manuscript statement; the proof was produced by the agent and is
checked by Lean. No human has reviewed this file yet. Responsibility for the mathematics
remains with the human authors of the manuscript.
-/

namespace CliffAuto.Orders.CoveringRadius

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Orders Module TensorProduct

variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
variable (q : QuadraticForm ℚ W)

/-! ### Definitions -/

/-- Coordinates on the Clifford vectors: `(t, w) ↦ t + w`. -/
noncomputable def vecMap : ℚ × W →ₗ[ℚ] Clf q :=
  (Algebra.linearMap ℚ (Clf q)).coprod (clfι q)

/-- The Euclidean form `|t + w|² = t² + q(w)` on `Vec(K)` (coordinates `ℚ × W`). -/
noncomputable def vecForm : QuadraticForm ℚ (ℚ × W) :=
  (QuadraticMap.sq (R := ℚ) (A := ℚ)).prod q

/-- The Euclidean form on the real space `Vec(K) ⊗ ℝ = ℝ ⊗[ℚ] (ℚ × W)`. -/
noncomputable def vecFormReal : QuadraticForm ℝ (ℝ ⊗[ℚ] (ℚ × W)) :=
  (vecForm q).baseChange ℝ

/-- `def:covering-radius` (L3393-3396) for the lattice `Vec(O) ⊂ Vec(K) ⊗ ℝ`:
`ρ(Vec(O)) = sup_{x} inf {|x - λ| : λ ∈ Vec(O)}`. -/
noncomputable def coveringRadius (O : Subring (Clf q)) : ENNReal :=
  ⨆ x : ℝ ⊗[ℚ] (ℚ × W), ⨅ (l : ℚ × W) (_ : vecMap q l ∈ O),
    ENNReal.ofReal (Real.sqrt (vecFormReal q (x - 1 ⊗ₜ l)))

/-- `def:clifford-stable` (L2521-2525): `O` is `*`-stable if `O^* = O` (here: `O^* ⊆ O`, which
is equivalent since `*` is an involution). -/
def StarStable (O : Subring (Clf q)) : Prop :=
  ∀ x ∈ O, transpose q x ∈ O

/-- `x` is a zero-divisor of `O`: `x y = 0` or `y x = 0` for some nonzero `y ∈ O`. -/
def IsZeroDivisorIn (O : Subring (Clf q)) (x : Clf q) : Prop :=
  ∃ y ∈ O, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)

/-- `def:clifford-euclidean` (L3137-3150), right Clifford-Euclidean, for a given norm
`N : O^mon → ℕ` (values of `N` off `O^mon = O ∩ Clf^mon` are irrelevant). `Vec(O) = O ∩ Vec`. -/
def IsRightCliffordEuclideanWith (O : Subring (Clf q)) (N : Clf q → ℕ) : Prop :=
  StarStable q O ∧
    (∀ x ∈ O, x ∈ cliffordMonoid q → (N x = 0 ↔ IsZeroDivisorIn q O x)) ∧
    (∀ x ∈ O, x ∈ cliffordMonoid q → ∀ y ∈ O, y ∈ cliffordMonoid q → 0 < N x →
      x * transpose q y ∈ (O : Set (Clf q)) ∩ Vec q →
      ∃ c ∈ (O : Set (Clf q)) ∩ Vec q, ∃ r ∈ O, r ∈ cliffordMonoid q ∧
        y = x * c + r ∧ N r < N x)

/-! ### Auxiliary facts -/

omit [FiniteDimensional ℚ W] in
theorem vecMap_apply (l : ℚ × W) :
    vecMap q l = algebraMap ℚ (Clf q) l.1 + clfι q l.2 := by
  simp [vecMap, LinearMap.coprod_apply]

omit [FiniteDimensional ℚ W] in
theorem vecMap_mem_Vec (l : ℚ × W) : vecMap q l ∈ Vec q := by
  rw [vecMap_apply]
  exact add_mem (algebraMap_mem_Vec q _) (clfι_mem_Vec q _)

omit [FiniteDimensional ℚ W] in
theorem exists_vecMap {u : Clf q} (hu : u ∈ Vec q) : ∃ l, vecMap q l = u := by
  obtain ⟨t, w, rfl⟩ := (mem_Vec_iff q u).1 hu
  exact ⟨(t, w), vecMap_apply q _⟩

omit [FiniteDimensional ℚ W] in
theorem vecForm_apply (l : ℚ × W) : vecForm q l = l.1 * l.1 + q l.2 := by
  simp [vecForm, QuadraticMap.prod_apply, QuadraticMap.sq_apply]

omit [FiniteDimensional ℚ W] in
/-- `(t + w)(t + w)‾ = t² + q(w)`: on `Vec(K)` the norm `x x̄` is the Euclidean norm. -/
theorem nrd_vecMap (l : ℚ × W) :
    vecMap q l * bar q (vecMap q l) = algebraMap ℚ (Clf q) (vecForm q l) := by
  rw [vecMap_apply, map_add, bar_algebraMap, bar_ι, vecForm_apply, map_add, map_mul]
  have h := clfι_sq q l.2
  have hc := Algebra.commutes l.1 (clfι q l.2)
  rw [add_mul, mul_add, mul_add, mul_neg, mul_neg, h, hc]
  abel

omit [FiniteDimensional ℚ W] in
theorem vecFormReal_tmul (l : ℚ × W) :
    vecFormReal q (1 ⊗ₜ l) = (vecForm q l : ℝ) := by
  rw [vecFormReal, QuadraticForm.baseChange_tmul, mul_one, Rat.smul_one_eq_cast]

section Positive

variable {q} (hpos : ∀ w, w ≠ 0 → 0 < q w)
include hpos

/-- An orthogonal basis of `W` with `q(b_i) > 0`. -/
theorem exists_pos_orthoBasis :
    ∃ b : Basis (Fin (finrank ℚ W)) ℚ W, IsOrthoBasis q b ∧ ∀ i, 0 < q (b i) := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := QuadraticMap.associated (R := ℚ) q) (QuadraticForm.associated_isSymm ℚ q)
  refine ⟨b, fun i j hij => ?_, fun i => hpos _ (b.ne_zero i)⟩
  have h : (QuadraticMap.associatedHom ℚ q) (b i) (b j) = 0 := hb hij
  rw [QuadraticMap.associated_apply] at h
  change ⅟(2 : ℚ) * _ = 0 at h
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  · rw [QuadraticMap.polar]; exact h

end Positive

/-! ### Main theorem -/

/-- `thm:small-covering-radius-euclidean` (`cliff-revised-revision-01-auto.tex`, L3400-3404):

"Let `K ⊂ CC_n` be a rational Clifford algebra with a `*`-stable order `O ⊂ K` associated to a
positive definite quadratic form such that for `x ∈ Vec(K)` we have `N(x) = |x|²`. Let
`Λ = Vec(O)` be the integral Clifford vectors. If the covering radius of `Vec(O)` is less
than `1`, then `O` is Clifford-Euclidean for the norm `N`."

Formalized as: for a finite-dimensional `ℚ`-space `W` with positive definite `q`, `K =
Clf(W,q)`, an order `O` of `K` (`IsOrder`, `def` at L2290) that is `*`-stable, with
`coveringRadius q O < 1`, the norm `N` on `O^mon` given by `x x̄ = N(x)` is `ℕ`-valued, equals
the Euclidean norm `|x|²` on `Vec(O)`, and `O` is right Clifford-Euclidean for `N`.

Divergences / conventions:
* "`K ⊂ CC_n` associated to a positive definite form" is: `K = Clf(W,q)` with `q` positive
  definite over `ℚ` (such a `K` embeds in `CC_n` isometrically on `Vec`); the Euclidean norm on
  `Vec(K)` is `|t + w|² = t² + q(w)` (`vecForm`), the restriction of the norm of `CC_n`.
* `N` is pinned to `N(x) = x x̄` on `O^mon` (the norm used in the proof, `nrd`). The
  hypothesis "`N(x) = |x|²` on `Vec(K)`" becomes the conclusion `N(λ) = |λ|²` on `Vec(O)`.
* "Clifford-Euclidean" is the *right* property of `def:clifford-euclidean` (`y = x q + r`);
  "zero-divisor" is "left or right zero-divisor in `O`" (equivalent by
  `lem:left-implies-right`).
* `Vec(O)` is parametrized by `{λ ∈ ℚ × W : t + w ∈ O}` and `Vec(K) ⊗ ℝ` by
  `ℝ ⊗[ℚ] (ℚ × W)` (`ℚ × W → Vec(K)` is an isomorphism; this is not needed in the proof). -/
theorem small_covering_radius_euclidean (hpos : ∀ w, w ≠ 0 → 0 < q w)
    {O : Subring (Clf q)} (hO : IsOrder O) (hstar : StarStable q O)
    (hρ : coveringRadius q O < 1) :
    ∃ N : Clf q → ℕ,
      (∀ x ∈ O, x ∈ cliffordMonoid q → x * bar q x = algebraMap ℚ (Clf q) (N x)) ∧
      (∀ l : ℚ × W, vecMap q l ∈ O → (N (vecMap q l) : ℚ) = vecForm q l) ∧
      IsRightCliffordEuclideanWith q O N := by
  classical
  obtain ⟨b, hb, hbpos⟩ := exists_pos_orthoBasis hpos
  have hρ1 : rho q b 1 = 1 := by
    simpa using rho_algebraMap (q := q) (b := b) (1 : ℚ)
  have hsa : IsStronglyAnisotropic q (rho q b) := BigForm.item2 hb hbpos
  have hinj : Function.Injective (algebraMap ℚ (Clf q)) := algebraMap_injective_of_basis q b
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  -- elements of `O` are integral over `ℤ`
  have hfg : (Subalgebra.toSubmodule (subalgebraOfSubring O)).FG :=
    (Submodule.fg_iff_addSubgroup_fg _).2 hO.1
  have hint : ∀ x ∈ O, IsIntegral ℤ x := fun x hx =>
    IsIntegral.of_mem_of_fg _ hfg x hx
  -- `x̄ x = x x̄` on the monoid
  have hbx : ∀ x ∈ cliffordMonoid q, ∀ s : ℚ, x * bar q x = algebraMap ℚ (Clf q) s →
      bar q x * x = algebraMap ℚ (Clf q) s := by
    intro x hx s hs
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_mul] at hs
      rw [mul_zero, hs]
    have hz : x * (bar q x * x - algebraMap ℚ (Clf q) s) = 0 := by
      rw [mul_sub, ← mul_assoc, hs, Algebra.commutes, sub_self]
    exact sub_eq_zero.1 ((no_zero_divisors q (rho q b) hρ1 hsa hx hx0).2 _ hz)
  -- the norm of an element of `O^mon` is a natural number
  have hnat : ∀ x ∈ O, x ∈ cliffordMonoid q →
      ∃ n : ℕ, x * bar q x = algebraMap ℚ (Clf q) (n : ℚ) := by
    intro x hxO hx
    obtain ⟨s, hs⟩ := hx.1
    have hs' : x * bar q x = algebraMap ℚ (Clf q) s := hs
    -- `s ≥ 0`
    have hs0 : 0 ≤ s := by
      rw [nrd_eq_sum_of_isScalar h2 hb hs']
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (hbpos i).le)
    -- `x' x^* = x^* x' = s`
    have hsx := hbx x hx s hs'
    have e1 : parity q x * transpose q x = algebraMap ℚ (Clf q) s := by
      have := congrArg (transpose q) hs'
      rwa [transpose_mul, transpose_bar, transpose_algebraMap] at this
    have e2 : transpose q x * parity q x = algebraMap ℚ (Clf q) s := by
      have := congrArg (transpose q) hsx
      rwa [transpose_mul, transpose_bar, transpose_algebraMap] at this
    have i1 : IsIntegral ℤ (transpose q x) := hint _ (hstar x hxO)
    have i2 : IsIntegral ℤ (parity q x) := (hint x hxO).map (involute : Clf q →ₐ[ℚ] Clf q)
    -- product of commuting integral elements
    let S : Subalgebra ℤ (Clf q) := Algebra.adjoin ℤ {parity q x, transpose q x}
    have hgen : ∀ a ∈ ({parity q x, transpose q x} : Set (Clf q)),
        ∀ c ∈ ({parity q x, transpose q x} : Set (Clf q)), Commute a c := by
      have hc : Commute (parity q x) (transpose q x) := by
        change _ * _ = _ * _
        rw [e1, e2]
      intro a ha c hc'
      rcases ha with rfl | rfl <;> rcases hc' with rfl | rfl
      exacts [Commute.refl _, hc, hc.symm, Commute.refl _]
    have hcomm : ∀ a ∈ S, ∀ c ∈ S, a * c = c * a := by
      intro a ha c hc
      have : ∀ d ∈ ({parity q x, transpose q x} : Set (Clf q)), Commute d c := fun d hd =>
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc (hgen d hd)
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
        (fun d hd => (this d hd).symm)).symm.eq
    let _ : CommRing S :=
      { (inferInstance : Ring S) with
        mul_comm := fun a c => Subtype.ext (hcomm a a.2 c c.2) }
    have hp : parity q x ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
    have ht : transpose q x ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    have j1 : IsIntegral ℤ (⟨parity q x, hp⟩ : S) :=
      (isIntegral_algHom_iff S.val Subtype.val_injective).1 i2
    have j2 : IsIntegral ℤ (⟨transpose q x, ht⟩ : S) :=
      (isIntegral_algHom_iff S.val Subtype.val_injective).1 i1
    have j3 := (j1.mul j2).map S.val
    change IsIntegral ℤ (parity q x * transpose q x) at j3
    rw [e1] at j3
    have j4 : IsIntegral ℤ s := by
      have hf : Function.Injective ((Algebra.ofId ℚ (Clf q)).restrictScalars ℤ) := hinj
      exact (isIntegral_algHom_iff _ hf).1 j3
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 j4
    refine ⟨z.toNat, ?_⟩
    rw [hs']
    congr 1
    have hz0 : 0 ≤ z := by
      have : (0 : ℚ) ≤ algebraMap ℤ ℚ z := hz ▸ hs0
      rw [eq_intCast] at this
      exact_mod_cast this
    have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    rw [← hz, eq_intCast]
    exact_mod_cast hzn.symm
  let N : Clf q → ℕ := fun x =>
    if h : x ∈ O ∧ x ∈ cliffordMonoid q then Classical.choose (hnat x h.1 h.2) else 0
  have hN : ∀ x ∈ O, x ∈ cliffordMonoid q → x * bar q x = algebraMap ℚ (Clf q) (N x) := by
    intro x hxO hx
    have hc : x ∈ O ∧ x ∈ cliffordMonoid q := ⟨hxO, hx⟩
    simp only [N, hc, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hnat x hxO hx)
  have hvecmon : ∀ l : ℚ × W, vecMap q l ∈ cliffordMonoid q := fun l =>
    Generation.para_mem_cliffordMonoid q (vecMap_mem_Vec q l)
  have hNvec : ∀ l : ℚ × W, vecMap q l ∈ O → (N (vecMap q l) : ℚ) = vecForm q l := by
    intro l hl
    apply hinj
    rw [← hN _ hl (hvecmon l), nrd_vecMap]
  -- covering: every rational point is within distance `< 1` of `Vec(O)`
  have hcov : ∀ p : ℚ × W, ∃ l, vecMap q l ∈ O ∧ vecForm q (p - l) < 1 := by
    intro p
    have h1 := lt_of_le_of_lt (le_iSup (fun x : ℝ ⊗[ℚ] (ℚ × W) => ⨅ (l : ℚ × W)
      (_ : vecMap q l ∈ O), ENNReal.ofReal (Real.sqrt (vecFormReal q (x - 1 ⊗ₜ l))))
      (1 ⊗ₜ p)) hρ
    obtain ⟨l, h1⟩ := iInf_lt_iff.1 h1
    obtain ⟨hl, h1⟩ := iInf_lt_iff.1 h1
    refine ⟨l, hl, ?_⟩
    rw [← tmul_sub, vecFormReal_tmul, ENNReal.ofReal_lt_one] at h1
    have h3 : ((vecForm q (p - l) : ℚ) : ℝ) < 1 := by
      by_contra hcon
      replace hcon := le_of_not_gt hcon
      have := Real.sqrt_le_sqrt hcon
      rw [Real.sqrt_one] at this
      linarith
    exact_mod_cast h3
  refine ⟨N, hN, hNvec, hstar, ?_, ?_⟩
  · -- `N(x) = 0` iff `x` is a zero-divisor
    intro x hxO hx
    have h0 : N x = 0 ↔ x = 0 := by
      constructor
      · intro h
        have := hN x hxO hx
        rw [h, Nat.cast_zero, map_zero] at this
        exact (BigForm.item3 q (rho q b) hsa).1 this
      · rintro rfl
        have := hN 0 hxO hx
        rw [zero_mul] at this
        exact_mod_cast hinj (this.symm.trans (map_zero _).symm)
    rw [h0]
    constructor
    · rintro rfl
      refine ⟨1, O.one_mem, ?_, Or.inl (zero_mul _)⟩
      intro h1
      have := congrArg (rho q b) h1
      rw [hρ1, map_zero] at this
      exact one_ne_zero this
    · rintro ⟨y, -, hy0, hxy⟩
      by_contra hx0
      have hnz := no_zero_divisors q (rho q b) hρ1 hsa hx hx0
      rcases hxy with h | h
      · exact hy0 (hnz.2 y h)
      · exact hy0 (hnz.1 y h)
  · -- the division algorithm
    intro x hxO hx y hyO hy hNx hxy
    set s : ℚ := (N x : ℚ) with hsdef
    have hs : x * bar q x = algebraMap ℚ (Clf q) s := hN x hxO hx
    have hsx : bar q x * x = algebraMap ℚ (Clf q) s := hbx x hx s hs
    have hs0 : (0 : ℚ) < s := by rw [hsdef]; exact_mod_cast hNx
    -- `u = x⁻¹ y = s⁻¹ x̄ y ∈ Vec(K)`
    have hu : bar q x * y ∈ Vec q := gl2s_small q h2 (rho q b) hρ1 hsa hy hxy.2
    set u : Clf q := s⁻¹ • (bar q x * y) with hudef
    have hxu : x * u = y := by
      rw [hudef, mul_smul_comm, ← mul_assoc, hs, ← Algebra.smul_def, smul_smul,
        inv_mul_cancel₀ hs0.ne', one_smul]
    obtain ⟨p, hp⟩ := exists_vecMap q ((Vec q).smul_mem s⁻¹ hu)
    obtain ⟨l, hl, hpl⟩ := hcov p
    set c := vecMap q l
    set r := y - x * c with hrdef
    have hr : r = x * vecMap q (p - l) := by
      rw [map_sub, mul_sub, hp, hxu]
    have hrO : r ∈ O := O.sub_mem hyO (O.mul_mem hxO hl)
    have hrmon : r ∈ cliffordMonoid q := by
      rw [hr]; exact (cliffordMonoid q).mul_mem hx (hvecmon _)
    refine ⟨c, ⟨hl, vecMap_mem_Vec q l⟩, r, hrO, hrmon, by rw [hrdef]; abel, ?_⟩
    have hNr := hN r hrO hrmon
    have e : r * bar q r = algebraMap ℚ (Clf q) (vecForm q (p - l) * s) := by
      rw [hr, bar_mul, mul_assoc, ← mul_assoc (vecMap q (p - l)), nrd_vecMap, ← mul_assoc,
        ← Algebra.commutes, mul_assoc, hs, ← map_mul]
    have hlt : (N r : ℚ) < N x := by
      have := hinj (hNr.symm.trans e)
      rw [this, ← hsdef]
      have hf0 : 0 ≤ vecForm q (p - l) := by
        rw [vecForm_apply]
        by_cases hw : (p - l).2 = 0
        · rw [hw, map_zero]; nlinarith
        · nlinarith [hpos _ hw]
      nlinarith
    exact_mod_cast hlt

end CliffAuto.Orders.CoveringRadius
