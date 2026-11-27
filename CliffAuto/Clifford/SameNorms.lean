import CliffAuto.Clifford.CharPolyVec
import CliffAuto.Clifford.Conjugations

/-!
# `lem:same-norms-clifford-monoid`: Clifford norm = Euclidean norm on `CC_n^mon`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, L1706-1710.
Main declaration: `CliffAuto.Clifford.same_norms_clifford_monoid`.

Supporting results:
* `clfBasis_eq_gammaS`: for an orthogonal basis `b` of `W`, the basis `clfBasis q b` of
  `Clf(W,q)` (from `CharPolyVec.lean`) is the paper's basis `γ_S = γ_{s_1} ⋯ γ_{s_r}`,
  `s_1 < ⋯ < s_r` (L1488).
* `nrd_eq_sum_of_isScalar`: over an integral domain with `2 ≠ 0`, for an orthogonal basis,
  if `a ā = r ∈ R` then `r = ∑_S a_S² ∏_{i ∈ S} q(b_i)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
in Claude Code) on 2026-11-10, working for Taylor Dupuy. All Lean statements and proofs are
AI-generated and checked by the Lean kernel; their fidelity to the manuscript has NOT been
reviewed by a human.
-/

namespace CliffAuto.Clifford

open CliffordAlgebra Module

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable (q : QuadraticForm R W) {I : Type*} [LinearOrder I] (b : Basis I R W)

/-- `γ_S = γ_{s_1} ⋯ γ_{s_r}` with `s_1 < ⋯ < s_r` (L1488). -/
noncomputable def gammaS (s : Finset I) : Clf q :=
  (s.sort.map fun i => clfι q (b i)).prod

/-- The exterior-algebra basis element `s` is the ordered product `∏_{i ∈ s} b_i`. -/
theorem extBasis_eq_prod (s : Finset I) : b.ExteriorAlgebra s =
    (s.sort.map fun i => ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard (s_card := rfl)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Function.comp_apply]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    rfl

/-- The basis `b` is orthogonal for `q`. -/
def IsOrthoBasis : Prop := ∀ i j, i ≠ j → QuadraticMap.polar q (b i) (b j) = 0

variable {q b}

theorem toBilin_eq_zero (hb : IsOrthoBasis q b) {i j : I} (hij : i ≠ j) :
    q.toBilin b (b i) (b j) = 0 := by
  simp only [QuadraticMap.toBilin_apply, hij, ↓reduceIte]
  split_ifs
  · exact hb i j hij
  · rfl

theorem contractLeft_prod_eq_zero (hb : IsOrthoBasis q b) (i : I) :
    ∀ l : List I, i ∉ l →
      contractLeft (Q := -q) ((-(q.toBilin b)) (b i)) ((l.map fun j => clfι q (b j)).prod) = 0
  | [], _ => by simp
  | j :: l, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.map_cons, List.prod_cons, contractLeft_ι_mul,
      contractLeft_prod_eq_zero hb i l h.2]
    simp [toBilin_eq_zero hb h.1]

theorem changeForm_prod (hb : IsOrthoBasis q b) :
    ∀ l : List I, l.Nodup →
      changeForm (changeForm.neg_proof (toBilin_proof q b))
        ((l.map fun j => ExteriorAlgebra.ι R (b j)).prod) =
      (l.map fun j => clfι q (b j)).prod
  | [], _ => by simp
  | j :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    erw [changeForm_ι_mul]
    rw [changeForm_prod hb l h.2, contractLeft_prod_eq_zero hb j l h.1, sub_zero]

/-- The basis `clfBasis q b` of `Clf(W,q)` is the paper's basis `γ_S` when `b` is orthogonal. -/
theorem clfBasis_eq_gammaS (hb : IsOrthoBasis q b) (s : Finset I) :
    clfBasis q b s = gammaS q b s := by
  rw [clfBasis, Basis.map_apply, changeFormEquiv_symm, changeFormEquiv_apply, extBasis_eq_prod]
  exact changeForm_prod hb _ (Finset.sort_nodup _ _)

/-! ### The sign automorphisms `γ_i ↦ -γ_i` -/

/-- The linear map negating the `i`-th coordinate in the basis `b`. -/
noncomputable def coordFlip (b : Basis I R W) (i : I) : W →ₗ[R] W :=
  LinearMap.id - (2 : R) • (b.coord i).smulRight (b i)

theorem coordFlip_apply_basis (i j : I) :
    coordFlip b i (b j) = if j = i then -b j else b j := by
  simp only [coordFlip, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self]
  split_ifs with h
  · subst h; simp [Finsupp.single_eq_same]; module
  · simp [h]

theorem polar_basis_eq (hb : IsOrthoBasis q b) (i : I) (v : W) :
    QuadraticMap.polar q v (b i) = b.coord i v * (2 * q (b i)) := by
  have : (QuadraticMap.polarBilin q).flip (b i) = (2 * q (b i)) • b.coord i := by
    refine b.ext fun j => ?_
    simp only [LinearMap.flip_apply, QuadraticMap.polarBilin_apply_apply, LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp [QuadraticMap.polar_self]
    · rw [hb j i h, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h' => absurd h' h)]; ring
  have := congr($this v)
  simpa [mul_comm] using this

theorem coordFlip_isometry (hb : IsOrthoBasis q b) (i : I) (v : W) : q (coordFlip b i v) = q v := by
  have e : coordFlip b i v = v + (-(2 * b.coord i v)) • b i := by
    simp [coordFlip, sub_eq_add_neg, mul_smul]
  rw [e]
  have h1 := QuadraticMap.polar q v ((-(2 * b.coord i v)) • b i)
  rw [show q (v + (-(2 * b.coord i v)) • b i) =
      q v + q ((-(2 * b.coord i v)) • b i) +
        QuadraticMap.polar q v ((-(2 * b.coord i v)) • b i) by
      simp [QuadraticMap.polar]]
  rw [QuadraticMap.map_smul, QuadraticMap.polar_smul_right, polar_basis_eq hb, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The isometry of `-q` negating the `i`-th coordinate. -/
noncomputable def flipIso (hb : IsOrthoBasis q b) (i : I) : (-q) →qᵢ (-q) where
  toLinearMap := coordFlip b i
  map_app' v := by simp [coordFlip_isometry hb i v]

/-- The algebra automorphism `σ_i` of `Clf(W,q)` with `γ_i ↦ -γ_i`, `γ_j ↦ γ_j`. -/
noncomputable def sigma (hb : IsOrthoBasis q b) (i : I) : Clf q →ₐ[R] Clf q :=
  CliffordAlgebra.map (flipIso hb i)

theorem map_bar (f : (-q) →qᵢ (-q)) (x : Clf q) :
    CliffordAlgebra.map f (bar q x) = bar q (CliffordAlgebra.map f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [bar_algebraMap]
  | ι w => simp [bar_ι, map_apply_ι]
  | mul x y hx hy => rw [bar_mul, map_mul, hy, hx, map_mul, bar_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem sigma_bar (hb : IsOrthoBasis q b) (i : I) (x : Clf q) :
    sigma hb i (bar q x) = bar q (sigma hb i x) := map_bar _ x

theorem sigma_ι_basis (hb : IsOrthoBasis q b) (i j : I) :
    sigma hb i (clfι q (b j)) = (if j = i then -1 else 1 : R) • clfι q (b j) := by
  rw [sigma, clfι, map_apply_ι]
  change clfι q (coordFlip b i (b j)) = _
  rw [coordFlip_apply_basis]
  split_ifs <;> simp

theorem sigma_list (hb : IsOrthoBasis q b) (i : I) :
    ∀ l : List I, sigma hb i ((l.map fun j => clfι q (b j)).prod) =
      (l.map fun j => (if j = i then -1 else 1 : R)).prod • (l.map fun j => clfι q (b j)).prod
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.prod_cons, map_mul, sigma_ι_basis, sigma_list hb i l,
      smul_mul_smul_comm, List.map_cons, List.prod_cons]

theorem list_prod_sort {M : Type*} [CommMonoid M] (s : Finset I) (f : I → M) :
    (s.sort.map f).prod = ∏ x ∈ s, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq s (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

theorem sigma_gammaS (hb : IsOrthoBasis q b) (i : I) (s : Finset I) :
    sigma hb i (gammaS q b s) = (if i ∈ s then -1 else 1 : R) • gammaS q b s := by
  rw [gammaS, sigma_list]
  rw [list_prod_sort, Finset.prod_ite_eq']

/-! ### The scalar coordinate `ρ = r_∅` -/

variable (q b) in
/-- The `γ_∅`-coordinate in the basis `clfBasis q b`. -/
noncomputable def rho : Clf q →ₗ[R] R := (clfBasis q b).coord ∅

theorem clfBasis_empty : clfBasis q b ∅ = 1 := by
  rw [clfBasis, Basis.map_apply, changeFormEquiv_symm, changeFormEquiv_apply, extBasis_eq_prod]
  simp

theorem rho_algebraMap (r : R) : rho q b (algebraMap R (Clf q) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, ← clfBasis_empty (q := q) (b := b), rho, map_smul,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

theorem rho_sigma (hb : IsOrthoBasis q b) (i : I) (x : Clf q) :
    rho q b (sigma hb i x) = rho q b x := by
  have : rho q b ∘ₗ (sigma hb i).toLinearMap = rho q b := by
    refine (clfBasis q b).ext fun s => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [clfBasis_eq_gammaS hb, sigma_gammaS, map_smul, ← clfBasis_eq_gammaS hb, rho,
      Basis.coord_apply, Basis.repr_self, smul_eq_mul]
    by_cases hs : s = ∅
    · subst hs; simp
    · simp [Ne.symm hs]
  exact congr($this x)

/-! ### Products `γ_S \bar γ_T` -/

omit [LinearOrder I] in
theorem nrd_list : ∀ l : List I,
    (l.map fun j => clfι q (b j)).prod * bar q ((l.map fun j => clfι q (b j)).prod) =
      algebraMap R (Clf q) ((l.map fun j => q (b j)).prod)
  | [] => by simp [bar_one]
  | j :: l => by
    simp only [List.map_cons, List.prod_cons]
    rw [bar_mul, bar_ι]
    calc clfι q (b j) * (List.map (fun j => clfι q (b j)) l).prod *
          (bar q (List.map (fun j => clfι q (b j)) l).prod * -clfι q (b j))
        = -(clfι q (b j) * ((List.map (fun j => clfι q (b j)) l).prod *
            bar q (List.map (fun j => clfι q (b j)) l).prod) * clfι q (b j)) := by
          simp only [mul_neg, mul_assoc]
      _ = _ := by
          rw [nrd_list l, ← Algebra.commutes, mul_assoc, clfι_sq, mul_neg, neg_neg, ← map_mul,
            mul_comm]

theorem gammaS_mul_bar_self (s : Finset I) :
    gammaS q b s * bar q (gammaS q b s) = algebraMap R (Clf q) (∏ i ∈ s, q (b i)) := by
  rw [gammaS, nrd_list, list_prod_sort]

theorem rho_gammaS_mul_bar_of_ne [IsDomain R] (h2 : (2 : R) ≠ 0) (hb : IsOrthoBasis q b)
    {s t : Finset I} (hst : s ≠ t) : rho q b (gammaS q b s * bar q (gammaS q b t)) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra h
    push Not at h
    exact hst (Finset.ext h)
  have key := rho_sigma hb i (gammaS q b s * bar q (gammaS q b t))
  rw [map_mul, sigma_bar, sigma_gammaS, sigma_gammaS, map_smul, smul_mul_smul_comm,
    map_smul] at key
  have hsign : ((if i ∈ s then -1 else 1 : R) * (if i ∈ t then -1 else 1)) = -1 := by
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp_all
  rw [hsign, neg_one_smul] at key
  -- key : -ρ x = ρ x
  have : (2 : R) * rho q b (gammaS q b s * bar q (gammaS q b t)) = 0 := by
    linear_combination -key
  exact (mul_eq_zero.mp this).resolve_left h2

/-! ### The Clifford norm in coordinates -/

/-- If `a ā = r ∈ R` and `b` is an orthogonal basis, then
`r = ∑_S a_S² ∏_{i ∈ S} q(b_i)`, where `a = ∑_S a_S γ_S`. -/
theorem nrd_eq_sum_of_isScalar [IsDomain R] (h2 : (2 : R) ≠ 0) [Fintype I]
    (hb : IsOrthoBasis q b) {a : Clf q} {r : R} (h : nrd q a = algebraMap R (Clf q) r) :
    r = ∑ s, (clfBasis q b).repr a s ^ 2 * ∏ i ∈ s, q (b i) := by
  classical
  have e : r = rho q b (nrd q a) := by rw [h, rho_algebraMap]
  rw [e, nrd]
  conv_lhs => rw [← (clfBasis q b).sum_repr a]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    smul_eq_mul, clfBasis_eq_gammaS hb]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [gammaS_mul_bar_self, rho_algebraMap]; ring
  · intro t _ hts
    rw [rho_gammaS_mul_bar_of_ne h2 hb hts, mul_zero]
  · simp

/-! ### The Clifford numbers `CC_n` -/

section CliffordNumbers

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- The form `y_1² + ⋯ + y_m²` on `ℝ^ι`, so that `Clf (sumSq ι)` is the paper's Clifford
numbers `CC_n = (-1,…,-1 / ℝ)` with generators `i_j = clfι _ (Pi.single j 1)`, `i_j² = -1`. -/
noncomputable abbrev sumSq : QuadraticForm ℝ (ι → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : ι => (1 : ℝ))

theorem sumSq_basisFun (i : ι) : sumSq ι (Pi.basisFun ℝ ι i) = 1 := by
  classical
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem isOrthoBasis_basisFun : IsOrthoBasis (sumSq ι) (Pi.basisFun ℝ ι) := by
  classical
  intro i j hij
  simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Pi.basisFun_apply,
    Pi.add_apply, one_smul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

/-- The coordinates used below are those in the paper's basis `i_S` of `CC_n`. -/
theorem clfBasis_basisFun_eq_gammaS (s : Finset ι) :
    clfBasis (sumSq ι) (Pi.basisFun ℝ ι) s = gammaS (sumSq ι) (Pi.basisFun ℝ ι) s :=
  clfBasis_eq_gammaS (isOrthoBasis_basisFun ι) s

/-- `lem:same-norms-clifford-monoid` (auto tex L1706-1710):
"On the Clifford monoid of `CC_n = (-1,-1,…,-1 / ℝ)`, the Clifford norm `nrd(a) = a ā` is real
and coincides with the Euclidean norm `|a|² = ∑_i a_i²`."

Formalized as: for `a` in `cliffordMonoid` of `Clf (sumSq ι)`,
`a ā = ∑_S a_S²` (as a scalar), where `a_S` is the coordinate of `a` in `clfBasis`, which equals
the paper's basis `i_S = i_{s_1} ⋯ i_{s_r}` (`clfBasis_basisFun_eq_gammaS`).

Divergences:
* The generators are indexed by an arbitrary finite linearly ordered type `ι`, covering both the
  `n - 1` generators of the paper's `CC_n` (L1500) and `n` generators; `|a|²` is read as
  `∑_S a_S²` over all subsets `S` (L1505), as the subscript `i` in the printed formula is the
  multi-index `S`.
* Only the condition `a ā ∈ ℝ` of the Clifford monoid is used (`nrd_eq_sum_of_isScalar`).
* The proof is not the manuscript's (`|a|² = Re(a ā)` is not assumed): the
  automorphisms `i_j ↦ -i_j` show that the `1`-coordinate of `i_S \bar{i_T}` vanishes for
  `S ≠ T`, and `i_S \bar{i_S} = 1`. -/
theorem same_norms_clifford_monoid {a : Clf (sumSq ι)} (ha : a ∈ cliffordMonoid (sumSq ι)) :
    nrd (sumSq ι) a = algebraMap ℝ (Clf (sumSq ι))
      (∑ s, ((clfBasis (sumSq ι) (Pi.basisFun ℝ ι)).repr a s) ^ 2) := by
  obtain ⟨⟨r, hr⟩, -⟩ := ha
  rw [hr, nrd_eq_sum_of_isScalar two_ne_zero (isOrthoBasis_basisFun ι) hr]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_congr rfl fun i _ => sumSq_basisFun ι i, Finset.prod_const_one, mul_one]

end CliffordNumbers

end CliffAuto.Clifford
