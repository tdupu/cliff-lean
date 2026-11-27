import CliffAuto.Representability.SymSpace

/-!
# `thm:h-as-sym-space`: the centralizer of `u` in `Spin(Q)` is `Spin(u^⊥)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`thm:h-as-sym-space` (line 3999): `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K = Spin_{n+1}(ℝ)` is a
maximal compact subgroup. `Representability/SymSpace.lean` proves (`mem_Kspin_iff`) that the
stabilizer `K = ψ(SU_2(CC_n))` of `i_n` is the centralizer of `u = e ψ(J)` in `Spin(Q)`, and
records that the identification of this centralizer with `Spin` of the hyperplane `u^⊥` is
missing. This file supplies that algebraic piece.

General part (namespace `CliffAuto.Representability.SpinCentralizer`), for a quadratic form `Q`
on a vector space `V` over a field `K` and `u ∈ V` with `polar Q u u = 2 Q(u) ≠ 0`:
* `incl : Clf(u^⊥) →ₐ Clf(V)` is `CliffordAlgebra.map` of the inclusion `u^⊥ ↪ V`;
* `incl_injective`: it is injective (proved with an explicit representation
  `F : Clf(V) → M_2(Clf(u^⊥))`, `w + t u ↦ (w, t Q(u); t, -w)`, with `F (incl a) = diag(a, a')`;
  Mathlib's `leftInverse_map_of_leftInverse` does not apply since the orthogonal projection is
  not an isometry);
* `exists_decomp`, `decomp_unique`: `Clf(V) = incl Clf(u^⊥) ⊕ incl Clf(u^⊥) · u`;
* `exists_even_of_comm`: an even element commuting with `u` lies in `incl Clf(u^⊥)_+`;
* `mem_glgSpin_comm_iff`: `{x ∈ Spin(V,Q) : x u = u x} = incl '' Spin(u^⊥, Q|_{u^⊥})`, with
  `Spin` the workspace's `glgSpin` (`defn:spin`).

Specialization (namespace `CliffAuto.Representability.SymSpace`): `uElt_eq` (`u = e ψ(J)` is
the vector `u₀ = f + g`), `polar_u0`, `glgQ_neg_of_perp_u0` (the paper's form `Q = -glgQ` is
positive definite on `u₀^⊥`), `mem_Kspin_iff_perp`, and the bundle `thm_h_as_sym_space_K`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto leaf worker, NIGHT-QUEUE item 12) on 2026-11-13, working for Taylor
Dupuy. All Lean statements and proofs are AI-generated. The proofs are checked by the Lean
kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a human.
-/

open CliffordAlgebra CliffAuto.Clifford

noncomputable section

namespace CliffAuto.Representability.SpinCentralizer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (u : V)

/-- `u^⊥ = {v : polar Q u v = 0}`. -/
def perp : Submodule K V := LinearMap.ker (QuadraticMap.polarBilin Q u)

theorem mem_perp {v : V} : v ∈ perp Q u ↔ QuadraticMap.polar Q u v = 0 := Iff.rfl

/-- The restriction of `Q` to `u^⊥`. -/
abbrev Qp : QuadraticForm K (perp Q u) := Q.comp (perp Q u).subtype

/-- The inclusion `u^⊥ ↪ V` as an isometry. -/
def incIso : Qp Q u →qᵢ Q where
  toLinearMap := (perp Q u).subtype
  map_app' _ := rfl

/-- `Clf(u^⊥) → Clf(V)`, induced by the inclusion (`CliffordAlgebra.map`). -/
abbrev incl : CliffordAlgebra (Qp Q u) →ₐ[K] CliffordAlgebra Q := CliffordAlgebra.map (incIso Q u)

theorem incl_ι (w : perp Q u) : incl Q u (ι (Qp Q u) w) = ι Q (w : V) := by
  rw [incl, map_apply_ι]; rfl

/-- The coefficient `t(v) = polar(u,v)/polar(u,u)`. -/
def tL : V →ₗ[K] K := (QuadraticMap.polar Q u u)⁻¹ • QuadraticMap.polarBilin Q u

variable {Q u}

theorem tL_apply (v : V) : tL Q u v = (QuadraticMap.polar Q u u)⁻¹ * QuadraticMap.polar Q u v := rfl

theorem tL_self (hu : QuadraticMap.polar Q u u ≠ 0) : tL Q u u = 1 := by
  rw [tL_apply, inv_mul_cancel₀ hu]

theorem tL_perp {w : V} (hw : w ∈ perp Q u) : tL Q u w = 0 := by
  rw [tL_apply, (mem_perp Q u).1 hw, mul_zero]

variable (hu : QuadraticMap.polar Q u u ≠ 0)
include hu

/-- The orthogonal projection `v ↦ v - t(v) u` onto `u^⊥`. -/
def wL : V →ₗ[K] perp Q u :=
  LinearMap.codRestrict (perp Q u) (LinearMap.id - (tL Q u).smulRight u) fun v => by
    rw [mem_perp]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, tL_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hu, one_mul, sub_self]

theorem wL_apply (v : V) : (wL hu v : V) = v - tL Q u v • u := rfl

theorem decomp (v : V) : v = (wL hu v : V) + tL Q u v • u := by
  rw [wL_apply]; abel

theorem wL_perp (w : perp Q u) : wL hu (w : V) = w := by
  ext; rw [wL_apply, tL_perp w.2, zero_smul, sub_zero]

/-! ### The matrix representation `Clf(V) → M_2(Clf(u^⊥))` -/

local notation "Cp" => CliffordAlgebra (Qp Q u)

/-- `v ↦ (ι w, t Q(u); t, -ι w)` for `v = w + t u`. -/
def fMat : V →ₗ[K] Matrix (Fin 2) (Fin 2) Cp where
  toFun v := !![ι (Qp Q u) (wL hu v), algebraMap K Cp (tL Q u v * Q u);
    algebraMap K Cp (tL Q u v), -ι (Qp Q u) (wL hu v)]
  map_add' v v' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_mul, map_add, add_comm]
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, mul_assoc]

omit hu in
theorem polar_perp_u {w : V} (hw : w ∈ perp Q u) : QuadraticMap.polar Q w u = 0 := by
  rw [QuadraticMap.polar_comm]; exact hw

theorem fMat_sq (v : V) : fMat hu v * fMat hu v = algebraMap K _ (Q v) := by
  have hQ : Q v = Q (wL hu v : V) + tL Q u v * tL Q u v * Q u := by
    conv_lhs => rw [decomp hu v]
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
      polar_perp_u (wL hu v).2, smul_zero, add_zero, smul_eq_mul]
  have hι : ι (Qp Q u) (wL hu v) * ι (Qp Q u) (wL hu v) =
      algebraMap K Cp (Q (wL hu v : V)) := ι_sq_scalar _ _
  rw [Matrix.algebraMap_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fMat, Matrix.mul_apply, Fin.sum_univ_two, hι, hQ, ← map_mul, Algebra.commutes,
      map_add] <;> ring_nf
  rw [add_comm]

/-- `F : Clf(V) → M_2(Clf(u^⊥))`, the lift of `fMat`. -/
def F : CliffordAlgebra Q →ₐ[K] Matrix (Fin 2) (Fin 2) Cp :=
  CliffordAlgebra.lift Q ⟨fMat hu, fMat_sq hu⟩

theorem F_ι (v : V) : F hu (ι Q v) = fMat hu v := lift_ι_apply _ _ _

theorem wL_self : wL hu u = 0 := by
  ext; rw [wL_apply, tL_self hu, one_smul, sub_self]; rfl

theorem F_ι_u : F hu (ι Q u) = !![0, algebraMap K Cp (Q u); 1, 0] := by
  rw [F_ι]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fMat, tL_self hu, wL_self hu]

theorem F_incl (a : Cp) : F hu (incl Q u a) = Matrix.diagonal ![a, involute a] := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  | ι w =>
    rw [incl_ι, F_ι]
    ext i j; fin_cases i <;> fin_cases j <;> simp [fMat, wL_perp, tL_perp w.2]
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, Matrix.diagonal_add]
    congr 1; ext i; fin_cases i <;> simp

/-- **Injectivity** of `Clf(u^⊥) → Clf(V)` for `polar(u,u) ≠ 0`: the `(0,0)` entry of `F` is a
retraction. -/
theorem incl_injective : Function.Injective (incl Q u) := fun a b h => by
  have := congrArg (fun x => F hu x 0 0) h
  simpa [F_incl] using this

/-- Uniqueness of the decomposition `x = a + b u` with `a, b ∈ Clf(u^⊥)`. -/
theorem decomp_unique {a b a' b' : Cp}
    (h : incl Q u a + incl Q u b * ι Q u = incl Q u a' + incl Q u b' * ι Q u) :
    a = a' ∧ b = b' := by
  have h00 := congrArg (fun x => F hu x 0 0) h
  have h10 := congrArg (fun x => F hu x 1 0) h
  simp [F_incl, F_ι_u, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  exact ⟨h00, by simpa using congrArg involute h10⟩

theorem ι_decomp (v : V) :
    ι Q v = incl Q u (ι (Qp Q u) (wL hu v)) + tL Q u v • ι Q u := by
  conv_lhs => rw [decomp hu v]
  rw [map_add, map_smul, incl_ι]

omit hu in
theorem ι_u_mul_incl (a : Cp) : ι Q u * incl Q u a = incl Q u (involute a) * ι Q u := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι w =>
    rw [involute_ι, map_neg, incl_ι, neg_mul, eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap,
      (mem_perp Q u).1 w.2, map_zero]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, ← map_mul, ← map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, mul_add, ha, hb, add_mul]

omit hu in
theorem incl_involute (a : Cp) : incl Q u (involute a) = involute (incl Q u a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι w => simp
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

omit hu in
theorem incl_reverse (a : Cp) : incl Q u (reverse a) = reverse (incl Q u a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp only [reverse.commutes, AlgHom.commutes]
  | ι w => rw [reverse_ι, incl_ι, reverse_ι]
  | mul a b ha hb => rw [reverse.map_mul, map_mul, map_mul, reverse.map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

omit hu in
theorem incl_mem_evenOdd {n : ZMod 2} {a : Cp} (ha : a ∈ evenOdd (Qp Q u) n) :
    incl Q u a ∈ evenOdd Q n := by
  have : (evenOdd (Qp Q u) n).map (incl Q u).toLinearMap ≤ evenOdd Q n := by
    simp_rw [evenOdd, Submodule.map_iSup, Submodule.map_pow, ι_range_map_map]
    exact iSup_mono fun j => pow_le_pow_left' (LinearMap.map_le_range) _
  exact this ⟨a, ha, rfl⟩

/-- Every `x ∈ Clf(V)` is `a + b u` with `a, b ∈ Clf(u^⊥)`. -/
theorem exists_decomp (x : CliffordAlgebra Q) :
    ∃ a b : Cp, x = incl Q u a + incl Q u b * ι Q u := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap K _ r, 0, by simp⟩
  | ι v => exact ⟨ι (Qp Q u) (wL hu v), algebraMap K _ (tL Q u v), by rw [ι_decomp hu v, AlgHom.commutes,
      Algebra.smul_def]⟩
  | mul x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a * c + b * involute d * algebraMap K _ (Q u), a * d + b * involute c, ?_⟩
    have hA : ∀ z y, ι Q u * (incl Q u z * y) = incl Q u (involute z) * (ι Q u * y) := by
      intro z y; rw [← mul_assoc, ι_u_mul_incl, mul_assoc]
    have hB : ι Q u * ι Q u = algebraMap K _ (Q u) := ι_sq_scalar Q u
    simp only [map_add, map_mul, AlgHom.commutes, add_mul, mul_add, mul_assoc, hA, hB,
      ι_u_mul_incl]
    abel
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add, add_mul]; abel⟩

/-- Even elements of `Clf(V)` commuting with `u` come from even elements of `Clf(u^⊥)`. -/
theorem exists_even_of_comm {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0)
    (hc : x * ι Q u = ι Q u * x) : ∃ a ∈ evenOdd (Qp Q u) 0, incl Q u a = x := by
  obtain ⟨a, b, rfl⟩ := exists_decomp hu x
  have htop := (evenOdd_isCompl (Qp Q u)).sup_eq_top
  obtain ⟨a0, ha0, a1, ha1, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := a))
  obtain ⟨b0, hb0, b1, hb1, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := b))
  have hu1 : ι Q u ∈ evenOdd Q 1 := ι_mem_evenOdd_one Q u
  -- the odd part vanishes
  have hodd : incl Q u a1 + incl Q u b0 * ι Q u ∈ evenOdd Q 1 :=
    Submodule.add_mem _ (incl_mem_evenOdd ha1)
      (by simpa using SetLike.mul_mem_graded (incl_mem_evenOdd hb0) hu1)
  have hev : incl Q u a0 + incl Q u b1 * ι Q u ∈ evenOdd Q 0 :=
    Submodule.add_mem _ (incl_mem_evenOdd ha0)
      (by
        have := SetLike.mul_mem_graded (incl_mem_evenOdd hb1) hu1
        rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at this)
  have hsplit : incl Q u (a0 + a1) + incl Q u (b0 + b1) * ι Q u =
      (incl Q u a0 + incl Q u b1 * ι Q u) + (incl Q u a1 + incl Q u b0 * ι Q u) := by
    simp only [map_add, add_mul]; abel
  have h0 : incl Q u a1 + incl Q u b0 * ι Q u = 0 := by
    have hm : incl Q u a1 + incl Q u b0 * ι Q u ∈ evenOdd Q 0 := by
      have := Submodule.sub_mem _ hx hev
      rwa [hsplit, add_sub_cancel_left] at this
    exact (Submodule.disjoint_def.1 (evenOdd_isCompl Q).disjoint) _ hm hodd
  rw [hsplit, h0, add_zero] at hc ⊢
  -- commuting with `u` kills `b1`
  have hB : ι Q u * ι Q u = algebraMap K _ (Q u) := ι_sq_scalar Q u
  have hinv : incl Q u (involute b1) = -incl Q u b1 := by
    rw [involute_eq_of_mem_odd hb1, map_neg]
  have e : incl Q u b1 * algebraMap K _ (Q u) = -(incl Q u b1 * algebraMap K _ (Q u)) := by
    have := hc
    rw [add_mul, mul_add, mul_assoc, hB, ι_u_mul_incl, involute_eq_of_mem_even ha0, ← mul_assoc,
      ι_u_mul_incl, hinv, mul_assoc, hB, add_right_inj, neg_mul] at this
    exact this
  have h2 : (QuadraticMap.polar Q u u) • incl Q u b1 = 0 := by
    rw [QuadraticMap.polar_self, two_nsmul, add_smul, Algebra.smul_def, Algebra.commutes]
    exact eq_neg_iff_add_eq_zero.1 e
  have hb : incl Q u b1 = 0 := (smul_eq_zero.1 h2).resolve_left hu
  exact ⟨a0, ha0, by rw [hb, zero_mul, add_zero]⟩

theorem incl_mem_bigW_iff (z : Cp) : incl Q u z ∈ glgBigW Q ↔ z ∈ glgBigW (Qp Q u) := by
  constructor
  · rintro ⟨m, hm⟩
    have := decomp_unique hu (a := z) (b := 0) (a' := ι _ (wL hu m))
      (b' := algebraMap K _ (tL Q u m)) (by
        rw [map_zero, zero_mul, add_zero, ← hm, ι_decomp hu m, AlgHom.commutes, Algebra.smul_def])
    exact ⟨wL hu m, this.1.symm⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, (incl_ι Q u w).symm⟩

theorem incl_mem_bigVec_iff (z : Cp) : incl Q u z ∈ glgBigVec Q ↔ z ∈ glgBigVec (Qp Q u) := by
  rw [glgBigVec_mem_iff, glgBigVec_mem_iff]
  constructor
  · rintro ⟨r, m, hm⟩
    have := decomp_unique hu (a := z) (b := 0) (a' := algebraMap K _ r + ι _ (wL hu m))
      (b' := algebraMap K _ (tL Q u m)) (by
        rw [map_zero, zero_mul, add_zero, hm, ι_decomp hu m, map_add, AlgHom.commutes,
          AlgHom.commutes, Algebra.smul_def, add_assoc])
    exact ⟨r, wL hu m, this.1⟩
  · rintro ⟨r, w, rfl⟩; exact ⟨r, w, by rw [map_add, AlgHom.commutes, incl_ι]⟩

/-- **Centralizer of `u` in `Spin(V,Q)` = image of `Spin(u^⊥)`.** For a quadratic form `Q` over
a field and `u` with `polar Q u u = 2 Q(u) ≠ 0`, an element `x ∈ Clf(V,Q)` lies in `Spin(V,Q)`
(`defn:spin`, `glgSpin`) and commutes with `u` iff it is the image of an element of
`Spin(u^⊥, Q|_{u^⊥})` under the injective map `Clf(u^⊥) → Clf(V)` (`incl`, `incl_injective`). -/
theorem mem_glgSpin_comm_iff (x : CliffordAlgebra Q) :
    (x ∈ glgSpin Q ∧ x * ι Q u = ι Q u * x) ↔ ∃ a ∈ glgSpin (Qp Q u), incl Q u a = x := by
  constructor
  · rintro ⟨⟨hev, ⟨hmon1, hmon2⟩, hns, hW⟩, hc⟩
    obtain ⟨a, ha, rfl⟩ := exists_even_of_comm hu hev hc
    refine ⟨a, ⟨ha, ⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · obtain ⟨r, hr⟩ := Submodule.mem_one.1 hmon1
      refine Submodule.mem_one.2 ⟨r, incl_injective hu ?_⟩
      rw [AlgHom.commutes, hr, map_mul, incl_involute, incl_reverse]
    · intro v hv
      rw [← incl_mem_bigVec_iff hu, map_mul, map_mul, incl_reverse]
      exact hmon2 _ ((incl_mem_bigVec_iff hu v).2 hv)
    · apply incl_injective hu
      rw [map_mul, incl_reverse, hns, map_one]
    · intro w hw
      rw [← incl_mem_bigW_iff hu, map_mul, map_mul, incl_reverse]
      exact hW _ ((incl_mem_bigW_iff hu w).2 hw)
  · rintro ⟨a, ⟨hev, ⟨hmon1, hmon2⟩, hns, hW⟩, rfl⟩
    have hc : incl Q u a * ι Q u = ι Q u * incl Q u a := by
      rw [ι_u_mul_incl, involute_eq_of_mem_even hev]
    have hns' : incl Q u a * reverse (incl Q u a) = 1 := by
      rw [← incl_reverse, ← map_mul, hns, map_one]
    -- conjugating `y + t u` by `x = incl a`
    have hconj : ∀ (c : Cp) (t : K), incl Q u a * (incl Q u c + t • ι Q u) * reverse (incl Q u a)
        = incl Q u (a * c * reverse a) + t • ι Q u := by
      intro c t
      rw [mul_add, add_mul, map_mul, map_mul, incl_reverse, mul_smul_comm, smul_mul_assoc, hc,
        mul_assoc (ι Q u), hns', mul_one, mul_assoc]
    refine ⟨⟨incl_mem_evenOdd hev, ⟨?_, ?_⟩, hns', ?_⟩, hc⟩
    · obtain ⟨r, hr⟩ := Submodule.mem_one.1 hmon1
      exact Submodule.mem_one.2 ⟨r, by
        rw [← incl_reverse, ← incl_involute, ← map_mul, ← hr, AlgHom.commutes]⟩
    · intro v hv
      obtain ⟨r, m, rfl⟩ := (glgBigVec_mem_iff v).1 hv
      have hv' : algebraMap K _ r + ι Q m =
          incl Q u (algebraMap K _ r + ι (Qp Q u) (wL hu m)) + tL Q u m • ι Q u := by
        rw [ι_decomp hu m, map_add, AlgHom.commutes, add_assoc]
      rw [hv', hconj]
      refine Submodule.add_mem _ ((incl_mem_bigVec_iff hu _).2 (hmon2 _ ?_)) ?_
      · exact (glgBigVec_mem_iff _).2 ⟨r, wL hu m, rfl⟩
      · exact Submodule.smul_mem _ _ ((glgBigVec_mem_iff _).2 ⟨0, u, by simp⟩)
    · rintro _ ⟨m, rfl⟩
      rw [ι_decomp hu m, hconj]
      exact Submodule.add_mem _ ((incl_mem_bigW_iff hu _).2 (hW _ ⟨wL hu m, rfl⟩))
        (Submodule.smul_mem _ _ ⟨u, rfl⟩)

end CliffAuto.Representability.SpinCentralizer

/-! ### The case `Q = q - yz + x²` of `thm:h-as-sym-space` -/

namespace CliffAuto.Representability.SymSpace

open CliffAuto.Representability.SpinCentralizer CliffAuto.Domains.L4673

variable {p : ℕ}

variable (p) in
/-- `u₀ = f + g ∈ W_Q = (V_n × (ℝ × ℝ)) × ℝ`. -/
def u0 : ((Fin p → ℝ) × (ℝ × ℝ)) × ℝ := ((0, (1, 1)), 0)

theorem swapJ_eq_glgMx : swapJ (sumSq (Fin p)) = glgMx (q := sumSq (Fin p)) (u0 p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapJ, glgMx, u0]

/-- `u = e ψ(J)` is the vector `u₀ = f + g` of `W_Q`. -/
theorem uElt_eq : uElt p = ι (glgQ (sumSq (Fin p))) (u0 p) := by
  rw [uElt, swapJ_eq_glgMx, glgPsiC_Mx]
  show EquivEven.e0 _ * (EquivEven.v _ (0, (1, 1)) * EquivEven.e0 _) = EquivEven.v _ (0, (1, 1))
  rw [← EquivEven.neg_e0_mul_v, mul_neg, ← mul_assoc, EquivEven.e0_mul_e0, neg_one_mul, neg_neg]

theorem polar_u0 : QuadraticMap.polar (glgQ (sumSq (Fin p))) (u0 p) (u0 p) ≠ 0 := by
  rw [QuadraticMap.polar_self]
  simp [u0]

theorem mem_Kspin_iff_perp (z : Spin p) :
    z ∈ Kspin p ↔ ∃ a ∈ glgSpin (Qp (glgQ (sumSq (Fin p))) (u0 p)),
      incl _ (u0 p) a = (z : CliffordAlgebra (glgQ (sumSq (Fin p)))) := by
  rw [mem_Kspin_iff, uElt_eq, ← mem_glgSpin_comm_iff polar_u0]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

theorem glgQ_neg_of_perp_u0 (m : ((Fin p → ℝ) × (ℝ × ℝ)) × ℝ)
    (hm : m ∈ perp (glgQ (sumSq (Fin p))) (u0 p)) (h0 : m ≠ 0) :
    glgQ (sumSq (Fin p)) m < 0 := by
  obtain ⟨⟨w, y, z⟩, x⟩ := m
  rw [mem_perp] at hm
  simp [QuadraticMap.polar, u0, QuadraticMap.weightedSumSquares_apply] at hm ⊢
  have hyz : z = -y := by linear_combination hm
  subst hyz
  have hs : 0 ≤ ∑ i, w i * w i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_contra hcon
  rw [not_lt] at hcon
  have hy : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hx : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hsum : ∑ i, w i * w i = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hw : w = 0 := funext fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))).1 hsum i
      (Finset.mem_univ _)
    simpa using this
  apply h0
  simp [hw, hx, hy]

/-- **`thm:h-as-sym-space`, the `K = Spin_{n+1}(ℝ)` piece** (auto tex, label
`thm:h-as-sym-space`, line 3999; `K` as in `Kspin`, `stabilizer_spin`):

> `ℋ^{n+1} ≅ Spin_{1,n+1}(ℝ)/K` where `K=Spin_{n+1}(ℝ)` is a maximal compact subgroup.

PARTIAL. Proved here, for `Q = q - yz + x²` on `W_Q = V_n ⊕ ℝf ⊕ ℝg ⊕ ℝe` (Mathlib form
`glgQ = -Q`) and `u₀ = f + g`:
1. `Clf(u₀^⊥) → Clf(Q)` (induced by the inclusion) is injective;
2. `u = e ψ(J)` of `SymSpace.lean` equals the vector `u₀`;
3. the paper's form `Q` is positive definite on `u₀^⊥` (`glgQ < 0` off `0`);
4. `z ∈ K = ψ(SU_2(CC_n))` iff `z` is the image of an element of `Spin(u₀^⊥)` (`glgSpin` of
   the restricted form, `defn:spin`).

Divergences / what remains of `thm:h-as-sym-space`:
* `Spin(u₀^⊥)` is not identified with `Spin_{n+1}(ℝ)` of the standard form: that needs an
  isometry `u₀^⊥ ≅ ℝ^{n+1}` (dimension count and an orthonormal basis), not built here.
* `K` is shown to be the image of `Spin(u₀^⊥)` as sets of Clifford elements; no group
  isomorphism `Spin(u₀^⊥) ≃* K` is packaged (the map is injective and multiplicative, so this
  is formal once `glgSpin` of `u₀^⊥` is given a monoid structure).
* "Maximal compact" and the diffeomorphism `ℋ^{n+1} ≅ G/K` are not formalized (no topology or
  Lie structure on `Spin(Q)`), as in `thm_h_as_sym_space`.
* The printed proof goes through `O_{1,n+1}(ℝ)°`; this proof is purely Clifford-algebraic. -/
theorem thm_h_as_sym_space_K :
    Function.Injective (incl (glgQ (sumSq (Fin p))) (u0 p)) ∧
    uElt p = ι (glgQ (sumSq (Fin p))) (u0 p) ∧
    (∀ m ∈ perp (glgQ (sumSq (Fin p))) (u0 p), m ≠ 0 → glgQ (sumSq (Fin p)) m < 0) ∧
    (∀ z : Spin p, z ∈ Kspin p ↔ ∃ a ∈ glgSpin (Qp (glgQ (sumSq (Fin p))) (u0 p)),
      incl _ (u0 p) a = (z : CliffordAlgebra (glgQ (sumSq (Fin p))))) :=
  ⟨incl_injective polar_u0, uElt_eq, glgQ_neg_of_perp_u0, mem_Kspin_iff_perp⟩

end CliffAuto.Representability.SymSpace

