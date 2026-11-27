import Mathlib

/-!
# Orders and discriminants in finite-dimensional `ℚ`-algebras

Manuscript: `cliff-revised.tex`, Section 3 "Orders in Rational Clifford Algebras"
(`sec:maximal-orders`, lines 2286–3320), Subsection `subsec:maximal-orders`.

* `CliffAuto.Orders.IsOrder`: the paper's definition of an order (line 2290), with `F = ℚ`:
  a subring `O ⊂ A` that is a finitely generated `ℤ`-module and generates `A` as a
  `ℚ`-algebra. (The referee's S03-16 notes this definition is wrong for `F ≠ ℚ`; we only
  use `F = ℚ`, which is the case of rational Clifford algebras treated in Section 3.)
* `CliffAuto.Orders.disc`: the `ℤ`-algebra discriminant `D_O = det (tr(a_i a_j))` of
  line 2360, for a `ℤ`-basis `a_i` of `O`, where `tr` is the trace over `ℚ` of the
  *left* regular representation `a ↦ x a` on `A` (the referee's correction S03-17 of
  the typo "`x → a x`").
* `CliffAuto.Orders.disc_isInt`, `disc_eq_index_sq_mul`, `disc_ne_zero_of_disc_ne_zero`,
  `exists_maximal_and_finite`: `lem:discriminant-basics` (lines 2383–2414), with item (2)
  in the general form demanded by the referee's S03-15 (`D(O) = [O':O]^2 D(O')` for an
  arbitrary finite index, proved by an elementary-divisor / determinant argument).

Convention: everything is for left multiplication (left regular representation).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running
as a subagent of a Claude Code / Claude Agent SDK workflow) for Taylor Dupuy on 2026-11-08.
The Lean statements are AI translations of the manuscript statements, with the divergences
recorded in the docstrings; the proofs were produced by the agent and are checked by Lean.
No human has reviewed this file yet. Responsibility for the mathematics remains with the
human authors of the manuscript.
-/

namespace CliffAuto.Orders

open Module

universe u

variable {A : Type u} [Ring A] [Algebra ℚ A]

/-- An *order* in the `ℚ`-algebra `A`: a subring `O ⊂ A` that is a finitely generated
`ℤ`-module and generates `A` as a `ℚ`-algebra.

Manuscript: `cliff-revised.tex`, line 2290 (definition of order), with `F = ℚ`. -/
def IsOrder (O : Subring A) : Prop :=
  O.toAddSubgroup.FG ∧ Algebra.adjoin ℚ (O : Set A) = ⊤

/-- The index `[O' : O]` of `O` in `O'` (as additive groups; `0` if infinite).
This is `AddSubgroup.relIndex`, so it equals `[O' : O ∩ O']`. -/
noncomputable def index (O O' : Subring A) : ℕ :=
  O.toAddSubgroup.relIndex O'.toAddSubgroup

/-- A *maximal order*: an order not properly contained in any other order.

Manuscript: line 2368. -/
def IsMaximalOrder (O : Subring A) : Prop :=
  IsOrder O ∧ ∀ O' : Subring A, IsOrder O' → O ≤ O' → O' = O

/-- `p`-maximality, in the form of the second definition (line 2417): the index of `O` in
every order containing it is not divisible by `p`. -/
def IsPMaximal (p : ℕ) (O : Subring A) : Prop :=
  IsOrder O ∧ ∀ O' : Subring A, IsOrder O' → O ≤ O' → ¬ p ∣ index O O'

/-- The trace over `ℚ` of the left regular representation `a ↦ x a` of `A`. -/
noncomputable def ltrace (x : A) : ℚ :=
  LinearMap.trace ℚ A (LinearMap.mulLeft ℚ x)

/-- The trace form `(x, y) ↦ tr(x y)` as a `ℚ`-bilinear map. -/
noncomputable def traceForm : A →ₗ[ℚ] A →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ A).compr₂ ((LinearMap.trace ℚ A).comp (LinearMap.mul ℚ A))

theorem traceForm_apply (x y : A) : traceForm x y = ltrace (x * y) := rfl

/-- The `ℤ`-algebra discriminant `D = det (tr(a_i a_j))_{i,j}` of a finite family `a`
(in practice a `ℤ`-basis of an order), `tr` the left-regular trace over `ℚ`.

Manuscript: line 2360 (definition of `D_O`). -/
noncomputable def disc {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → A) : ℚ :=
  Matrix.det (Matrix.of fun i j => ltrace (a i * a j))

section basis

variable {O : Subring A} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coe_eq_sum (b : Basis ι ℤ O) (x : A) (hx : x ∈ O) :
    x = ∑ i, ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) • (b i : A) := by
  calc x = ((∑ i, b.repr ⟨x, hx⟩ i • b i : O) : A) := by rw [b.sum_repr]
    _ = _ := by simp [Int.cast_smul_eq_zsmul]

omit [Fintype ι] [DecidableEq ι] in
theorem linearIndependent_coe (b : Basis ι ℤ O) :
    LinearIndependent ℚ (fun i => (b i : A)) := by
  have hZ : LinearIndependent ℤ (fun i => (b i : A)) :=
    b.linearIndependent.map' (O.subtype.toAddMonoidHom.toIntLinearMap)
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZ

theorem span_coe_eq_top (hO : IsOrder O) (b : Basis ι ℤ O) :
    ⊤ ≤ Submodule.span ℚ (Set.range fun i => (b i : A)) := by
  have hsub : (O : Set A) ⊆ Submodule.span ℚ (Set.range fun i => (b i : A)) := by
    intro x hx
    rw [coe_eq_sum b x hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  intro x _
  have hx : x ∈ Algebra.adjoin ℚ (O : Set A) := by rw [hO.2]; trivial
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  refine (Submodule.span_le.2 ?_) hx
  have hcl : Submonoid.closure (O : Set A) ≤ O.toSubmonoid :=
    Submonoid.closure_le.2 subset_rfl
  exact fun y hy => hsub (hcl hy)

/-- A `ℤ`-basis of an order is a `ℚ`-basis of `A`. -/
noncomputable def basisQ (hO : IsOrder O) (b : Basis ι ℤ O) : Basis ι ℚ A :=
  Basis.mk (linearIndependent_coe b) (span_coe_eq_top hO b)

@[simp] theorem basisQ_apply (hO : IsOrder O) (b : Basis ι ℤ O) (i : ι) :
    basisQ hO b i = (b i : A) := Basis.mk_apply _ _ _

theorem basisQ_repr (hO : IsOrder O) (b : Basis ι ℤ O) (x : A) (hx : x ∈ O) (i : ι) :
    (basisQ hO b).repr x i = ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) := by
  have h := coe_eq_sum b x hx
  have h' : x = ∑ j, ((b.repr ⟨x, hx⟩ j : ℤ) : ℚ) • basisQ hO b j := by
    simpa using h
  conv_lhs => rw [h']
  rw [Basis.repr_sum_self]

/-- The left-regular trace of an element of an order is an integer. -/
theorem ltrace_eq_int (hO : IsOrder O) (b : Basis ι ℤ O) (x : A) (hx : x ∈ O) :
    ltrace x = ((∑ i, b.repr ⟨x * b i, O.mul_mem hx (b i).2⟩ i : ℤ) : ℚ) := by
  rw [ltrace, LinearMap.trace_eq_matrix_trace ℚ (basisQ hO b), Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basisQ_apply, LinearMap.mulLeft_apply,
    basisQ_repr hO b _ (O.mul_mem hx (b i).2)]

theorem disc_eq_det_toMatrix₂ (hO : IsOrder O) (b : Basis ι ℤ O) :
    disc (fun i => (b i : A)) =
      (LinearMap.toMatrix₂ (basisQ hO b) (basisQ hO b) traceForm).det := by
  rw [disc]
  congr 1
  ext i j
  simp [LinearMap.toMatrix₂_apply, traceForm_apply]

end basis

section discriminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `lem:discriminant-basics` (1), lines 2385, 2394–2396: `D_O ∈ ℤ` for a `ℤ`-basis of an
order `O`. -/
theorem disc_isInt {O : Subring A} (hO : IsOrder O) (b : Basis ι ℤ O) :
    ∃ z : ℤ, disc (fun i => (b i : A)) = z := by
  let T : ι → ι → ℤ := fun i j =>
    ∑ k, b.repr ⟨(b i : A) * b j * b k,
      O.mul_mem (O.mul_mem (b i).2 (b j).2) (b k).2⟩ k
  refine ⟨(Matrix.of T).det, ?_⟩
  have hc : ((Matrix.of T).det : ℚ) = ((Int.castRingHom ℚ).mapMatrix (Matrix.of T)).det := by
    rw [← RingHom.map_det]; rfl
  rw [disc, hc]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  rw [ltrace_eq_int hO b _ (O.mul_mem (b i).2 (b j).2)]

/-- Change of `ℚ`-basis for the trace form. -/
theorem det_toMatrix₂_traceForm_change {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Basis ι ℚ A) (C : Basis κ ℚ A) (e : κ ≃ ι) :
    (LinearMap.toMatrix₂ C C (traceForm (A := A))).det =
      ((B.toMatrix (C.reindex e)).det) ^ 2 * (LinearMap.toMatrix₂ B B traceForm).det := by
  have key := LinearMap.toMatrix₂_mul_basis_toMatrix B B (C.reindex e) (C.reindex e)
    (traceForm (A := A))
  have hre : LinearMap.toMatrix₂ (C.reindex e) (C.reindex e) (traceForm (A := A)) =
      Matrix.reindex e e (LinearMap.toMatrix₂ C C traceForm) := by
    ext i j
    simp [LinearMap.toMatrix₂_apply, Basis.reindex_apply]
  rw [hre] at key
  rw [← Matrix.det_reindex_self e, ← key, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

/-- `lem:discriminant-basics` (2), generalized as in the referee's S03-15
(`sec-03-orders.md`, RESOLVED-IN-REPORT): if `O ⊆ O'` are orders with `ℤ`-bases `b, b'`,
then `D_O = [O' : O]^2 · D_{O'}`. Manuscript lines 2386, 2397–2400 (stated there only for
index `p`).

DIVERGENCE: general finite index instead of index `p` (S03-15); both bases are indexed by
the same type (no loss: any two bases of `A` have the same cardinality). -/
theorem disc_eq_index_sq_mul {O O' : Subring A} (hO : IsOrder O) (hO' : IsOrder O')
    (hle : O ≤ O') (b : Basis ι ℤ O) (b' : Basis ι ℤ O') :
    disc (fun i => (b i : A)) = (index O O' : ℚ) ^ 2 * disc (fun i => (b' i : A)) := by
  set B := basisQ hO b
  set B' := basisQ hO' b'
  -- the change-of-basis matrix over `ℤ`
  let v : ι → O' := fun j => ⟨b j, hle (b j).2⟩
  let Pz : Matrix ι ι ℤ := b'.toMatrix v
  have hP : B'.toMatrix B = (Int.castRingHom ℚ).mapMatrix Pz := by
    ext i j
    simp only [Basis.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Pz,
      B, basisQ_apply, v]
    rw [basisQ_repr hO' b' _ (hle (b j).2)]
  -- the index is `|det Pz|`
  let f : O' →+ A := O'.subtype.toAddMonoidHom
  let N : AddSubgroup O' := O.toAddSubgroup.comap f
  have hrange : f.range = O'.toAddSubgroup := by
    ext x
    simp [f]
  have hidx : index O O' = N.index := by
    rw [index, AddSubgroup.index_comap, hrange]
  let eN : O ≃+ N :=
    { toFun := fun x => ⟨⟨x, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let bN : Basis ι ℤ N := b.map eN.toIntLinearEquiv
  have hdet := AddSubgroup.index_eq_natAbs_det b' N bN
  have hv : (fun i => ((bN i : N) : O')) = v := by
    funext i
    rfl
  rw [hv, Basis.det_apply] at hdet
  -- assemble
  have h1 := disc_eq_det_toMatrix₂ hO b
  have h2 := disc_eq_det_toMatrix₂ hO' b'
  have hch := det_toMatrix₂_traceForm_change B' B (Equiv.refl ι)
  have hreB : B.reindex (Equiv.refl ι) = B := by ext; simp
  rw [hreB, hP, ← RingHom.map_det] at hch
  rw [h1, h2, hch, hidx, hdet]
  congr 1
  simp only [eq_intCast]
  have h3 : ((Pz.det.natAbs ^ 2 : ℕ) : ℤ) = Pz.det ^ 2 := by
    push_cast; exact sq_abs _
  change ((Pz.det ^ 2 : ℤ) : ℚ) = ((Pz.det.natAbs ^ 2 : ℕ) : ℚ)
  rw [← h3, Int.cast_natCast]

/-- `lem:discriminant-basics` (2) in the paper's literal form (lines 2386, 2397): if
`[O' : O] = p` (any nonzero natural number `p`) then `D_{O'} = D_O / p^2`. -/
theorem disc_eq_div_of_index_eq {O O' : Subring A} (hO : IsOrder O) (hO' : IsOrder O')
    (hle : O ≤ O') (b : Basis ι ℤ O) (b' : Basis ι ℤ O') {p : ℕ} (hp : p ≠ 0)
    (hidx : index O O' = p) :
    disc (fun i => (b' i : A)) = disc (fun i => (b i : A)) / (p : ℚ) ^ 2 := by
  rw [disc_eq_index_sq_mul hO hO' hle b b', hidx]
  have : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  field_simp

/-- `lem:discriminant-basics` (3), lines 2387, 2401–2405: if `D_O ≠ 0` then the
discriminant of every order of `A` is nonzero. (Our proof goes through `ℚ`-bases of `A`:
the trace form has nonzero Gram determinant in one basis iff in every basis. The paper's
proof via `O ∩ O'` also works.) -/
theorem disc_ne_zero_of_disc_ne_zero {O O' : Subring A} (hO : IsOrder O) (hO' : IsOrder O')
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis ι ℤ O) (b' : Basis κ ℤ O')
    (h : disc (fun i => (b i : A)) ≠ 0) : disc (fun i => (b' i : A)) ≠ 0 := by
  set B := basisQ hO b
  set B' := basisQ hO' b'
  let e : κ ≃ ι := B'.indexEquiv B
  rw [disc_eq_det_toMatrix₂ hO b] at h
  rw [disc_eq_det_toMatrix₂ hO' b', det_toMatrix₂_traceForm_change B B' e]
  refine mul_ne_zero (pow_ne_zero _ ?_) h
  have hinv := Basis.toMatrix_mul_toMatrix_flip B (B'.reindex e)
  intro h0
  have := congrArg Matrix.det hinv
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- Every order has a finite `ℤ`-basis (it is a finitely generated torsion-free abelian
group). -/
theorem exists_basis {O : Subring A} (hO : IsOrder O) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ), Nonempty (Basis κ ℤ O) := by
  classical
  haveI : Module.Finite ℤ O :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg O.toAddSubgroup).2 hO.1)
  haveI : Module.IsTorsionFree ℤ O := ⟨fun r hr x y hxy => by
    have hr0 : r ≠ 0 := hr.ne_zero
    apply Subtype.ext
    have h : ((r • x : O) : A) = ((r • y : O) : A) := congrArg Subtype.val hxy
    have h' : (r : ℚ) • (x : A) = (r : ℚ) • (y : A) := by
      simpa [Int.cast_smul_eq_zsmul] using h
    exact smul_right_injective A (Int.cast_ne_zero.2 hr0) h'⟩
  haveI : Module.Free ℤ O := Module.free_of_finite_type_torsion_free'
  exact ⟨_, inferInstance, Classical.decEq _, ⟨Module.Free.chooseBasis ℤ O⟩⟩

/-- The index of `O'` in `M` kills `M / O'`. -/
theorem index_nsmul_mem (O' M : Subring A) {x : A} (hx : x ∈ M) : index O' M • x ∈ O' := by
  let f : M →+ A := M.subtype.toAddMonoidHom
  have hrange : f.range = M.toAddSubgroup := by
    ext y
    simp [f]
  have hidx : index O' M = (O'.toAddSubgroup.comap f).index := by
    rw [index, AddSubgroup.index_comap, hrange]
  have := AddSubgroup.nsmul_index_mem (O'.toAddSubgroup.comap f) ⟨x, hx⟩
  rw [← hidx] at this
  simpa [f] using this

/-- `lem:discriminant-basics` (4), lines 2388–2389, 2406–2413: if some order has nonzero
discriminant, then every order of `A` is contained in at least one maximal order, and in only
finitely many. -/
theorem exists_maximal_and_finite {O : Subring A} (hO : IsOrder O)
    (b : Basis ι ℤ O) (h : disc (fun i => (b i : A)) ≠ 0) (O' : Subring A) (hO' : IsOrder O') :
    (∃ M : Subring A, IsMaximalOrder M ∧ O' ≤ M) ∧
      {M : Subring A | IsMaximalOrder M ∧ O' ≤ M}.Finite := by
  classical
  obtain ⟨ι', _, _, ⟨b'⟩⟩ := exists_basis hO'
  have hD' := disc_ne_zero_of_disc_ne_zero hO hO' b b' h
  obtain ⟨z, hz⟩ := disc_isInt hO' b'
  set m := z.natAbs with hmdef
  have hz0 : z ≠ 0 := by rintro rfl; exact hD' (by simp [hz])
  have hm : 0 < m := Int.natAbs_pos.2 hz0
  -- every order containing `O'` lies in `(1/m) O'`
  have key : ∀ M : Subring A, IsOrder M → O' ≤ M → ∀ x ∈ M, m • x ∈ O' := by
    intro M hM hle x hx
    obtain ⟨κ, _, _, ⟨bM⟩⟩ := exists_basis hM
    let e : κ ≃ ι' := (basisQ hM bM).indexEquiv (basisQ hO' b')
    let bM' : Basis ι' ℤ M := bM.reindex e
    have hrel := disc_eq_index_sq_mul hO' hM hle b' bM'
    obtain ⟨w, hw⟩ := disc_isInt hM bM'
    rw [hz, hw] at hrel
    have hzint : z = (index O' M : ℤ) ^ 2 * w := by exact_mod_cast hrel
    have hk : index O' M ∣ m := by
      have : (index O' M : ℤ) ∣ z := ⟨index O' M * w, by rw [hzint]; ring⟩
      exact Int.natCast_dvd.1 this
    obtain ⟨c, hc⟩ := hk
    rw [hc, mul_comm, mul_smul]
    exact O'.toAddSubgroup.nsmul_mem (index_nsmul_mem O' M hx) c
  let T : Set (Subring A) := {M | IsOrder M ∧ O' ≤ M}
  let F : Subring A → Set (ι' → Fin m) :=
    fun M => {r | (∑ i, (((r i).val : ℚ) / m) • (b' i : A)) ∈ M}
  have sub : ∀ M1 ∈ T, ∀ M2 ∈ T, F M1 = F M2 → M1 ≤ M2 := by
    intro M1 hM1 M2 hM2 hF x hx
    have hmx := key M1 hM1.1 hM1.2 x hx
    set a := b'.repr ⟨m • x, hmx⟩
    have hsum := coe_eq_sum b' (m • x) hmx
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hxsum : x = ∑ i, ((a i : ℚ) / m) • (b' i : A) := by
      have : x = (m : ℚ)⁻¹ • (m • x) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hmQ, one_smul]
      rw [this, hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    let r : ι' → Fin m := fun i =>
      ⟨(a i % (m : ℤ)).toNat, by
        have h0 := Int.emod_nonneg (a i) (b := (m : ℤ)) (by exact_mod_cast hm.ne')
        have h1 := Int.emod_lt_of_pos (a i) (b := (m : ℤ)) (by exact_mod_cast hm)
        omega⟩
    have hr : ∀ i, ((r i).val : ℚ) = ((a i % (m : ℤ) : ℤ) : ℚ) := by
      intro i
      have h0 := Int.emod_nonneg (a i) (b := (m : ℤ)) (by exact_mod_cast hm.ne')
      simp only [r]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    let u : A := ∑ i, ((a i / (m : ℤ) : ℤ) : ℚ) • (b' i : A)
    let v : A := ∑ i, (((r i).val : ℚ) / m) • (b' i : A)
    have huv : x = u + v := by
      rw [hxsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, hr]
      congr 1
      have h1 : ((a i : ℤ) : ℚ) =
          (m : ℚ) * ((a i / (m : ℤ) : ℤ) : ℚ) + ((a i % (m : ℤ) : ℤ) : ℚ) := by
        have := Int.emod_def (a i) (m : ℤ)
        have h2 : a i = (m : ℤ) * (a i / (m : ℤ)) + a i % (m : ℤ) := by linarith
        conv_lhs => rw [h2]
        push_cast
        ring
      rw [h1, add_div, mul_div_cancel_left₀ _ hmQ]
    have hu : u ∈ O' := by
      refine Subring.sum_mem _ fun i _ => ?_
      rw [Int.cast_smul_eq_zsmul]
      exact O'.toAddSubgroup.zsmul_mem (b' i).2 _
    have hv1 : v ∈ M1 := by
      have : v = x - u := by rw [huv, add_sub_cancel_left]
      rw [this]
      exact M1.sub_mem hx (hM1.2 hu)
    have hrF : r ∈ F M2 := hF ▸ hv1
    rw [huv]
    exact M2.add_mem (hM2.2 hu) hrF
  have hinj : Set.InjOn F T := fun M1 hM1 M2 hM2 hF =>
    le_antisymm (sub M1 hM1 M2 hM2 hF) (sub M2 hM2 M1 hM1 hF.symm)
  have hfin : T.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨?_, hfin.subset fun M hM => ⟨hM.1.1, hM.2⟩⟩
  obtain ⟨M, hOM, hmax⟩ := hfin.exists_le_maximal (a := O') ⟨hO', le_rfl⟩
  refine ⟨M, ⟨hmax.1.1, fun M' hM' hle => le_antisymm (hmax.2 ⟨hM', hOM.trans hle⟩ hle) hle⟩,
    hOM⟩

end discriminant

end CliffAuto.Orders
