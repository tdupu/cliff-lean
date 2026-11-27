import CliffAuto.Mobius.AffineMoebius

/-!
# `thm:gm-to-gl2`: a Möbius matrix lies in `GL₂(C_n)`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, label
`thm:gm-to-gl2`, line 3906 (§`sec:mobius`):

> Let `(a b; c d) ∈ M₂(C_n)` be a matrix as in Definition `def:moebius`, that is,
> `x ↦ (ax+b)(cx+d)^{-1}` induces a homeomorphism of `S^m` for every `m ≥ n`. Then
> `(a b; c d) ∈ GL₂(C_n)`; in particular each of `a,b,c,d` is `0` or lies in the Clifford
> group `C_n^×`.

Main result: `gm_to_gl2`. The hypothesis is `IsMoebiusMatrix` of
`CliffAuto/Mobius/Inverses.lean`, the reading of `def:moebius` "in the weakest sense" fixed in
the tex before `lem:inverses` (`D_n ≠ ∅`, and for every `m ≥ n` a homeomorphism `g_m` of
`S^m` with `g_m(x) = (ax+b)(cx+d)^{-1} ∈ V_m` on `D_m`).

## Proof used (differs from the tex)

The tex splits into the cases `g_n(∞) = ∞` and `g_n^{-1}(∞) ∈ V_n`, uses `lem:poles` and limits
`x → ∞`, and reduces to `lem:affine-moebius`. Here the proof is algebraic and uses the
homeomorphisms only through the formula on `D_m`, for `m = n` and `m = n + 1` (as in
`rem:m-clause`):

1. `lem:inverses` (`inverses_relations`) gives `Δ ∈ ℝ^×` and the relations.
2. For `X, U ∈ D_m`: `(Xc^* + d^*)(g(U) - g(X))(cU + d) = Δ (U - X)` (`diff_identity`; compare
   `[Ahlfors1984, (7.3)]`). Taking `U = X + t e` with `e f = 1`, the vector `g(U) - g(X)` has
   inverse `(Δt)^{-1}(w f w^* + t c w^*)`, `w = cX + d`, which is again a vector; two values of
   `t` give `c w^*, w f w^* ∈ V_m` (`core`).
3. With `m = n` and `f` any vector, `w V_n w^* ⊆ V_n`; with `m = n + 1`, `f = -i_n`, as in the
   proof of `lem:affine-moebius`, `w w̄ ∈ ℝ`. So `w ∈ C_n^×` for every `X ∈ D_n`
   (`w_mem_group`).
4. Entries: `c = (c w^*)(w^*)^{-1}` is `0` or in `C_n^×`. The same argument applied to the
   rearranged matrices `(c d; a b)`, `(b a; d c)`, `(d c; b a)` (which satisfy the same
   relations, with `±Δ`, and whose formulas are `1/g(x)`, `g(1/x)`, `1/g(1/x)` on the relevant
   lines) gives `a, d, b` (`entries`).
5. `GL₂`: on `D_n`, `g (x;1)(1, x̄) g^τ = (w w̄)(y;1)(1, ȳ)` with `y = g_n(x)`, so `u ū`, `w w̄`
   are real and `u w̄ ∈ V_n` (`u = ax + b`). These are quadratic in `x`; extending from the
   cofinite part of lines (`finite_nonunit`) to all of `V_n` and reading off coefficients along
   `t x` gives the six conditions of `def:gl2` (`glgGL2`) directly (`mem_GL2`).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs are AI-generated. The proofs are checked by the Lean kernel; the fidelity
of the statements to the manuscript has NOT been reviewed by a human.
-/

namespace CliffAuto.Mobius.GMtoGL2

open CliffordAlgebra CliffAuto.Clifford CliffAuto.Clifford.Generation CliffAuto.Mobius.Inverses
  CliffAuto.Mobius.AffineMoebius

noncomputable section

local instance instInvertibleTwoGM : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

variable {p : ℕ}

/-! ### Clifford vectors of `C_n` -/

theorem reverse_vec_mem {v : C p} (hv : v ∈ Vec (Q p)) : reverse v = v :=
  reverse_of_mem_Vec hv

/-- A Clifford vector `v` has `v v̄ = v̄ v = N(v) ∈ ℝ`, with `N(v) = 0` only for `v = 0`. -/
theorem vec_norm {v : C p} (hv : v ∈ Vec (Q p)) : ∃ n : ℝ,
    v * bar (Q p) v = algebraMap ℝ (C p) n ∧ bar (Q p) v * v = algebraMap ℝ (C p) n ∧
      (n = 0 → v = 0) := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (Q p) v).1 hv
  refine ⟨r ^ 2 + Q p w, nrd_vec (Q p) r w, ?_, fun h0 => ?_⟩
  · have hc : clfι (Q p) w * algebraMap ℝ (C p) r = algebraMap ℝ (C p) r * clfι (Q p) w :=
      (Algebra.commutes r _).symm
    rw [bar_vec, map_add, map_pow]
    have := clfι_sq (Q p) w
    calc (algebraMap ℝ (C p) r - clfι (Q p) w) * (algebraMap ℝ (C p) r + clfι (Q p) w)
        = algebraMap ℝ (C p) r ^ 2 - clfι (Q p) w * clfι (Q p) w := by
          rw [sub_mul, mul_add, mul_add, hc]; noncomm_ring
      _ = _ := by rw [this, sub_neg_eq_add]
  · obtain ⟨rfl, rfl⟩ := Q_anisotropic p r w (by rw [← pow_two]; exact h0)
    simp

theorem algebraMap_C_injective : Function.Injective (algebraMap ℝ (C p)) :=
  algebraMap_injective (-(Q p))

/-- If `Y ∈ V` and `Y Z = s ≠ 0` with `s ∈ ℝ`, then `Z ∈ V` (`Z = s Y^{-1}`). -/
theorem mem_Vec_of_mul_eq {Y Z : C p} (hY : Y ∈ Vec (Q p)) {s : ℝ} (hs : s ≠ 0)
    (h : Y * Z = algebraMap ℝ (C p) s) : Z ∈ Vec (Q p) := by
  obtain ⟨n, -, h2, h0⟩ := vec_norm hY
  have key : algebraMap ℝ (C p) n * Z = algebraMap ℝ (C p) s * bar (Q p) Y := by
    rw [← h2, mul_assoc, h, ← Algebra.commutes]
  have hn : n ≠ 0 := by
    rintro rfl
    have hY0 := h0 rfl
    rw [hY0, zero_mul] at h
    exact hs (algebraMap_C_injective (by rw [← h, map_zero]))
  have key' : n • Z = s • bar (Q p) Y := by rw [Algebra.smul_def, Algebra.smul_def, key]
  have hZ : Z = (n⁻¹ * s) • bar (Q p) Y := by
    rw [← smul_smul, ← key', smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [hZ]
  exact Submodule.smul_mem _ _ (bar_mem_Vec _ (by exact hY))

theorem isUnit_of_vec {Y : C p} (hY : Y ∈ Vec (Q p)) (h0 : Y ≠ 0) : IsUnit Y :=
  isUnit_of_mem_Vec_of_ne_zero (Q p) (Q_anisotropic p) hY h0

theorem mem_group_of_vec {Y : C p} (hY : Y ∈ Vec (Q p)) (h0 : Y ≠ 0) :
    Y ∈ cliffordGroup (Q p) :=
  ⟨para_mem_cliffordMonoid _ hY, isUnit_of_vec hY h0⟩

theorem inverse_mem_Vec {Y : C p} (hY : Y ∈ Vec (Q p)) (hu : IsUnit Y) :
    Ring.inverse Y ∈ Vec (Q p) :=
  mem_Vec_of_mul_eq hY one_ne_zero (by rw [Ring.mul_inverse_cancel _ hu, map_one])

/-- If `x ∈ C_n^×` and `C x^* ∈ V_n`, then `C` is `0` or lies in `C_n^×`. -/
theorem entry_of {C' W' : C p} (hW : W' ∈ cliffordGroup (Q p))
    (hv : C' * reverse W' ∈ Vec (Q p)) : C' ∈ cliffordGroup (Q p) ∨ C' = 0 := by
  obtain ⟨u, hu⟩ := hW.2
  have hinv : ((u⁻¹ : (C p)ˣ) : C p) ∈ cliffordGroup (Q p) :=
    inv_mem_cliffordGroup (u := u) (by rw [hu]; exact hW)
  have hrinv := reverse_mem_cliffordGroup hinv
  have hC : C' = C' * reverse W' * reverse ((u⁻¹ : (C p)ˣ) : C p) := by
    rw [mul_assoc, ← reverse.map_mul, ← hu, Units.inv_mul, reverse.map_one, mul_one]
  by_cases h0 : C' * reverse W' = 0
  · right; rw [hC, h0, zero_mul]
  · left; rw [hC]; exact mul_mem (mem_group_of_vec hv h0) hrinv

/-! ### The core computation -/

/-- `(X c^* + d^*)(g(U) - g(X))(cU + d) = Δ (U - X)` (compare `[Ahlfors1984, (7.3)]`). -/
theorem diff_identity {a b c d : C p} {Δ : ℝ}
    (h1 : reverse c * a = reverse a * c) (h2 : reverse d * b = reverse b * d)
    (h3 : reverse d * a - reverse b * c = algebraMap ℝ (C p) Δ)
    (h4 : reverse a * d - reverse c * b = algebraMap ℝ (C p) Δ)
    {X Y0 U Y1 : C p} (hX : reverse X = X) (hY0r : reverse Y0 = Y0)
    (hY0 : Y0 * (c * X + d) = a * X + b) (hY1 : Y1 * (c * U + d) = a * U + b) :
    reverse (c * X + d) * (Y1 - Y0) * (c * U + d) = Δ • (U - X) := by
  have hr : reverse (c * X + d) * Y0 = X * reverse a + reverse b := by
    have := congrArg reverse hY0
    simpa [reverse.map_mul, hX, hY0r] using this
  have e1 : reverse (c * X + d) * (Y1 - Y0) * (c * U + d) =
      reverse (c * X + d) * (Y1 * (c * U + d)) - (reverse (c * X + d) * Y0) * (c * U + d) := by
    noncomm_ring
  rw [e1, hY1, hr]
  have e2 : reverse (c * X + d) * (a * U + b) - (X * reverse a + reverse b) * (c * U + d) =
      X * (reverse c * a - reverse a * c) * U - X * (reverse a * d - reverse c * b) +
        (reverse d * a - reverse b * c) * U + (reverse d * b - reverse b * d) := by
    simp only [map_add, reverse.map_mul, hX]; noncomm_ring
  rw [e2, h1, h2, h3, h4, sub_self, sub_self, mul_zero, zero_mul, zero_sub, add_zero,
    ← Algebra.commutes, Algebra.smul_def, mul_sub]
  abel

/-- The core of the proof: for `w = cX + d` invertible and `e f = 1`, if `g` maps the points
`X + t e` (`t` in an infinite set) to Clifford vectors, then `c w^*` and `w f w^*` are Clifford
vectors. -/
theorem core {a b c d : C p} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (h1 : reverse c * a = reverse a * c) (h2 : reverse d * b = reverse b * d)
    (h3 : reverse d * a - reverse b * c = algebraMap ℝ (C p) Δ)
    (h4 : reverse a * d - reverse c * b = algebraMap ℝ (C p) Δ)
    {X Y0 e f : C p} (hX : reverse X = X) (hY0v : Y0 ∈ Vec (Q p))
    (hw : IsUnit (c * X + d)) (hY0 : Y0 * (c * X + d) = a * X + b) (hef : e * f = 1)
    {T : Set ℝ} (hT : T.Infinite)
    (hTY : ∀ t ∈ T, t ≠ 0 ∧ ∃ Y ∈ Vec (Q p),
      Y * (c * (X + t • e) + d) = a * (X + t • e) + b) :
    c * reverse (c * X + d) ∈ Vec (Q p) ∧
      (c * X + d) * f * reverse (c * X + d) ∈ Vec (Q p) := by
  set w := c * X + d with hwdef
  set v := Ring.inverse w
  have hvw : reverse v * reverse w = 1 := by
    rw [← reverse.map_mul, Ring.mul_inverse_cancel _ hw, reverse.map_one]
  have hZ : ∀ t ∈ T, w * f * reverse w + t • (c * reverse w) ∈ Vec (Q p) := by
    intro t ht
    obtain ⟨ht0, Y, hYv, hY⟩ := hTY t ht
    have hid := diff_identity h1 h2 h3 h4 hX (reverse_vec_mem hY0v) hY0 hY
    rw [add_sub_cancel_left] at hid
    have hcU : c * (X + t • e) + d = w + t • (c * e) := by
      rw [hwdef, mul_add, mul_smul_comm]; abel
    have hD : (Y - Y0) * ((c * (X + t • e) + d) * f * reverse w) =
        algebraMap ℝ (C p) (Δ * t) := by
      calc (Y - Y0) * ((c * (X + t • e) + d) * f * reverse w)
          = reverse v * (reverse w * (Y - Y0) * (c * (X + t • e) + d)) * f * reverse w := by
            rw [← mul_assoc (reverse v), ← mul_assoc (reverse v), hvw, one_mul]; noncomm_ring
        _ = algebraMap ℝ (C p) (Δ * t) := by
            rw [hid, smul_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
              mul_assoc (reverse v) e f, hef, mul_one, hvw, Algebra.algebraMap_eq_smul_one]
    have hmem := mem_Vec_of_mul_eq (Submodule.sub_mem _ hYv hY0v) (mul_ne_zero hΔ ht0) hD
    have e3 : (w + t • (c * e)) * f * reverse w = w * f * reverse w + t • (c * reverse w) := by
      rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc c e f, hef, mul_one]
    rw [hcU, e3] at hmem
    exact hmem
  obtain ⟨t1, ht1⟩ := hT.nonempty
  obtain ⟨t2, ht2, ht2'⟩ := (hT.sdiff (Set.toFinite {t1})).nonempty
  have h12 : t1 - t2 ≠ 0 := sub_ne_zero.mpr (fun h => ht2' (by simp [h]))
  have hc : c * reverse w ∈ Vec (Q p) := by
    have := Submodule.sub_mem _ (hZ t1 ht1) (hZ t2 ht2)
    have e : w * f * reverse w + t1 • (c * reverse w) - (w * f * reverse w + t2 • (c * reverse w))
        = (t1 - t2) • (c * reverse w) := by rw [sub_smul]; abel
    rw [e] at this
    have := Submodule.smul_mem _ (t1 - t2)⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ h12, one_smul] at this
  refine ⟨hc, ?_⟩
  have := Submodule.sub_mem _ (hZ t1 ht1) (Submodule.smul_mem _ t1 hc)
  rwa [add_sub_cancel_right] at this

/-! ### Consequences of the Möbius hypothesis -/

theorem inf_of_cofinite {P : ℝ → Prop} {S : Set ℝ} (hS : S.Finite) (h : ∀ t ∉ S, P t) :
    {t | P t}.Infinite :=
  hS.infinite_compl.mono fun t ht => h t ht

theorem vec_of_mem {X : C p} (hX : X ∈ Vec (Q p)) : ∃ x : E p, vec p x = X := by
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff (Q p) X).1 hX
  exact ⟨(r, w), rfl⟩

theorem step_mem_Vec {X : C p} (hX : X ∈ Vec (Q p)) : step p X ∈ Vec (Q (p + 1)) := by
  obtain ⟨x, rfl⟩ := vec_of_mem hX
  rw [step_vec]; exact vec_mem_Vec _

theorem e_mem_Vec : e p ∈ Vec (Q (p + 1)) := clfι_mem_Vec _ _

variable {g : Matrix (Fin 2) (Fin 2) (C p)}

/-- The relations of `lem:inverses`, in the form used below. -/
theorem rels (hg : IsMoebiusMatrix p g) : ∃ Δ : ℝ, Δ ≠ 0 ∧
    reverse (g 1 0) * g 0 0 = reverse (g 0 0) * g 1 0 ∧
    reverse (g 1 1) * g 0 1 = reverse (g 0 1) * g 1 1 ∧
    g 0 0 * reverse (g 0 1) = g 0 1 * reverse (g 0 0) ∧
    g 1 0 * reverse (g 1 1) = g 1 1 * reverse (g 1 0) ∧
    reverse (g 1 1) * g 0 0 - reverse (g 0 1) * g 1 0 = algebraMap ℝ (C p) Δ ∧
    reverse (g 0 0) * g 1 1 - reverse (g 1 0) * g 0 1 = algebraMap ℝ (C p) Δ ∧
    g 0 0 * reverse (g 1 1) - g 0 1 * reverse (g 1 0) = algebraMap ℝ (C p) Δ := by
  obtain ⟨Δ, hΔ, hl, -, h1, h2, h3, h4, h5, h6, -⟩ := inverses_relations hg
  have h7 := congrFun (congrFun hl 1) 1
  simp [cliffordAdj, Matrix.mul_apply, Fin.sum_univ_two] at h7
  refine ⟨Δ, hΔ, h1, h2.symm, h3, h4, h5, ?_, h6⟩
  rw [Algebra.algebraMap_eq_smul_one, ← h7]; abel

theorem provider0 (hg : IsMoebiusMatrix p g) {X : C p} (hX : X ∈ Vec (Q p))
    (hu : IsUnit (g 1 0 * X + g 1 1)) :
    ∃ Y ∈ Vec (Q p), Y * (g 1 0 * X + g 1 1) = g 0 0 * X + g 0 1 := by
  obtain ⟨x, rfl⟩ := vec_of_mem hX
  obtain ⟨G, hG⟩ := hg.homeo 0
  obtain ⟨y, -, hy⟩ := hG x hu
  refine ⟨vec p y, vec_mem_Vec y, ?_⟩
  have hy' : vec p y = (g 0 0 * vec p x + g 0 1) * Ring.inverse (g 1 0 * vec p x + g 1 1) := hy
  rw [hy', mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

theorem provider1 (hg : IsMoebiusMatrix p g) {X : C (p + 1)} (hX : X ∈ Vec (Q (p + 1)))
    (hu : IsUnit (step p (g 1 0) * X + step p (g 1 1))) :
    ∃ Y ∈ Vec (Q (p + 1)), Y * (step p (g 1 0) * X + step p (g 1 1)) =
      step p (g 0 0) * X + step p (g 0 1) := by
  obtain ⟨x, rfl⟩ := vec_of_mem hX
  obtain ⟨G, hG⟩ := hg.homeo 1
  obtain ⟨y, -, hy⟩ := hG x hu
  refine ⟨vec (p + 1) y, vec_mem_Vec y, ?_⟩
  have hy' : vec (p + 1) y = (step p (g 0 0) * vec (p + 1) x + step p (g 0 1)) *
      Ring.inverse (step p (g 1 0) * vec (p + 1) x + step p (g 1 1)) := hy
  rw [hy', mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- For `X ∈ D_n`, `w = cX + d` lies in the Clifford group `C_n^×`, and `c w^* ∈ V_n`. -/
theorem w_mem_group (hg : IsMoebiusMatrix p g) {X : C p} (hX : X ∈ Vec (Q p))
    (hu : IsUnit (g 1 0 * X + g 1 1)) :
    g 1 0 * X + g 1 1 ∈ cliffordGroup (Q p) ∧ g 1 0 * reverse (g 1 0 * X + g 1 1) ∈ Vec (Q p) := by
  obtain ⟨Δ, hΔ, h1, h2, -, -, h5, h7, -⟩ := rels hg
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  set w := c * X + d with hwdef
  obtain ⟨Y0, hY0v, hY0⟩ := provider0 hg hX hu
  -- level `n`: `w v w^* ∈ V_n`
  have hconj : ∀ v ∈ Vec (Q p), v ≠ 0 → w * v * reverse w ∈ Vec (Q p) ∧
      c * reverse w ∈ Vec (Q p) := by
    intro v hv hv0
    obtain ⟨n, -, hn2, hn0⟩ := vec_norm hv
    have hn : n ≠ 0 := fun h => hv0 (hn0 h)
    set e := n⁻¹ • bar (Q p) v
    have he : e ∈ Vec (Q p) := Submodule.smul_mem _ _ (bar_mem_Vec _ hv)
    have hef : e * v = 1 := by
      rw [smul_mul_assoc, hn2, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
    have hT : {t : ℝ | t ≠ 0 ∧ IsUnit (w + t • (c * e))}.Infinite := by
      refine inf_of_cofinite (((Set.finite_singleton 0).union
        (finite_nonunit (z := c * e) hu))) fun t ht => ?_
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at ht
      exact ht
    obtain ⟨hc, hw⟩ := core hΔ h1 h2 h5 h7 (reverse_vec_mem hX) hY0v hu hY0 hef hT
      (fun t ⟨ht0, htu⟩ => by
        refine ⟨ht0, provider0 hg (Submodule.add_mem _ hX (Submodule.smul_mem _ _ he)) ?_⟩
        convert htu using 1; rw [hwdef, mul_add, mul_smul_comm]; abel)
    exact ⟨hw, hc⟩
  -- level `n + 1`: `w w̄ ∈ ℝ`
  have hnrd : IsScalar (Q p) (nrd (Q p) w) := by
    have hrel : ∀ {x y z s : C p} {r : ℝ}, x * y - z * s = algebraMap ℝ (C p) r →
        step p x * step p y - step p z * step p s = algebraMap ℝ (C (p + 1)) r := by
      intro x y z s r h
      rw [← map_mul, ← map_mul, ← map_sub, h, AlgHom.commutes]
    have hrel' : ∀ {x y z s : C p}, x * y = z * s → step p x * step p y = step p z * step p s := by
      intro x y z s h
      rw [← map_mul, ← map_mul, h]
    have k1 := hrel' h1; have k2 := hrel' h2; have k5 := hrel h5; have k7 := hrel h7
    simp only [step_reverse] at k1 k2 k5 k7
    have hX1 := step_mem_Vec hX
    have hw1 : step p c * step p X + step p d = step p w := by rw [hwdef, map_add, map_mul]
    have hu1 : IsUnit (step p c * step p X + step p d) := by rw [hw1]; exact hu.map _
    obtain ⟨Y1, hY1v, hY1⟩ := provider1 hg hX1 hu1
    have hef : e p * (-e p) = 1 := by rw [mul_neg, e_mul_e, neg_neg]
    have hT : {t : ℝ | t ≠ 0 ∧ IsUnit (step p w + t • (step p c * e p))}.Infinite := by
      refine inf_of_cofinite (((Set.finite_singleton 0).union
        (finite_nonunit (z := step p c * e p) (hu.map (step p))))) fun t ht => ?_
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at ht
      exact ht
    obtain ⟨-, hw⟩ := core hΔ k1 k2 k5 k7 (reverse_vec_mem hX1) hY1v hu1 hY1 hef hT
      (fun t ⟨ht0, htu⟩ => by
        refine ⟨ht0, provider1 hg (Submodule.add_mem _ hX1 (Submodule.smul_mem _ _ e_mem_Vec)) ?_⟩
        convert htu using 1; rw [← hw1, mul_add, mul_smul_comm]; abel)
    rw [hw1, ← step_reverse, mul_neg, neg_mul, mul_assoc, e_mul_step, ← mul_assoc, ← map_mul,
      ← bar_apply] at hw
    have hw' := Submodule.neg_mem _ hw
    rw [neg_neg] at hw'
    obtain ⟨y, hy⟩ := vec_of_mem hw'
    exact ⟨_, scalar_of_step_mul_e hy.symm⟩
  have hmon : w ∈ cliffordMonoid (Q p) := by
    refine ⟨hnrd, fun v hv => ?_⟩
    by_cases hv0 : v = 0
    · rw [hv0, mul_zero, zero_mul]; exact Submodule.zero_mem _
    · exact (hconj v hv hv0).1
  exact ⟨⟨hmon, hu⟩, (hconj 1 (Submodule.subset_span (Set.mem_insert _ _)) one_ne_zero).2⟩

/-! ### The entries of `g` -/

theorem T_inf {u1 u2 u3 z1 z2 z3 : C p} (h1 : IsUnit u1) (h2 : IsUnit u2) (h3 : IsUnit u3) :
    {t : ℝ | t ≠ 0 ∧ IsUnit (u1 + t • z1) ∧ IsUnit (u2 + t • z2) ∧
      IsUnit (u3 + t • z3)}.Infinite := by
  refine inf_of_cofinite ((((Set.finite_singleton 0).union (finite_nonunit (z := z1) h1)).union
    (finite_nonunit (z := z2) h2)).union (finite_nonunit (z := z3) h3)) fun t ht => ?_
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at ht
  exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩

theorem isUnit_inv {x : C p} (h : IsUnit x) : IsUnit (Ring.inverse x) :=
  ⟨⟨_, x, Ring.inverse_mul_cancel _ h, Ring.mul_inverse_cancel _ h⟩, rfl⟩

theorem inv_of_ratio {Y A B : C p} (hY : Y ∈ Vec (Q p)) (h : Y * B = A) (hA : IsUnit A)
    (hB : IsUnit B) : ∃ Y' ∈ Vec (Q p), Y' * A = B := by
  have hYu : IsUnit Y := by
    have : Y = A * Ring.inverse B := by rw [← h, mul_assoc, Ring.mul_inverse_cancel _ hB, mul_one]
    rw [this]; exact hA.mul (isUnit_inv hB)
  refine ⟨Ring.inverse Y, inverse_mem_Vec hY hYu, ?_⟩
  rw [← h, ← mul_assoc, Ring.inverse_mul_cancel _ hYu, one_mul]

theorem flip_mul {x y U V : C p} (hVU : V * U = 1) : (x * V + y) * U = y * U + x := by
  rw [add_mul, mul_assoc, hVU, mul_one, add_comm]

/-- A point `X ∈ V_n`, `X ≠ 0`, with `cX + d` and `aX + b` invertible. -/
theorem base_point (hg : IsMoebiusMatrix p g) : ∃ X ∈ Vec (Q p), IsUnit X ∧
    IsUnit (g 1 0 * X + g 1 1) ∧ IsUnit (g 0 0 * X + g 0 1) := by
  obtain ⟨Δ, hΔ, -, -, -, -, h5, -, -⟩ := rels hg
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  obtain ⟨x0, hx0⟩ := hg.nonempty
  have hu0 : IsUnit (c * vec p x0 + d) := hx0
  have hX0 := vec_mem_Vec x0
  have hone : (1 : C p) ∈ Vec (Q p) := Submodule.subset_span (Set.mem_insert _ _)
  have hline : ∀ (x y X : C p) (t : ℝ), x * (X + t • 1) + y = (x * X + y) + t • x := by
    intro x y X t; rw [mul_add, mul_smul_comm, mul_one]; abel
  obtain ⟨X1, hX1, hc1, ha1⟩ : ∃ X ∈ Vec (Q p), IsUnit (c * X + d) ∧ IsUnit (a * X + b) := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ X ∈ Vec (Q p), IsUnit (c * X + d) → a * X + b = 0 := by
      intro X hX hu
      obtain ⟨Y, hYv, hY⟩ := provider0 hg hX hu
      by_cases hY0 : Y = 0
      · rw [← hY, hY0, zero_mul]
      · exact absurd ((isUnit_of_vec hYv hY0).mul hu) (by rw [hY]; exact hcon X hX hu)
    obtain ⟨t1, ht1, ht1'⟩ := (T_inf (z1 := c) (z2 := c) (z3 := c) hu0 hu0 hu0).nonempty
    obtain ⟨t2, ⟨ht2, ht2'⟩, ht12⟩ :=
      ((T_inf (z1 := c) (z2 := c) (z3 := c) hu0 hu0 hu0).sdiff (Set.toFinite {t1})).nonempty
    have hne : t1 - t2 ≠ 0 := sub_ne_zero.mpr fun h => ht12 (by simp [h])
    have e1 := hzero _ (Submodule.add_mem _ hX0 (Submodule.smul_mem _ t1 hone))
      (by rw [hline]; exact ht1'.1)
    have e2 := hzero _ (Submodule.add_mem _ hX0 (Submodule.smul_mem _ t2 hone))
      (by rw [hline]; exact ht2'.1)
    rw [hline] at e1 e2
    have ha : a = 0 := by
      have : (t1 - t2) • a = 0 := by
        rw [sub_smul, ← sub_eq_zero.mpr (e1.trans e2.symm)]; abel
      exact (smul_eq_zero.mp this).resolve_left hne
    have hb : b = 0 := by simpa [ha] using e1
    rw [ha, hb, mul_zero, map_zero, zero_mul, sub_zero] at h5
    exact hΔ (algebraMap_C_injective (by rw [← h5, map_zero]))
  have hS3 : {t : ℝ | X1 + t • (1 : C p) = 0}.Finite := by
    refine Set.Subsingleton.finite fun t ht s hs => ?_
    simp only [Set.mem_ofPred_eq] at ht hs
    have : (t - s) • (1 : C p) = 0 := by rw [sub_smul, ← sub_eq_zero.mpr (ht.trans hs.symm)]; abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right one_ne_zero)
  obtain ⟨t, ht, ht3⟩ := ((T_inf (z1 := c) (z2 := a) (z3 := c) hc1 ha1 hc1).sdiff hS3).nonempty
  have hXs : X1 + t • 1 ∈ Vec (Q p) := Submodule.add_mem _ hX1 (Submodule.smul_mem _ t hone)
  refine ⟨X1 + t • 1, hXs, isUnit_of_vec hXs ht3, ?_, ?_⟩
  · rw [hline]; exact ht.2.1
  · rw [hline]; exact ht.2.2.1

/-- Every entry of `g` is `0` or lies in the Clifford group `C_n^×`. -/
theorem entries (hg : IsMoebiusMatrix p g) :
    ∀ i j, g i j ∈ cliffordGroup (Q p) ∨ g i j = 0 := by
  obtain ⟨Δ, hΔ, h1, h2, -, -, h5, h7, -⟩ := rels hg
  obtain ⟨Xs, hXs, hXsu, hcu, hau⟩ := base_point hg
  set a := g 0 0 with ha; set b := g 0 1 with hb; set c := g 1 0 with hc; set d := g 1 1 with hd
  have hone : (1 : C p) ∈ Vec (Q p) := Submodule.subset_span (Set.mem_insert _ _)
  have hline : ∀ (x y X : C p) (t : ℝ), x * (X + t • 1) + y = (x * X + y) + t • x := by
    intro x y X t; rw [mul_add, mul_smul_comm, mul_one]; abel
  have hΔ' : -Δ ≠ 0 := neg_ne_zero.mpr hΔ
  have r5 : reverse b * c - reverse d * a = algebraMap ℝ (C p) (-Δ) := by
    rw [map_neg, ← h5]; abel
  have r7 : reverse c * b - reverse a * d = algebraMap ℝ (C p) (-Δ) := by
    rw [map_neg, ← h7]; abel
  obtain ⟨hwG, hcw⟩ := w_mem_group hg hXs hcu
  obtain ⟨Y0, hY0v, hY0⟩ := provider0 hg hXs hcu
  have hY0ne : Y0 ≠ 0 := by
    rintro rfl; rw [zero_mul] at hY0; exact not_isUnit_zero (hY0 ▸ hau)
  have huG : a * Xs + b ∈ cliffordGroup (Q p) := by
    rw [← hY0]; exact mul_mem (mem_group_of_vec hY0v hY0ne) hwG
  -- the inverse point `Xi = Xs^{-1}`
  set Xi := Ring.inverse Xs
  have hXi : Xi ∈ Vec (Q p) := inverse_mem_Vec hXs hXsu
  have hXiu : IsUnit Xi := isUnit_inv hXsu
  have hXiG : Xi ∈ cliffordGroup (Q p) := mem_group_of_vec hXi hXiu.ne_zero
  have hsi : Xs * Xi = 1 := Ring.mul_inverse_cancel _ hXsu
  have hdG : d * Xi + c ∈ cliffordGroup (Q p) := by
    rw [← flip_mul hsi]; exact mul_mem hwG hXiG
  have hbG : b * Xi + a ∈ cliffordGroup (Q p) := by
    rw [← flip_mul hsi]; exact mul_mem huG hXiG
  -- points of the line `Xi + t` and their inverses
  have hinvpt : ∀ U ∈ Vec (Q p), IsUnit U → IsUnit (d * U + c) →
      ∃ V ∈ Vec (Q p), V * U = 1 ∧ U * V = 1 ∧ IsUnit (c * V + d) := by
    intro U hU hUu hdu
    refine ⟨Ring.inverse U, inverse_mem_Vec hU hUu, Ring.inverse_mul_cancel _ hUu,
      Ring.mul_inverse_cancel _ hUu, ?_⟩
    have : c * Ring.inverse U + d = (d * U + c) * Ring.inverse U := by
      rw [← flip_mul (Ring.mul_inverse_cancel _ hUu)]
    rw [this]; exact hdu.mul (isUnit_inv hUu)
  intro i j
  fin_cases i <;> fin_cases j
  · -- `a`
    change a ∈ _ ∨ a = 0
    obtain ⟨Y0', hY0'v, hY0'⟩ := inv_of_ratio hY0v hY0 hau hcu
    refine entry_of huG (core hΔ' h1.symm h2.symm r5 r7 (reverse_vec_mem hXs) hY0'v hau hY0'
      (mul_one 1) (T_inf (z1 := a) (z2 := c) (z3 := c) hau hcu hcu) ?_).1
    rintro t ⟨ht0, hta, htc, -⟩
    refine ⟨ht0, ?_⟩
    have hU : Xs + t • 1 ∈ Vec (Q p) := Submodule.add_mem _ hXs (Submodule.smul_mem _ t hone)
    rw [← hline] at hta htc
    obtain ⟨Y, hYv, hY⟩ := provider0 hg hU htc
    exact inv_of_ratio hYv hY hta htc
  · -- `b`
    change b ∈ _ ∨ b = 0
    obtain ⟨Y0', hY0'v, hY0'⟩ := inv_of_ratio hY0v hY0 hau hcu
    have hY0'' : Y0' * (b * Xi + a) = d * Xi + c := by
      rw [← flip_mul hsi, ← flip_mul hsi, ← mul_assoc, hY0']
    refine entry_of hbG (core hΔ (h2.symm) h1.symm h7 h5 (reverse_vec_mem hXi) hY0'v hbG.2
      hY0'' (mul_one 1) (T_inf (z1 := 1) (z2 := d) (z3 := b) hXiu hdG.2 hbG.2) ?_).1
    rintro t ⟨ht0, htu, htd, htb⟩
    refine ⟨ht0, ?_⟩
    have hU : Xi + t • 1 ∈ Vec (Q p) := Submodule.add_mem _ hXi (Submodule.smul_mem _ t hone)
    rw [← hline] at htd htb
    obtain ⟨V, hV, hVU, hUV, hcV⟩ := hinvpt _ hU htu htd
    obtain ⟨Y, hYv, hY⟩ := provider0 hg hV hcV
    have haV : IsUnit (a * V + b) := by
      rw [show a * V + b = (b * (Xi + t • 1) + a) * V by
        rw [← flip_mul hVU, mul_assoc, hUV, mul_one]]
      exact htb.mul (isUnit_of_vec hV (fun h => by rw [h, zero_mul] at hVU; exact zero_ne_one hVU))
    obtain ⟨Y', hY'v, hY'⟩ := inv_of_ratio hYv hY haV hcV
    refine ⟨Y', hY'v, ?_⟩
    rw [← flip_mul hVU, ← flip_mul hVU, ← mul_assoc, hY']
  · -- `c`
    exact entry_of hwG hcw
  · -- `d`
    change d ∈ _ ∨ d = 0
    have hY0'' : Y0 * (d * Xi + c) = b * Xi + a := by
      rw [← flip_mul hsi, ← flip_mul hsi, ← mul_assoc, hY0]
    refine entry_of hdG (core hΔ' h2 h1 r7 r5 (reverse_vec_mem hXi) hY0v hdG.2
      hY0'' (mul_one 1) (T_inf (z1 := 1) (z2 := d) (z3 := d) hXiu hdG.2 hdG.2) ?_).1
    rintro t ⟨ht0, htu, htd, -⟩
    refine ⟨ht0, ?_⟩
    have hU : Xi + t • 1 ∈ Vec (Q p) := Submodule.add_mem _ hXi (Submodule.smul_mem _ t hone)
    rw [← hline] at htd
    obtain ⟨V, hV, hVU, -, hcV⟩ := hinvpt _ hU htu htd
    obtain ⟨Y, hYv, hY⟩ := provider0 hg hV hcV
    refine ⟨Y, hYv, ?_⟩
    rw [← flip_mul hVU, ← flip_mul hVU, ← mul_assoc, hY]

/-! ### `g ∈ GL₂(C_n)` -/

theorem quad_mem {S : Submodule ℝ (C p)} {A0 A1 A2 : C p}
    (h : {t : ℝ | A0 + t • A1 + (t ^ 2) • A2 ∈ S}.Infinite) : A0 ∈ S ∧ A1 ∈ S ∧ A2 ∈ S := by
  obtain ⟨t1, ht1⟩ := h.nonempty
  obtain ⟨t2, ht2, ht2'⟩ := (h.sdiff (Set.toFinite {t1})).nonempty
  obtain ⟨t3, ht3, ht3'⟩ := (h.sdiff (Set.toFinite {t1, t2})).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at ht2' ht3'
  have k : ∀ t ∈ {t : ℝ | A0 + t • A1 + (t ^ 2) • A2 ∈ S},
      S.mkQ A0 + t • S.mkQ A1 + (t ^ 2) • S.mkQ A2 = 0 := by
    intro t ht
    rw [← map_smul, ← map_smul, ← map_add, ← map_add, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ht
  obtain ⟨e0, e1, e2⟩ := quad_zero (Ne.symm ht2') (Ne.symm ht3'.1) (Ne.symm ht3'.2)
    (k t1 ht1) (k t2 ht2) (k t3 ht3)
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

theorem prod_line (P0 P1 R0 R1 : C p) (t : ℝ) :
    (P0 + t • P1) * bar (Q p) (R0 + t • R1) = P0 * bar (Q p) R0 +
      t • (P0 * bar (Q p) R1 + P1 * bar (Q p) R0) + (t ^ 2) • (P1 * bar (Q p) R1) := by
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, pow_two]
  abel

theorem prod_line_mem {S : Submodule ℝ (C p)} {P0 P1 R0 R1 : C p}
    (h : {t : ℝ | (P0 + t • P1) * bar (Q p) (R0 + t • R1) ∈ S}.Infinite) :
    P0 * bar (Q p) R0 ∈ S ∧ P0 * bar (Q p) R1 + P1 * bar (Q p) R0 ∈ S ∧
      P1 * bar (Q p) R1 ∈ S :=
  quad_mem (by simpa only [prod_line] using h)

theorem prod_line_all {S : Submodule ℝ (C p)} {P0 P1 R0 R1 : C p}
    (h : {t : ℝ | (P0 + t • P1) * bar (Q p) (R0 + t • R1) ∈ S}.Infinite) (t : ℝ) :
    (P0 + t • P1) * bar (Q p) (R0 + t • R1) ∈ S := by
  obtain ⟨k0, k1, k2⟩ := prod_line_mem h
  rw [prod_line]
  exact add_mem (add_mem k0 (Submodule.smul_mem _ _ k1)) (Submodule.smul_mem _ _ k2)

/-- Extension from a cofinite subset of a line, and reading off coefficients along `t Z`. -/
theorem extend_and_read {S : Submodule ℝ (C p)} {x y u v c d X0 : C p}
    (hX0 : X0 ∈ Vec (Q p)) (hu0 : IsUnit (c * X0 + d))
    (hD : ∀ X ∈ Vec (Q p), IsUnit (c * X + d) → (x * X + y) * bar (Q p) (u * X + v) ∈ S) :
    ∀ Z ∈ Vec (Q p), y * bar (Q p) v ∈ S ∧
      y * bar (Q p) (u * Z) + x * Z * bar (Q p) v ∈ S ∧ x * Z * bar (Q p) (u * Z) ∈ S := by
  have hall : ∀ X ∈ Vec (Q p), (x * X + y) * bar (Q p) (u * X + v) ∈ S := by
    intro X hX
    set E := X - X0
    have hline : ∀ (s r : C p) (t : ℝ), s * (X0 + t • E) + r = (s * X0 + r) + t • (s * E) := by
      intro s r t; rw [mul_add, mul_smul_comm]; abel
    have hinf : {t : ℝ | (x * X0 + y + t • (x * E)) * bar (Q p) (u * X0 + v + t • (u * E)) ∈
        S}.Infinite := by
      refine (inf_of_cofinite (finite_nonunit (z := c * E) hu0) (P := fun t =>
        IsUnit (c * X0 + d + t • (c * E))) fun t ht => by simpa using ht).mono ?_
      intro t ht
      have hU : X0 + t • E ∈ Vec (Q p) :=
        add_mem hX0 (Submodule.smul_mem _ _ (sub_mem hX hX0))
      have := hD _ hU (by rw [hline]; exact ht)
      rwa [hline, hline] at this
    have hXeq : X = X0 + (1 : ℝ) • E := by simp [E]
    rw [hXeq, hline, hline]
    exact prod_line_all hinf 1
  intro Z hZ
  have hinf : {t : ℝ | (y + t • (x * Z)) * bar (Q p) (v + t • (u * Z)) ∈ S}.Infinite := by
    refine Set.infinite_univ.mono fun t _ => ?_
    have := hall (t • Z) (Submodule.smul_mem _ _ hZ)
    rw [mul_smul_comm, mul_smul_comm, add_comm _ y, add_comm _ v] at this
    exact this
  obtain ⟨k0, k1, k2⟩ := prod_line_mem hinf
  exact ⟨k0, k1, k2⟩

/-- `g ∈ GL₂(C_n)`. -/
theorem mem_GL2 (hg : IsMoebiusMatrix p g) : g ∈ glgGL2 (Q p) := by
  obtain ⟨Δ, hΔ, -, -, h3, h4, -, -, h6⟩ := rels hg
  obtain ⟨x0, hx0⟩ := hg.nonempty
  have hu0 : IsUnit (g 1 0 * vec p x0 + g 1 1) := hx0
  have hX0 : vec p x0 ∈ Vec (Q p) := vec_mem_Vec (p := p) x0
  set a := g 0 0 with ha; set b := g 0 1 with hb; set c := g 1 0 with hc; set d := g 1 1 with hd
  have hD : ∀ X ∈ Vec (Q p), IsUnit (c * X + d) →
      (a * X + b) * bar (Q p) (a * X + b) ∈ (1 : Submodule ℝ (C p)) ∧
      (c * X + d) * bar (Q p) (c * X + d) ∈ (1 : Submodule ℝ (C p)) ∧
      (a * X + b) * bar (Q p) (c * X + d) ∈ Vec (Q p) := by
    intro X hX hu
    obtain ⟨Y, hYv, hY⟩ := provider0 hg hX hu
    obtain ⟨⟨⟨r, hr⟩, -⟩, -⟩ := (w_mem_group hg hX hu).1
    obtain ⟨n, hn, -, -⟩ := vec_norm hYv
    have hr' : (c * X + d) * bar (Q p) (c * X + d) = algebraMap ℝ (C p) r := hr
    have hY' : Y * (c * X + d) = a * X + b := hY
    set w := c * X + d
    have k1 : (Y * w) * bar (Q p) (Y * w) = algebraMap ℝ (C p) (r * n) := by
      rw [bar_mul (Q p), show Y * w * (bar (Q p) w * bar (Q p) Y) =
        Y * (w * bar (Q p) w) * bar (Q p) Y by simp only [mul_assoc], hr', ← Algebra.commutes,
        mul_assoc, hn, ← map_mul, mul_comm]
    have k3 : (Y * w) * bar (Q p) w = r • Y := by
      rw [mul_assoc, hr', ← Algebra.commutes, ← Algebra.smul_def]
    rw [← hY', k1, k3]
    exact ⟨Submodule.mem_one.mpr ⟨_, rfl⟩, Submodule.mem_one.mpr ⟨r, hr'.symm⟩,
      Submodule.smul_mem _ _ hYv⟩
  have Fuu := extend_and_read hX0 hu0 fun X hX hu => (hD X hX hu).1
  have Fww := extend_and_read hX0 hu0 fun X hX hu => (hD X hX hu).2.1
  have Fuw := extend_and_read hX0 hu0 fun X hX hu => (hD X hX hu).2.2
  have hone : (1 : C p) ∈ Vec (Q p) := Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨n2, -, n1⟩ := Fuu 1 hone
  obtain ⟨n4, -, n3⟩ := Fww 1 hone
  obtain ⟨v2, -, v1⟩ := Fuw 1 hone
  simp only [mul_one] at n1 n3 v1
  refine ⟨⟨Units.mk0 Δ hΔ, by simpa [pseudodet] using h6⟩, ⟨h3, h4⟩, ⟨n1, n2, n3, n4⟩,
    ⟨v1, v2⟩, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · have := (Fuu x hx).2.1
    rw [bar_mul (Q p), add_comm] at this
    simpa only [mul_assoc] using this
  · have := (Fww x hx).2.1
    rw [bar_mul (Q p), add_comm] at this
    simpa only [mul_assoc] using this
  · have := (Fuw x hx).2.1
    rw [bar_mul (Q p), add_comm] at this
    simpa only [mul_assoc] using this

/-! ### `thm:gm-to-gl2` -/

/-- **`thm:gm-to-gl2`** (auto tex `cliff-revised-revision-01-auto.tex`, label `thm:gm-to-gl2`,
line 3906): if `g = (a b; c d) ∈ M₂(C_n)` is as in `def:moebius`, then `g ∈ GL₂(C_n)`, and each
of `a, b, c, d` is `0` or lies in the Clifford group `C_n^×`.

Conventions (as in `CliffAuto/Mobius/Inverses.lean` and `AffineMoebius.lean`): `C_n` is
`C p = Clf (Q p)` with `p = n - 1`; "as in `def:moebius`" is `IsMoebiusMatrix p g`, the weakest
reading spelled out in the tex before `lem:inverses`; `GL₂(C_n)` is `glgGL2 (Q p)` (`def:gl2`,
six conditions); `C_n^×` is `cliffordGroup (Q p)` (invertible elements of the Clifford monoid,
`defn:CliffordGroup`).

Divergences: none in the statement. The proof is not the printed one (see the module
docstring): it uses only `m = n` and `m = n + 1` and only the formula of `g_m` on `D_m`, not
continuity or bijectivity of `g_m`; and the "in particular" clause is proved directly instead
of through `eqn:simple-defn`. -/
theorem gm_to_gl2 {g : Matrix (Fin 2) (Fin 2) (C p)} (hg : IsMoebiusMatrix p g) :
    g ∈ glgGL2 (Q p) ∧ ∀ i j, g i j ∈ cliffordGroup (Q p) ∨ g i j = 0 :=
  ⟨mem_GL2 hg, entries hg⟩

end
end CliffAuto.Mobius.GMtoGL2
