import Mathlib
import CliffAuto.Clifford.McInroy
import CliffAuto.Orders.ClosedUnderConj
import CliffAuto.Representability.SpinSequence
import CliffAuto.Algorithms.Third

/-!
# `thm:arithmeticity`: `PSL_2(𝒪)` is an arithmetic subgroup of `O_Q(ℝ)°`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Definition
`D:arithmetic` (line 4483), Remark `rem:arithmetic-iso-invariant` (line 4499), Theorem
`thm:arithmeticity` (line 4512) and its proof (route R1: commensurability of `SL_2(𝒪)` with
`SL_2(Λ)` by a congruence kernel, commensurability of `ψ(SL_2(Λ))` with `SO_Q(ℤ)` by the cited
[Morris 2015], and the index-`2` statement of "We can say more").

Main declarations:
* `IsArithmetic` (`D:arithmetic`), `ClosedSubgroupScheme`, `IsArithmetic.map_equiv`
  (`rem:arithmetic-iso-invariant`);
* `SOQ`, `soPts`, `qequiv_iff_preserves` (the closed `ℤ`-subgroup scheme `SO_Q ⊂ SL_{n+2}`),
  `bigU`, `bigU_quad` (`Q = x² - yz + q`), `OQc` (`O_Q(ℝ)°`), `soQ_int_arithmetic`;
* `unitsIn`, `congKer`, `congKer_finiteIndex`, `unitsIn_commensurable` (congruence kernels),
  `sl2Of`, `mem_sl2Of_iff`, `Lam`, `sl2_commensurable` (`SL_2(𝒪)` vs `SL_2(Λ)`);
* `sl2_index_two_in_gl2`, `psl2_index_two` (`PSL_2(Λ)` has index `2` in
  `GL_2(Λ)/{±1} ≅ GSpin_Q(ℤ)/{±1}`);
* `thm_arithmeticity` (the theorem, conditional on two explicit hypotheses).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent) on 2026-11-10, working for Taylor Dupuy. All Lean
statements and proofs in this file are AI-generated. The proofs are checked by the Lean kernel;
the fidelity of each statement to the manuscript has NOT been reviewed by a human.
Responsibility for the mathematics stays with the human authors.
-/

namespace CliffAuto.Arithmeticity

open Matrix

/-! ### `D:arithmetic` -/

/-- Image of a subgroup under a continuous isomorphism. -/
abbrev cmap {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
    (e : H ≃ₜ* H') (Γ : Subgroup H) : Subgroup H' :=
  Γ.map e.toMulEquiv.toMonoidHom

/-- A closed `ℤ`-subgroup scheme `G ⊂ SL_k` (clause (1) of `D:arithmetic`), given by a set of
equations `eqns ⊂ ℤ[X_{ij}]` (with `det X = 1` added): `G(R)` is the common zero set in `SL_k(R)`,
and it is required to be a subgroup for every commutative ring `R`. By Yoneda this is the same as
a closed subscheme of `SL_k` that is a subgroup scheme. -/
structure ClosedSubgroupScheme (k : ℕ) where
  eqns : Set (MvPolynomial (Fin k × Fin k) ℤ)
  pts : ∀ (R : Type) [CommRing R], Subgroup (Matrix (Fin k) (Fin k) R)ˣ
  mem_pts : ∀ (R : Type) [CommRing R] (g : (Matrix (Fin k) (Fin k) R)ˣ), g ∈ pts R ↔
    ((g : Matrix (Fin k) (Fin k) R).det = 1 ∧
      ∀ f ∈ eqns, MvPolynomial.eval₂ (Int.castRingHom R)
        (fun ij => (g : Matrix (Fin k) (Fin k) R) ij.1 ij.2) f = 0)

namespace ClosedSubgroupScheme

variable {k : ℕ} (G : ClosedSubgroupScheme k)

/-- `GL_k(ℤ) → GL_k(ℝ)`. -/
noncomputable abbrev castGL : (Matrix (Fin k) (Fin k) ℤ)ˣ →* (Matrix (Fin k) (Fin k) ℝ)ˣ :=
  Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom

/-- `G(ℤ)` as a subgroup of `G(ℝ)`. -/
noncomputable def intPoints : Subgroup (G.pts ℝ) :=
  ((G.pts ℤ).map castGL).comap (G.pts ℝ).subtype

end ClosedSubgroupScheme

/-- `D:arithmetic` (line 4483): `(Γ, H)` is an arithmetic pair, as the least predicate closed
under the four clauses
1. `base`: `H ≅ G(ℝ)` for a closed `ℤ`-subgroup scheme `G ⊂ SL_k`, with `Γ ↦ G(ℤ)`;
2. `comm`: `Γ` is commensurable with `Γ'` for an arithmetic pair `(Γ', H)`;
3. `comp`: `(Γ, H) ≅ (Γ' ∩ H'⁰, H'⁰)` for an arithmetic pair `(Γ', H')`;
4. `quot`: `(Γ, H) ≅ (Γ'/(Γ' ∩ K'), H'/K')` for an arithmetic pair `(Γ', H')` and a compact normal
   subgroup `K'` (`Γ'/(Γ' ∩ K')` is the image of `Γ'` in `H'/K'`).
The definition reads "one of the following holds" with clauses (2)–(4) referring back to arithmetic
pairs; the inductive reading is the one used by `rem:arithmetic-iso-invariant` ("by induction on
the number of clauses used").

Divergences: (a) `H` is any topological group in `Type` (not required to be a semisimple Lie
group) and "isomorphism of Lie groups" is read as an isomorphism of topological groups
(`ContinuousMulEquiv`); for Lie groups these agree, since continuous homomorphisms of Lie groups
are smooth. (b) `G(ℝ)` carries the subspace topology of `GL_k(ℝ)`. -/
inductive IsArithmetic : (H : Type) → [Group H] → [TopologicalSpace H] →
    [IsTopologicalGroup H] → Subgroup H → Prop
  | base {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Γ : Subgroup H)
      {k : ℕ} (G : ClosedSubgroupScheme k) (e : H ≃ₜ* G.pts ℝ)
      (he : cmap e Γ = G.intPoints) : IsArithmetic H Γ
  | comm {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Γ Γ' : Subgroup H)
      (h' : IsArithmetic H Γ') (hc : Γ.Commensurable Γ') : IsArithmetic H Γ
  | comp {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] (Γ : Subgroup H)
      (Γ' : Subgroup H') (h' : IsArithmetic H' Γ')
      (e : H ≃ₜ* Subgroup.connectedComponentOfOne H')
      (he : cmap e Γ = Γ'.comap (Subgroup.connectedComponentOfOne H').subtype) :
      IsArithmetic H Γ
  | quot {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] (Γ : Subgroup H)
      (Γ' : Subgroup H') (h' : IsArithmetic H' Γ') (K : Subgroup H') [K.Normal]
      (hK : IsCompact (K : Set H')) (e : H ≃ₜ* H' ⧸ K)
      (he : cmap e Γ = Γ'.map (QuotientGroup.mk' K)) : IsArithmetic H Γ

theorem cmap_symm_trans {H H' H'' : Type} [Group H] [Group H'] [Group H''] [TopologicalSpace H]
    [TopologicalSpace H'] [TopologicalSpace H''] (α : H ≃ₜ* H'') (e : H ≃ₜ* H')
    (Γ : Subgroup H) : cmap (α.symm.trans e) (cmap α Γ) = cmap e Γ := by
  rw [cmap, cmap, cmap, Subgroup.map_map]
  congr 1
  ext x
  exact congrArg e (α.symm_apply_apply x)

/-- `rem:arithmetic-iso-invariant` (line 4499): "If `(Γ,H)` is an arithmetic pair and
`α : H → H'` is an isomorphism of Lie groups, then `(α(Γ),H')` is an arithmetic pair." Proved by
induction on `IsArithmetic`, composing the isomorphism of each clause with `α⁻¹`, as in the
remark. Divergence: topological instead of Lie isomorphisms (see `IsArithmetic`). -/
theorem IsArithmetic.map_equiv {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Γ : Subgroup H} (h : IsArithmetic H Γ) {H'' : Type} [Group H''] [TopologicalSpace H'']
    [IsTopologicalGroup H''] (α : H ≃ₜ* H'') : IsArithmetic H'' (cmap α Γ) := by
  induction h generalizing H'' with
  | base Γ G e he => exact .base _ G (α.symm.trans e) (by rw [cmap_symm_trans, he])
  | comm Γ Γ' h' hc ih => exact .comm _ _ (ih α) (hc.map _)
  | comp Γ Γ' h' e he ih => exact .comp _ Γ' h' (α.symm.trans e) (by rw [cmap_symm_trans, he])
  | quot Γ Γ' h' K hK e he ih =>
      exact .quot _ Γ' h' K hK (α.symm.trans e) (by rw [cmap_symm_trans, he])

/-! ### The group scheme `SO_Q ⊂ SL_k` -/

section QForm

variable {R : Type*} [CommRing R] {k : ℕ}

/-- `A ~ B`: `x ↦ xᵀ A x` and `x ↦ xᵀ B x` are the same quadratic form. -/
def QEquiv (A B : Matrix (Fin k) (Fin k) R) : Prop := A + Aᵀ = B + Bᵀ ∧ ∀ a, A a a = B a a

theorem QEquiv.refl (A : Matrix (Fin k) (Fin k) R) : QEquiv A A := ⟨rfl, fun _ => rfl⟩

theorem QEquiv.symm {A B : Matrix (Fin k) (Fin k) R} (h : QEquiv A B) : QEquiv B A :=
  ⟨h.1.symm, fun a => (h.2 a).symm⟩

theorem QEquiv.trans {A B C : Matrix (Fin k) (Fin k) R} (h : QEquiv A B) (h' : QEquiv B C) :
    QEquiv A C := ⟨h.1.trans h'.1, fun a => (h.2 a).trans (h'.2 a)⟩

/-- An alternating matrix has vanishing quadratic form. -/
theorem quad_eq_zero_of_alt (C : Matrix (Fin k) (Fin k) R) (hs : C + Cᵀ = 0)
    (hd : ∀ a, C a a = 0) (x : Fin k → R) : x ⬝ᵥ C *ᵥ x = 0 := by
  let D : Matrix (Fin k) (Fin k) R := Matrix.of fun i j => if i < j then C i j else 0
  have hC : C = D - Dᵀ := by
    ext i j
    have hij := congrFun (congrFun hs i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
    simp only [D, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hd]
    · simp [h, not_lt.2 h.le]
      linear_combination hij
  rw [hC, Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec x Dᵀ,
    Matrix.vecMul_transpose, dotProduct_comm, sub_self]

theorem QEquiv.quad_eq {A B : Matrix (Fin k) (Fin k) R} (h : QEquiv A B) (x : Fin k → R) :
    x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x := by
  have := quad_eq_zero_of_alt (A - B) (by
      rw [Matrix.transpose_sub, sub_add_sub_comm, h.1, sub_self])
    (fun a => by rw [Matrix.sub_apply, h.2 a, sub_self]) x
  rwa [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero] at this

theorem diag_congr (A g : Matrix (Fin k) (Fin k) R) (a : Fin k) :
    (gᵀ * A * g) a a = (fun i => g i a) ⬝ᵥ A *ᵥ (fun i => g i a) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem QEquiv.congr {A B : Matrix (Fin k) (Fin k) R} (h : QEquiv A B)
    (g : Matrix (Fin k) (Fin k) R) : QEquiv (gᵀ * A * g) (gᵀ * B * g) := by
  refine ⟨?_, fun a => by rw [diag_congr, diag_congr, h.quad_eq]⟩
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, h.1]

theorem bilin_single (A : Matrix (Fin k) (Fin k) R) (i j : Fin k) :
    Pi.single i 1 ⬝ᵥ A *ᵥ Pi.single j 1 = A i j := by
  rw [single_one_dotProduct, Matrix.mulVec_single_one]
  rfl

theorem quad_single (A : Matrix (Fin k) (Fin k) R) (i : Fin k) :
    Pi.single i 1 ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := bilin_single A i i

theorem quad_add (A : Matrix (Fin k) (Fin k) R) (x y : Fin k → R) :
    (x + y) ⬝ᵥ A *ᵥ (x + y) = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y + (x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  ring

/-- `g` preserves `x ↦ xᵀ U x` on all of `R^k` iff `gᵀ U g ~ U`. -/
theorem qequiv_iff_preserves (U g : Matrix (Fin k) (Fin k) R) :
    QEquiv (gᵀ * U * g) U ↔ ∀ x : Fin k → R, (g *ᵥ x) ⬝ᵥ U *ᵥ (g *ᵥ x) = x ⬝ᵥ U *ᵥ x := by
  have key : ∀ x : Fin k → R, (g *ᵥ x) ⬝ᵥ U *ᵥ (g *ᵥ x) = x ⬝ᵥ (gᵀ * U * g) *ᵥ x := by
    intro x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x gᵀ,
      Matrix.vecMul_transpose]
  simp only [key]
  refine ⟨fun h x => h.quad_eq x, fun h => ⟨?_, fun a => ?_⟩⟩
  · ext i j
    have hij := h (Pi.single i 1 + Pi.single j 1)
    have hi := h (Pi.single i 1)
    have hj := h (Pi.single j 1)
    rw [quad_single, quad_single] at hi hj
    rw [quad_add, quad_add, quad_single, quad_single, quad_single, quad_single,
      bilin_single, bilin_single, bilin_single, bilin_single] at hij
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    linear_combination hij - hi - hj
  · have := h (Pi.single a 1)
    rwa [quad_single, quad_single] at this

end QForm

section SO

variable {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ)

/-- `SO_Q(R) = {g ∈ SL_k(R) : Q_R(g x) = Q_R(x)}` for `Q(x) = xᵀ U x`
(`qequiv_iff_preserves`). -/
def soPts (R : Type) [CommRing R] : Subgroup (Matrix (Fin k) (Fin k) R)ˣ where
  carrier := {g | g.val.det = 1 ∧ QEquiv (g.valᵀ * U.map (Int.cast : ℤ → R) * g.val) (U.map Int.cast)}
  one_mem' := ⟨by simp, by simpa using QEquiv.refl _⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg⟩ ⟨hh1, hh⟩
    refine ⟨by rw [Units.val_mul, Matrix.det_mul, hg1, hh1, one_mul], ?_⟩
    have := (hg.congr h.val).trans hh
    rw [Units.val_mul, Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using this
  inv_mem' := by
    rintro g ⟨hg1, hg⟩
    have hgi : g.val * g⁻¹.val = 1 := Units.mul_inv g
    refine ⟨?_, ?_⟩
    · have := congrArg Matrix.det hgi
      rw [Matrix.det_mul, hg1, one_mul, Matrix.det_one] at this
      exact this
    · have := hg.symm.congr g⁻¹.val
      refine QEquiv.trans this ?_
      have e : g⁻¹.valᵀ * (g.valᵀ * U.map (Int.cast : ℤ → R) * g.val) * g⁻¹.val =
          (g.val * g⁻¹.val)ᵀ * U.map (Int.cast : ℤ → R) * (g.val * g⁻¹.val) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [e, hgi]
      simpa using QEquiv.refl _

/-- The matrix of variables `X = (X_{ij})`. -/
noncomputable def varMat : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) ℤ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- `Xᵀ U X`. -/
noncomputable def polyT : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) ℤ) :=
  (varMat (k := k))ᵀ * U.map MvPolynomial.C * varMat

/-- `T + Tᵀ - (U + Uᵀ)`, `T = Xᵀ U X`. -/
noncomputable def polyS : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) ℤ) :=
  polyT U + (polyT U)ᵀ - (U.map MvPolynomial.C + (U.map MvPolynomial.C)ᵀ)

/-- The equations of `SO_Q` in `SL_k`: the coefficients of `Q(gX) - Q(X)`, namely the entries
of `T + Tᵀ - (U + Uᵀ)` and `T_{aa} - U_{aa}` for `T = Xᵀ U X`. -/
noncomputable def soEqns : Set (MvPolynomial (Fin k × Fin k) ℤ) :=
  Set.range (fun ij : Fin k × Fin k => polyS U ij.1 ij.2) ∪
    Set.range (fun a : Fin k => polyT U a a - MvPolynomial.C (U a a))

section Eval

variable {R : Type} [CommRing R] (g : Matrix (Fin k) (Fin k) R)

/-- Evaluation at `g`. -/
noncomputable abbrev evAt : MvPolynomial (Fin k × Fin k) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => g ij.1 ij.2)

theorem mapMatrix_transpose' {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (E : Matrix (Fin k) (Fin k) S) : f.mapMatrix Eᵀ = (f.mapMatrix E)ᵀ := by ext; rfl

theorem evAt_U : (evAt g).mapMatrix (U.map MvPolynomial.C) = U.map (Int.cast : ℤ → R) := by
  ext i j
  change MvPolynomial.eval₂ _ _ (MvPolynomial.C (U i j)) = _
  rw [MvPolynomial.eval₂_C]
  rfl

theorem evAt_polyT : (evAt g).mapMatrix (polyT U) = gᵀ * U.map (Int.cast : ℤ → R) * g := by
  have hX : (evAt g).mapMatrix varMat = g := by ext i j; simp [varMat]
  rw [polyT, map_mul, map_mul, evAt_U, mapMatrix_transpose', hX]

theorem evAt_polyS : (evAt g).mapMatrix (polyS U) = gᵀ * U.map (Int.cast : ℤ → R) * g +
    (gᵀ * U.map (Int.cast : ℤ → R) * g)ᵀ - (U.map (Int.cast : ℤ → R) + (U.map Int.cast)ᵀ) := by
  rw [polyS, map_sub, map_add, map_add, mapMatrix_transpose', mapMatrix_transpose', evAt_polyT,
    evAt_U]

end Eval

theorem mem_soPts_iff (R : Type) [CommRing R] (g : (Matrix (Fin k) (Fin k) R)ˣ) :
    g ∈ soPts U R ↔ ((g : Matrix (Fin k) (Fin k) R).det = 1 ∧
      ∀ f ∈ soEqns U, MvPolynomial.eval₂ (Int.castRingHom R)
        (fun ij => (g : Matrix (Fin k) (Fin k) R) ij.1 ij.2) f = 0) := by
  have hS : ∀ i j, MvPolynomial.eval₂ (Int.castRingHom R)
      (fun ij => (g : Matrix (Fin k) (Fin k) R) ij.1 ij.2) (polyS U i j) =
      (g.valᵀ * U.map (Int.cast : ℤ → R) * g.val +
        (g.valᵀ * U.map (Int.cast : ℤ → R) * g.val)ᵀ -
        (U.map (Int.cast : ℤ → R) + (U.map Int.cast)ᵀ) : Matrix (Fin k) (Fin k) R) i j := fun i j => by
    rw [← evAt_polyS U g.val]; rfl
  have hT : ∀ a, MvPolynomial.eval₂ (Int.castRingHom R)
      (fun ij => (g : Matrix (Fin k) (Fin k) R) ij.1 ij.2) (polyT U a a - MvPolynomial.C (U a a)) =
      (g.valᵀ * U.map (Int.cast : ℤ → R) * g.val) a a - U.map (Int.cast : ℤ → R) a a := fun a => by
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, ← evAt_polyT U g.val]; rfl
  change _ ∧ QEquiv _ _ ↔ _
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h => ⟨?_, fun a => ?_⟩⟩
  · rcases hf with ⟨⟨i, j⟩, rfl⟩ | ⟨a, rfl⟩
    · rw [hS, h.1, sub_self, Matrix.zero_apply]
    · rw [hT, h.2 a, sub_self]
  · ext i j
    have := h _ (Or.inl ⟨(i, j), rfl⟩)
    rw [hS, Matrix.sub_apply, sub_eq_zero] at this
    exact this
  · have := h _ (Or.inr ⟨a, rfl⟩)
    rwa [hT, sub_eq_zero] at this

/-- The closed `ℤ`-subgroup scheme `SO_Q ⊂ SL_k`, `Q(x) = xᵀ U x`. -/
noncomputable def SOQ : ClosedSubgroupScheme k where
  eqns := soEqns U
  pts := soPts U
  mem_pts := mem_soPts_iff U

end SO

theorem cmap_refl {H : Type} [Group H] [TopologicalSpace H] (Γ : Subgroup H) :
    cmap (ContinuousMulEquiv.refl H) Γ = Γ := by
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- `O_Q(ℝ)°`: the identity component of `SO_Q(ℝ)` (equivalently of `O_Q(ℝ)`). -/
noncomputable abbrev OQc {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) : Subgroup ((SOQ U).pts ℝ) :=
  Subgroup.connectedComponentOfOne ((SOQ U).pts ℝ)

/-- `SO_Q(ℤ) ∩ O_Q(ℝ)°` is an arithmetic subgroup of `O_Q(ℝ)°` (proof of `thm:arithmeticity`,
by parts (1) and (3) of `D:arithmetic`). -/
theorem soQ_int_arithmetic {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) :
    IsArithmetic (OQc U) ((SOQ U).intPoints.comap (OQc U).subtype) :=
  .comp _ _ (.base _ (SOQ U) (ContinuousMulEquiv.refl _) (cmap_refl _))
    (ContinuousMulEquiv.refl _) (cmap_refl _)

/-! ### Congruence subgroups: commensurability of `SL_2(𝒪)` and `SL_2(Λ)` -/

section Congruence

variable {A : Type*} [Ring A] {G : Type*} [Group G] (j : G →* A)

/-- `{g ∈ G : j(g), j(g⁻¹) ∈ P}`. -/
def unitsIn (P : Subring A) : Subgroup G where
  carrier := {g | j g ∈ P ∧ j g⁻¹ ∈ P}
  one_mem' := by simp [P.one_mem]
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul]; exact P.mul_mem ha hb, ?_⟩
    rw [_root_.mul_inv_rev, map_mul]; exact P.mul_mem hb' ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rwa [inv_inv]⟩

variable {j}

theorem j_inv_mul (g : G) : j g⁻¹ * j g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem j_mul_inv (g : G) : j g * j g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- The level-`N` congruence kernel `{g : j g - 1 ∈ N P}` of `unitsIn j P`. -/
def congKer (P : Subring A) (N : ℕ) : Subgroup (unitsIn j P) where
  carrier := {g | ∃ p ∈ P, j (g : G) - 1 = N • p}
  one_mem' := ⟨0, P.zero_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨p, hp, hap⟩ ⟨r, hr, hbr⟩
    refine ⟨p + r + N • (p * r), P.add_mem (P.add_mem hp hr) (P.nsmul_mem (P.mul_mem hp hr) N),
      ?_⟩
    have ha : j (a : G) = 1 + N • p := by rw [← hap]; abel
    have hb : j (b : G) = 1 + N • r := by rw [← hbr]; abel
    rw [Subgroup.coe_mul, map_mul, ha, hb, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one,
      smul_mul_smul_comm, smul_add, smul_add, smul_smul]
    abel
  inv_mem' := by
    rintro a ⟨p, hp, hap⟩
    refine ⟨-(j (a : G)⁻¹ * p), P.neg_mem (P.mul_mem a.2.2 hp), ?_⟩
    calc j ((a⁻¹ : unitsIn j P) : G) - 1 = -(j (a : G)⁻¹ * (j (a : G) - 1)) := by
          rw [Subgroup.coe_inv, mul_sub, j_inv_mul, mul_one, neg_sub]
      _ = N • -(j (a : G)⁻¹ * p) := by rw [hap, mul_smul_comm, smul_neg]

theorem congKer_mem_iff (P : Subring A) (N : ℕ) (a b : unitsIn j P) :
    a⁻¹ * b ∈ congKer P N ↔ ∃ p ∈ P, j (b : G) - j (a : G) = N • p := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨j (a : G) * p, P.mul_mem a.2.1 hp, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul] at h
    calc j (b : G) - j (a : G) = j (a : G) * (j (a : G)⁻¹ * j (b : G) - 1) := by
          rw [mul_sub, ← mul_assoc, j_mul_inv, one_mul, mul_one]
      _ = N • (j (a : G) * p) := by rw [h, mul_smul_comm]
  · rintro ⟨p, hp, h⟩
    refine ⟨j (a : G)⁻¹ * p, P.mul_mem a.2.2 hp, ?_⟩
    calc j ((a⁻¹ * b : unitsIn j P) : G) - 1 = j (a : G)⁻¹ * (j (b : G) - j (a : G)) := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, mul_sub, j_inv_mul]
      _ = N • (j (a : G)⁻¹ * p) := by rw [h, mul_smul_comm]

/-- The congruence kernel has finite index when `P` is a finitely generated abelian group. -/
theorem congKer_finiteIndex (P : Subring A) [AddGroup.FG P] {N : ℕ} (hN : N ≠ 0) :
    (congKer (j := j) P N).FiniteIndex := by
  set NP := (nsmulAddMonoidHom (α := P) N).range
  have : NP.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg P hN
  have : Finite (P ⧸ NP) := AddSubgroup.finite_quotient_of_finiteIndex
  let F : unitsIn j P → P ⧸ NP := fun g => ((⟨j g, g.2.1⟩ : P) : P ⧸ NP)
  have hF : ∀ a b, F a = F b ↔ a⁻¹ * b ∈ congKer P N := by
    intro a b
    rw [congKer_mem_iff]
    change ((⟨j a, a.2.1⟩ : P) : P ⧸ NP) = ((⟨j b, b.2.1⟩ : P) : P ⧸ NP) ↔ _
    rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨⟨p, hp⟩, h⟩
      refine ⟨p, hp, ?_⟩
      have := congrArg Subtype.val h
      rw [nsmulAddMonoidHom_apply, AddSubgroupClass.coe_nsmul] at this
      rw [this]
      change j (b : G) - j (a : G) = -j (a : G) + j (b : G)
      abel
    · rintro ⟨p, hp, h⟩
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      rw [nsmulAddMonoidHom_apply, AddSubgroupClass.coe_nsmul]
      change N • p = -j (a : G) + j (b : G)
      rw [← h]
      abel
  have : Finite (unitsIn j P ⧸ congKer P N) := by
    refine Finite.of_injective (Quotient.lift F (fun a b hab => (hF a b).2
      (QuotientGroup.leftRel_apply.1 hab))) ?_
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    exact QuotientGroup.eq.2 ((hF a b).1 hxy)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- `unitsIn j L` has finite index relative to `unitsIn j P` when `N P ⊆ L` and `P` is a
finitely generated abelian group (proof of `thm:arithmeticity`, reduction to `𝒪 = Λ`). -/
theorem unitsIn_isFiniteRelIndex (P L : Subring A) [AddGroup.FG P] {N : ℕ} (hN : N ≠ 0)
    (hPL : ∀ x ∈ P, N • x ∈ L) : (unitsIn j L).IsFiniteRelIndex (unitsIn j P) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  have := congKer_finiteIndex (j := j) P hN
  refine Subgroup.finiteIndex_of_le (H := congKer P N) ?_
  rintro g ⟨p, hp, h⟩
  rw [Subgroup.mem_subgroupOf]
  have hg : j (g : G) = 1 + N • p := by rw [← h]; abel
  have hgi : j (g : G)⁻¹ = 1 - N • (j (g : G)⁻¹ * p) := by
    calc j (g : G)⁻¹ = 1 - j (g : G)⁻¹ * (j (g : G) - 1) := by
          rw [mul_sub, j_inv_mul, mul_one]; abel
      _ = _ := by rw [h, mul_smul_comm]
  exact ⟨by rw [hg]; exact L.add_mem L.one_mem (hPL p hp),
    by rw [hgi]; exact L.sub_mem L.one_mem (hPL _ (P.mul_mem g.2.2 hp))⟩

theorem unitsIn_commensurable (P L : Subring A) [AddGroup.FG P] [AddGroup.FG L] {N N' : ℕ}
    (hN : N ≠ 0) (hN' : N' ≠ 0) (hPL : ∀ x ∈ P, N • x ∈ L) (hLP : ∀ x ∈ L, N' • x ∈ P) :
    (unitsIn j P).Commensurable (unitsIn j L) :=
  ⟨unitsIn_isFiniteRelIndex L P hN' hLP, unitsIn_isFiniteRelIndex P L hN hPL⟩

end Congruence

/-! ### Lattices in a `ℚ`-algebra -/

section Lattice

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem exists_nsmul_mem_of_adjoin {O : Subring A} (hO : Algebra.adjoin ℚ (O : Set A) = ⊤)
    (x : A) : ∃ k : ℕ, k ≠ 0 ∧ k • x ∈ O := by
  have hx : x ∈ Subalgebra.toSubmodule (Algebra.adjoin ℚ (O : Set A)) := by rw [hO]; trivial
  rw [Algebra.adjoin_eq_span, show Submonoid.closure (O : Set A) = O.toSubmonoid from
    Submonoid.closure_eq O.toSubmonoid] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using hy⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add y z _ _ hy hz =>
      obtain ⟨a, ha, hay⟩ := hy
      obtain ⟨b, hb, hbz⟩ := hz
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      rw [smul_add, mul_comm a b, mul_smul, mul_comm b a, mul_smul a b z]
      exact O.add_mem (O.toAddSubgroup.nsmul_mem hay b) (O.toAddSubgroup.nsmul_mem hbz a)
  | smul c y _ hy =>
      obtain ⟨a, ha, hay⟩ := hy
      refine ⟨c.den * a, mul_ne_zero c.den_nz ha, ?_⟩
      have : (c.den * a) • (c • y) = c.num • (a • y) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ a y,
          ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
        congr 1
        push_cast
        rw [mul_comm (c.den : ℚ) (a : ℚ), mul_assoc, Rat.den_mul_eq_num, mul_comm]
      rw [this]
      exact O.toAddSubgroup.zsmul_mem hay _

omit [Algebra ℚ A] in
theorem exists_uniform_nsmul_mem {O L : Subring A} (hL : L.toAddSubgroup.FG)
    (h : ∀ x : A, ∃ k : ℕ, k ≠ 0 ∧ k • x ∈ O) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ L, N • x ∈ O := by
  classical
  obtain ⟨S, hS, hSf⟩ := (AddSubgroup.fg_iff _).1 hL
  choose k hk0 hk using h
  refine ⟨∏ s ∈ hSf.toFinset, k s, Finset.prod_ne_zero_iff.2 fun s _ => hk0 s, fun x hx => ?_⟩
  have hx' : x ∈ AddSubgroup.closure S := by rw [hS]; exact hx
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem y hy =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k (hSf.mem_toFinset.2 hy)
      rw [hc, mul_comm, mul_smul]
      exact O.toAddSubgroup.nsmul_mem (hk y) c
  | zero => rw [smul_zero]; exact O.zero_mem
  | add y z _ _ hy hz => rw [smul_add]; exact O.add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact O.neg_mem hy

end Lattice

/-! ### `SL_2(𝒪)` and `SL_2(Λ)` inside `SL_2(Clf_q(ℚ))` -/

section Clifford

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj

/-- `M_2(𝒪) ⊂ M_2(B)`. -/
def matSubring {B : Type*} [Ring B] (O : Subring B) : Subring (Matrix (Fin 2) (Fin 2) B) where
  carrier := {X | ∀ i j, X i j ∈ O}
  mul_mem' {X Y} hX hY i j := by
    rw [Matrix.mul_apply]; exact O.sum_mem fun k _ => O.mul_mem (hX i k) (hY k j)
  one_mem' i j := by
    rw [Matrix.one_apply]; split_ifs
    exacts [O.one_mem, O.zero_mem]
  add_mem' hX hY i j := O.add_mem (hX i j) (hY i j)
  zero_mem' _ _ := O.zero_mem
  neg_mem' hX i j := O.neg_mem (hX i j)

instance matSubring_fg {B : Type*} [Ring B] (O : Subring B) [AddGroup.FG O] :
    AddGroup.FG (matSubring O) := by
  have : Module.Finite ℤ O := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : AddGroup.FG (Fin 2 → Fin 2 → O) := Module.Finite.iff_addGroup_fg.1 inferInstance
  let f : (Fin 2 → Fin 2 → O) →+ matSubring O :=
    { toFun := fun X => ⟨fun i j => X i j, fun i j => (X i j).2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AddGroup.fg_of_surjective (f := f) fun X => ⟨fun i j => ⟨X.1 i j, X.2 i j⟩, rfl⟩

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- `SL_2(Clf_q(ℚ))`, `q = q_M` (`def:gl2`). -/
noncomputable abbrev SL2Q : Subgroup (glgGL2Submonoid (qR M ℚ)) := glgSL2Subgroup (qR M ℚ)

/-- `SL_2(Clf_q(ℚ)) ⊂ M_2(Clf_q(ℚ))`. -/
noncomputable def jQ : SL2Q M →* Matrix (Fin 2) (Fin 2) (Clf (qR M ℚ)) :=
  (glgGL2Submonoid (qR M ℚ)).subtype.comp (SL2Q M).subtype

/-- `SL_2(𝒪)` as a subgroup of `SL_2(Clf_q(ℚ))`: the `g` with `g, g⁻¹ ∈ M_2(𝒪)`. For `*`-stable
`𝒪` this is `SL_2(Clf_q(ℚ)) ∩ M_2(𝒪)` (`mem_sl2Of_iff`). -/
noncomputable def sl2Of (O : Subring (Clf (qR M ℚ))) : Subgroup (SL2Q M) :=
  unitsIn (jQ M) (matSubring O)

/-- `def:clifford-bianchi-groups`: for `*`-stable `𝒪`, `SL_2(𝒪) = SL_2(Clf_q(ℚ)) ∩ M_2(𝒪)`. -/
theorem mem_sl2Of_iff {O : Subring (Clf (qR M ℚ))} (hO : IsStarStable (qR M ℚ) O)
    (g : SL2Q M) : g ∈ sl2Of M O ↔ ∀ i j, jQ M g i j ∈ O := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hdet : pseudodet (qR M ℚ) (g : glgGL2Submonoid (qR M ℚ)) =
      algebraMap ℚ (Clf (qR M ℚ)) ((1 : ℚˣ) : ℚ) := by
    rw [((glgSL2Subgroup_mem_iff _).1 g.2).2, Units.val_one, map_one]
  have hinv : jQ M g⁻¹ = cliffordAdj (qR M ℚ) (jQ M g) := by
    change (((g : glgGL2Submonoid (qR M ℚ))⁻¹ : glgGL2Submonoid (qR M ℚ)) :
      Matrix (Fin 2) (Fin 2) (Clf (qR M ℚ))) = _
    rw [glgGL2_inv_eq _ hdet, inv_one, Units.val_one, one_smul]
    rfl
  have ht : ∀ x ∈ O, transpose (qR M ℚ) x ∈ O := fun x hx => by
    have : transpose (qR M ℚ) x ∈ transpose (qR M ℚ) '' (O : Set (Clf (qR M ℚ))) := ⟨x, hx, rfl⟩
    rwa [hO] at this
  rw [hinv]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cliffordAdj, ht _ (h _ _), O.neg_mem]

/-- `Λ = Clf_q(ℤ)`, as the image of `Clf(q_ℤ) → Clf(q_ℚ)`. -/
noncomputable def Lam : Subring (Clf (qR M ℚ)) := (FW M (Int.castRingHom ℚ)).range

instance lam_fg : AddGroup.FG (Lam M) := by
  have : Module.Finite ℤ (Clf (qR M ℤ)) := glg_cliffordAlgebra_finite (Qm := -(qR M ℤ))
  have : AddGroup.FG (Clf (qR M ℤ)) := Module.Finite.iff_addGroup_fg.1 inferInstance
  exact AddGroup.fg_of_surjective (f := (FW M (Int.castRingHom ℚ)).rangeRestrict.toAddMonoidHom)
    (FW M (Int.castRingHom ℚ)).rangeRestrict_surjective

theorem lam_adjoin : Algebra.adjoin ℚ (Lam M : Set (Clf (qR M ℚ))) = ⊤ := by
  rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨v, rfl⟩
  rw [← Finset.univ_sum_single v, map_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  have hs : Pi.single i (v i) = v i • (Pi.single i 1 : Fin m → ℚ) := by
    ext j; simp [Pi.single_apply]
  rw [hs, map_smul]
  refine Subalgebra.smul_mem _ (Algebra.subset_adjoin
    (show _ ∈ (Lam M : Set (Clf (qR M ℚ))) from
      RingHom.mem_range.2 ⟨CliffordAlgebra.ι _ (Pi.single i 1), ?_⟩)) _
  simp only [FW, cliffMap_ι, gW_apply]
  congr 1
  ext j; simp [Pi.single_apply]

/-- Proof of `thm:arithmeticity`, reduction to `𝒪 = Λ`: for every order `𝒪` of
`Clf_q(ℚ)`, `SL_2(𝒪)` and `SL_2(Λ)` are commensurable. -/
theorem sl2_commensurable {O : Subring (Clf (qR M ℚ))} (hO : IsOrder O) :
    (sl2Of M O).Commensurable (sl2Of M (Lam M)) := by
  have : AddGroup.FG O := (AddGroup.fg_iff_addSubgroup_fg O.toAddSubgroup).2 hO.1
  obtain ⟨N, hN, hNL⟩ := exists_uniform_nsmul_mem (O := Lam M) hO.1
    (exists_nsmul_mem_of_adjoin (lam_adjoin M))
  obtain ⟨N', hN', hNO⟩ := exists_uniform_nsmul_mem (O := O) (L := Lam M)
    ((AddGroup.fg_iff_addSubgroup_fg _).1 (lam_fg M)) (exists_nsmul_mem_of_adjoin hO.2)
  exact unitsIn_commensurable _ _ hN hN' (fun X hX i j => by
      rw [Matrix.smul_apply]; exact hNL _ (hX i j))
    (fun X hX i j => by rw [Matrix.smul_apply]; exact hNO _ (hX i j))

end Clifford

/-! ### `PSL_2(Λ)` has index `2` in `GL_2(Λ)/{±1} ≅ GSpin_Q(ℤ)/{±1}` -/

section IndexTwo

open CliffAuto.Clifford CliffAuto.Representability

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- `diag(1, -1) ∈ GL_2(Clf(q_ℤ))`, with `Δ = -1`. -/
theorem diag_mem_gl2 : !![(1 : Clf (qR M ℤ)), 0; 0, -1] ∈ glgGL2 (qR M ℤ) := by
  rw [glgGL2_iff]
  refine ⟨⟨-1, ?_⟩, fun X hX => ?_⟩
  · rw [algebraMap_fin_two]
    simp [cliffordAdj]
  · obtain ⟨p, hp, v, s, rfl⟩ := (glgX_mem_iff _ _).1 hX
    rw [glgX_mem_iff]
    refine ⟨-p, Submodule.neg_mem _ hp, v, s, ?_⟩
    simp [matTau, bar_one]

/-- `Δ : GL_2(Λ) → ℤ^× = {±1}` is onto, so `SL_2(Λ) = ker Δ` has index `2` in `GL_2(Λ)`. -/
theorem sl2_index_two_in_gl2 : (glgSL2Subgroup (qR M ℤ)).index = 2 := by
  let d : glgGL2Submonoid (qR M ℤ) := ⟨_, diag_mem_gl2 M⟩
  have hd : glgDetHom (qR M ℤ) d = -1 := glgDetUnit_eq d (by
    change pseudodet _ !![(1 : Clf (qR M ℤ)), 0; 0, -1] = _
    simp [pseudodet])
  have hsurj : (glgDetHom (qR M ℤ)).range = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact (glgDetHom (qR M ℤ)).range.one_mem
    · exact ⟨d, hd⟩
  rw [glgSL2Subgroup, Subgroup.index_ker, hsurj, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- `{±1} ⊆ SL_2(Λ)`. -/
theorem gl2Scalars_le_sl2 : gl2Scalars M ≤ glgSL2Subgroup (qR M ℤ) := by
  intro A hA
  rw [glgSL2Subgroup_mem_iff]
  refine ⟨A.2, ?_⟩
  rcases (mem_gl2Scalars_iff M A).1 hA with h | h <;>
    · rw [h]; simp [pseudodet]

/-- Proof of `thm:arithmeticity`, "We can say more" (line 4536): "`PSL_2(Λ)` has index at most
`2` in `PSpin_Q(ℤ)`. The index is exactly `2`." Here `Λ = Clf(q_ℤ)`: the image `PSL_2(Λ)` of
`SL_2(Λ)` has index exactly `2` in `GL_2(Λ)/{±1}`, and its image has index `2` in
`GSpin_Q(ℤ)/ℤ^×` (via `gl2ModSignEquivPGSpinInt`, `thm_short_exact_sequence_int`).

Divergences / conditional parts: (a) `PSpin_Q(ℤ)` (the value of the fppf quotient sheaf) is not
available in Lean; the identification `PSpin_Q(ℤ) = GSpin_Q(ℤ)/{±1}` (`thm:short-exact-sequence`,
needing `H¹_fppf(Spec ℤ, 𝔾_m) = Pic ℤ = 1`, Stacks Tag 03P8) is not formalized, so the statement
is made for `GSpin_Q(ℤ)/{±1}`. Taking that identification as given, this is the paper's claim.
(b) The paper bounds the index by `|H¹_fppf(Spec ℤ, μ_2)| = 2` via the Kummer sequence; here the
index is computed directly as `[GL_2(Λ) : ker Δ] = |ℤ^×| = 2`, so no fppf cohomology is used.
(c) The witness of index `2` is `diag(1, -1) ∈ GL_2(Λ)` (`Δ = -1`), not `u = x(y+z)`.
(d) The claim that the image of `PSpin_Q(ℤ)` in `SO_Q(ℤ)` has finite index is not formalized
(the morphism `π̄` is not available). -/
theorem psl2_index_two :
    (CliffAuto.quotSub (glgSL2Subgroup (qR M ℤ)) (gl2Scalars M)).index = 2 ∧
    ((CliffAuto.quotSub (glgSL2Subgroup (qR M ℤ)) (gl2Scalars M)).map
      (gl2ModSignEquivPGSpinInt M : _ →* (CFQ.{0} M).PGSpin ℤ)).index = 2 := by
  have h := CliffAuto.index_eq_index_quotSub _ _ (gl2Scalars_le_sl2 M)
  rw [sl2_index_two_in_gl2] at h
  exact ⟨h.symm, by rw [Subgroup.index_map_equiv, ← h]⟩

end IndexTwo

/-! ### `thm:arithmeticity` -/

section Main

open CliffAuto.Clifford CliffAuto.Orders CliffAuto.Orders.ClosedUnderConj

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- The matrix of `Q = x² - yz + q` on `ℤ³ ⊕ ℤ^m` (coordinates `x, y, z, x_1, …, x_m`):
`Q(v) = vᵀ U v`. -/
def bigU : Matrix (Fin (3 + m)) (Fin (3 + m)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks !![1, 0, 0; 0, 0, -1; 0, 0, 0] 0 0 M)

theorem bigU_quad {R : Type*} [CommRing R] (v : Fin (3 + m) → R) :
    v ⬝ᵥ (bigU M).map (Int.cast : ℤ → R) *ᵥ v =
      v 0 ^ 2 - v 1 * v 2 + qR M R (fun i => v (Fin.natAdd 3 i)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, bigU, Matrix.reindex_apply,
    Matrix.submatrix_apply, Finset.mul_sum]
  rw [← finSumFinEquiv.sum_comp]
  simp only [← finSumFinEquiv.sum_comp (fun j => _ * _), Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, qR_apply]
  have h0 : (Fin.castAdd m (0 : Fin 3) : Fin (3 + m)) = 0 := Fin.ext (by simp)
  have h1 : (Fin.castAdd m (1 : Fin 3) : Fin (3 + m)) = 1 := Fin.ext (by
    show 1 = 1 % (3 + m); exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h2 : (Fin.castAdd m (2 : Fin 3) : Fin (3 + m)) = 2 := Fin.ext (by
    show 2 = 2 % (3 + m); exact (Nat.mod_eq_of_lt (by omega)).symm)
  simp
  rw [h0, h1, h2]
  simp only [mul_assoc]
  ring

/-- **`thm:arithmeticity`** (theorem at line 4512 of
`cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`):

  "Let `φ : PSL_2(ℂ_n) → O_{1,n+1}(ℝ)°` be the isomorphism of groups given first by acting via
  Möbius transformations on `ℋ^{n+1}` and then by identifying orientation-preserving isometries
  of `ℋ^{n+1}` with `O_{1,n+1}(ℝ)°`. Let `q = d_1x_1² + ⋯ + d_{n-1}x_{n-1}²` be a positive
  definite quadratic form over `ℤ`, let `𝒪` be an order in `(-d_1,…,-d_{n-1} / ℚ)` which is
  closed under `*` (for example `𝒪 = (-d_1,…,-d_{n-1} / ℤ)`), and let `Γ = PSL_2(𝒪)` be the
  image of `SL_2(𝒪)` in `PSL_2(ℂ_n)`. The group `φ(Γ)` is an arithmetic subgroup of `O_Q(ℝ)°`
  where `Q = x² - yz + q`."

Formalization. `q = q_M` is the form of an integer matrix `M` on `ℤ^m` (`m = n - 1`), the
algebra is `Clf_q(ℚ) = Clf (qR M ℚ)`, `𝒪` is an order (`IsOrder`) with `𝒪^* = 𝒪`
(`IsStarStable`), and `Γ = SL_2(Clf_q(ℚ)) ∩ M_2(𝒪)` (`hΓ`). `O_Q(ℝ)°` is `OQc (bigU M)`, the
identity component of `SO_Q(ℝ)` for `Q(v) = vᵀ (bigU M) v = x² - yz + q` (`bigU_quad`); this is
the identity component of `O_Q(ℝ)` as well. `SO_Q` is the closed `ℤ`-subgroup scheme `SOQ` of
`SL_{n+2}` (`qequiv_iff_preserves`). "Arithmetic subgroup" is `IsArithmetic` (`D:arithmetic`).

Proved here (no `sorry`): the transport step (`IsArithmetic.map_equiv`,
`rem:arithmetic-iso-invariant`); the reduction to `𝒪 = Λ` (`sl2_commensurable`: the level-`N`
congruence kernel argument of the proof, with `N 𝒪 ⊆ Λ`, `N Λ ⊆ 𝒪` obtained from both being
full-rank lattices); that `SO_Q(ℤ) ∩ O_Q(ℝ)°` is arithmetic by parts (1) and (3)
(`soQ_int_arithmetic`); the "hence with `SO_Q(ℤ) ∩ O_Q(ℝ)°`" step; and the final applications
of part (2). The index-`2` statement of "We can say more" is `psl2_index_two` (separate theorem).

Explicit hypotheses (CONDITIONAL):
* `φ ψ : SL_2(Clf_q(ℚ)) → O_Q(ℝ)°` are abstract homomorphisms standing for the restrictions to
  `SL_2(Clf_q(ℚ)) ⊂ SL_2(ℂ_n)` of the Möbius isomorphism `φ` and the Spin isomorphism `ψ` of the
  proof (composed with `SL_2 → PSL_2`, so `φ(Γ)` is `Γ.map φ`). Neither map is constructed in
  this repository (`thm:isometries-and-mobius` is blocked; the real points of `thm:mcinroy`,
  `π_u ∈ O_Q` and the identification `ℂ_n ⊇ Clf_q(ℚ)` are not formalized).
* `hσ`: there is a continuous automorphism `σ` of `O_Q(ℝ)°` with `σ ∘ ψ = φ`. In the paper
  `σ = φψ⁻¹`, which needs that `φ` and `ψ` are isomorphisms of Lie groups
  `PSL_2(ℂ_n) → O_Q(ℝ)°`. This is not a cited result: it is the unformalized input above.
* `hMorris`: `ψ(SL_2(Λ))` is commensurable with `SO_Q(ℤ)` in `SO_Q(ℝ)`. This is the cited
  [Morris 2015, Proposition 9.4.5] (pinpoint as printed in the tex, not verified by this agent),
  applied as in the proof to the surjective `ℚ`-homomorphism `ψ : SL_2(Clf_q)_ℚ → SO_{Q,ℚ}`,
  together with `SL_2(Λ) = SL_2(Clf_q)(ℤ)`.

Divergences: (a) `q` is any integral quadratic form `q_M` (the diagonal positive definite form is
a special case; positivity is only needed for `φ`, which is a hypothesis); (b) `SL_2(Λ)` is
`sl2Of M (Lam M)`, `Λ` the image of `Clf(q_ℤ) → Clf(q_ℚ)`, i.e. `SL_2(Clf_q(ℚ)) ∩ M_2(Λ)`; its
identification with `SL_2(Clf_q)(ℤ) ≅ Spin_Q(ℤ)` is not formalized here (it enters only through
`hMorris`); (c) see `IsArithmetic` for the reading of `D:arithmetic`. -/
theorem thm_arithmeticity (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (φ ψ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = φ g)
    (hMorris : ((sl2Of M (Lam M)).map ((OQc (bigU M)).subtype.comp ψ)).Commensurable
      (SOQ (bigU M)).intPoints) :
    IsArithmetic (OQc (bigU M)) (Γ.map φ) := by
  have hΓO : Γ = sl2Of M O := by
    ext g; rw [hΓ, mem_sl2Of_iff M hOs]
  obtain ⟨σ, hσ⟩ := hσ
  have h1 : ((sl2Of M (Lam M)).map ψ).Commensurable
      ((SOQ (bigU M)).intPoints.comap (OQc (bigU M)).subtype) := by
    have := hMorris.comap (OQc (bigU M)).subtype
    rwa [← Subgroup.map_map, Subgroup.comap_map_eq_self_of_injective
      (Subgroup.subtype_injective _)] at this
  have h2 : IsArithmetic _ ((sl2Of M (Lam M)).map ψ) := .comm _ _ (soQ_int_arithmetic _) h1
  have h3 : IsArithmetic _ ((sl2Of M O).map ψ) := .comm _ _ h2 ((sl2_commensurable M hO).map ψ)
  have h4 := h3.map_equiv σ
  have e : cmap σ ((sl2Of M O).map ψ) = (sl2Of M O).map φ := by
    rw [cmap, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext hσ
  rwa [e, ← hΓO] at h4

end Main

end CliffAuto.Arithmeticity
