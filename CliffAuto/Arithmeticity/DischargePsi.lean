import CliffAuto.Arithmeticity.SOSemisimple
import CliffAuto.Representability.GroupSchemes

/-!
# `thm:arithmeticity`: discharging the presentation of `ψ` (NIGHT-QUEUE item 73)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, proof of
`thm:arithmeticity` (theorem at line 4322), "The case `𝒪 = Λ`" (line 4341):

  "Embed `SL_2(ℂ_n)` in `GL(M_2(ℂ_n))` by left multiplication; its integral points with
  respect to the lattice `M_2(Λ)` form `SL_2(Λ) = SL_2(Clf_q)(ℤ) ≅ Spin_Q(ℤ)`."

The theorems of `FromBlackBoxes.lean` / `SOSemisimple.lean` take as explicit hypotheses a
closed `ℤ`-subgroup scheme `G ⊂ SL_N` standing for `SL_2(Clf_q)`, `hG`, a `ℚ`-homomorphism
`Ψ : G_ℚ → SO_{Q,ℚ}` with `hΨ`, a map `ι : SL_2(Clf_q(ℚ)) → G(ℝ)` with
`hι : ι(SL_2(Λ)) = G(ℤ)`, `hψ : ψ = Ψ_ℝ ∘ ι`, and `hσ`. This file constructs `G` and `ι`,
proves `hι`, and removes `hψ` (by defining `ψ` from `Ψ`) and, for `φ = ψ`, `hσ`.

## Main declarations

* `lmat`: the matrix of left multiplication by `A ∈ M_2(Clf(q_R))` on `Clf(q_R)^2` in the basis
  `γ_S e_i` (`CliffFamily.γB`, L1252); `lmat_mul`, `lmat_one`, `lmat_natural`.
* `Phi R : SL_2(Clf(q_R)) →* GL_k(R)`, `g ↦ diag(L_g, (L_g⁻¹)ᵀ)` (`k = 4 · 2^m`, `kk m`);
  injective (`Phi_injective`), natural in `R` (`Phi_natural`).
* `sl2Eqns`: integral polynomial equations in the entries `X_{ab}`; `mem_range_Phi_iff`: the
  zero set of `sl2Eqns` in `SL_k(R)` is exactly `Phi R (SL_2(Clf(q_R)))`, for every commutative
  ring `R`. Hence **`SL2C M : ClosedSubgroupScheme k`** with `(SL2C M).pts R = Phi_R(SL_2(Clf(q_R)))`.
  The `SL_2` equations themselves are `GroupSchemes.sl2Polys` (`thm:group-schemes`).
* `iota M : SL2Q M →* (SL2C M).pts ℝ`, `g ↦ Phi_ℝ(g_ℝ)`, and **`iota_map_sl2Lam`**:
  `(sl2Of M (Lam M)).map (iota M) = (SL2C M).intPoints` (`hι`). The key step,
  `exists_int_of_mem_lam`: a matrix in `SL_2(Clf(q_ℚ))` with entries in `Λ` comes from
  `SL_2(Clf(q_ℤ))` (the `SL_2` equations have integer coefficients and `Clf(q_ℤ) → Clf(q_ℚ)` is
  injective), so the condition `g⁻¹ ∈ M_2(Λ)` in `sl2Of` is automatic.
* `psiOf M Ψ hconn`: `ψ := Ψ_ℝ ∘ ι`, corestricted to `O_Q(ℝ)°`; `hψ` holds by `rfl`
  (`psiOf_spec`). `hσ_refl`: `hσ` for `φ = ψ`.
* `thm_arithmeticity_SL2C`, `thm_arithmeticity_psi`, `arithmeticity_main_discrete_SL2C`,
  `arithmeticity_main_properlyDiscontinuous_SL2C`, `arithmeticity_main_orbit_isDiscrete_SL2C`,
  `arithmeticity_main_finiteVolume_SL2C`: the `SOSemisimple` primed theorems with
  `G, ι, hι, hψ` discharged.

## What remains (explicit hypotheses of the `*_SL2C` theorems)

* `Ψ : QHom (SL2C M) (SOQ (bigU M))`: the vector representation `ρ ∘ ψ_R` of `thm:mcinroy`
  (`ψ_R = glgSL2EquivSpin`, `ρ(z) : w ↦ z w z^*` on `W ⊕ Rf ⊕ Rg ⊕ Re`) as polynomials with
  rational coefficients in the entries of `Phi`. Not constructed: the polynomiality and the
  preservation of `Q = x² - yz + q` are routine (`glgPsi` is `R`-linear and natural, `z z^* = 1`),
  but `QHom.map R` must land in `SO_Q(R)`, i.e. `det ρ(z) = 1` for `z ∈ Spin(Q_R)` and every
  `ℚ`-algebra `R`. This is the factorisation `Spin_Q → SO_Q ⊂ O_Q` (scheme-theoretically: the
  composite `det ∘ ρ : Spin_{Q,ℚ} → μ_2` is trivial because `Spin_{Q,ℚ}` is connected), and it is
  not formalized in the workspace.
* `hΨ`: surjectivity of `Ψ` on `ℂ`-points; via `SL_2(Clf(q_ℂ)) ≅ Spin(Q_ℂ)` (`thm:mcinroy`,
  bijective on points) this is the surjectivity of `Spin(Q_ℂ) → SO(Q_ℂ)`. No black box file was
  written, since `Ψ` itself is not constructed.
* `hG : IsSemisimpleScheme (SL2C M)`: the dual-number Lie algebra of `G(ℝ)` is semisimple. Item
  72's `isSemisimple_so` would transport along `dΨ : Lie(G) ≅ so(Q)`, which needs `Ψ`.
* `hconn : ∀ g, Ψ_ℝ(ι g) ∈ O_Q(ℝ)°` ("whose real points map `SL_2(ℂ_n)` onto `O_Q(ℝ)°`").
* `hσ` for the Möbius `φ`. In `thm_arithmeticity`, `φ` and `ψ` are abstract homomorphisms
  `SL2Q M →* OQc (bigU M)`; `hσ` says `φ = σ ∘ ψ` for a continuous automorphism `σ` of
  `O_Q(ℝ)°`. For `φ = ψ` it holds with `σ = id` (`hσ_refl`, `thm_arithmeticity_psi`). For the
  Möbius `φ` it cannot be built in the workspace: there is no Möbius homomorphism
  `SL_2(Clf_q(ℚ)) → OQc (bigU M)` at all. `Mobius/IsometriesItem5.psl2EquivSO` is a bare
  `MulEquiv` (no continuity) `PSL_2(C_n) ≃* SO(Q')°` for the real Clifford algebra `C_n` and
  Tau Ceti's orthogonal group of `Q' = -|w|² + yz - x²` on `(ℝ^p × (ℝ × ℝ)) × ℝ`; to get `σ`
  one would need (1) the inclusion `SL_2(Clf_q(ℚ)) → SL_2(C_n)` (`γ_j = √d_j i_j`), (2) a
  continuous isomorphism `SO(Q')° ≃ₜ* OQc (bigU M)` (`Q' = -Q` after rescaling the `w`
  coordinates by `√d_j`, and the coordinate permutation `(w, y, z, x) ↦ (x, y, z, w)`), (3)
  continuity of `psl2EquivSO` and of its inverse, and (4) `σ := φ ∘ ψ⁻¹` with `ψ` bijective
  `PSL_2(ℝ-points) → O_Q(ℝ)°`, i.e. again `Ψ` and the kernel `{±1}`.

## Divergences

* The tex embeds `SL_2` in `GL(M_2(ℂ_n))` by left multiplication. Here `g` acts by left
  multiplication on `Clf_q^2` (one column of `M_2`), and the embedding is
  `g ↦ diag(L_g, (L_g⁻¹)ᵀ) ∈ SL_{2·2·2^m}` so that it lands in `SL_k` as `ClosedSubgroupScheme`
  requires (`det L_g = 1` is not proved; `det diag(L, L⁻ᵀ) = 1` is automatic). The integral
  structure is the lattice `Λ^2 ⊕ (Λ^2)^∨`, so `G(ℤ) = Phi_ℤ(SL_2(Clf(q_ℤ)))`, as in the tex.
* `q = q_M` is an arbitrary integral form (as elsewhere in the workspace).

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 73) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.DischargePsi

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders
open CliffAuto.Orders.ClosedUnderConj CliffAuto.BlackBox Matrix CliffordAlgebra

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- Row/column index `(i, S)` of `Clf_q(R)^2`: the basis vector `γ_S e_i`. -/
abbrev Ix (m : ℕ) : Type := Fin 2 × Finset (Fin m)

section LMat

variable {R : Type} [CommRing R]

theorem coord_add (x y : Clf (qR M R)) (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (x + y) s = (CFq.{0} M).coord R x s + (CFq.{0} M).coord R y s := by
  simp [CliffFamily.coord]

theorem coord_smul (r : R) (x : Clf (qR M R)) (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (r • x) s = r * (CFq.{0} M).coord R x s := by
  simp [CliffFamily.coord]

theorem coord_sum {α : Type} (T : Finset α) (x : α → Clf (qR M R)) (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (∑ a ∈ T, x a) s = ∑ a ∈ T, (CFq.{0} M).coord R (x a) s := by
  simp [CliffFamily.coord, Finsupp.finsetSum_apply]

theorem coord_γ (t s : Finset (Fin m)) :
    (CFq.{0} M).coord R ((CFq.{0} M).γ R t) s = if t = s then 1 else 0 := by
  rw [CliffFamily.coord, ← CliffFamily.γB_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem coord_mul_expand (a y : Clf (qR M R)) (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (a * y) s =
      ∑ t, (CFq.{0} M).coord R (a * (CFq.{0} M).γ R t) s * (CFq.{0} M).coord R y t := by
  conv_lhs => rw [← (CFq.{0} M).elt_coord R y]
  rw [CliffFamily.elt, Finset.mul_sum, coord_sum M]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm, coord_smul M, mul_comm]

/-- The matrix of left multiplication by `A ∈ M_2(Clf(q_R))` on `Clf(q_R)^2`, in the basis
`γ_S e_i`: entry `((i,S),(j,T))` is the `γ_S`-coordinate of `A_{ij} γ_T`. -/
noncomputable def lmat (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) : Matrix (Ix m) (Ix m) R :=
  Matrix.of fun p q => (CFq.{0} M).coord R (A p.1 q.1 * (CFq.{0} M).γ R q.2) p.2

theorem lmat_mul (A B : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    lmat M (A * B) = lmat M A * lmat M B := by
  ext ⟨i, s⟩ ⟨l, u⟩
  simp only [lmat, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [coord_sum M]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coord_mul_expand M]

theorem lmat_one : lmat M (1 : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) = 1 := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [lmat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j
  · subst h; simp [coord_γ, eq_comm]
  · simp [h, CliffFamily.coord]

/-- `lmat` as a monoid homomorphism. -/
noncomputable def lmatHom : Matrix (Fin 2) (Fin 2) (Clf (qR M R)) →* Matrix (Ix m) (Ix m) R where
  toFun := lmat M
  map_one' := lmat_one M
  map_mul' := lmat_mul M

theorem lmat_natural {S : Type} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    lmat M ((FW M f).mapMatrix A) = (lmat M A).map f := by
  ext p q
  simp only [lmat, Matrix.of_apply, Matrix.map_apply, RingHom.mapMatrix_apply]
  rw [← (CFq.{0} M).Fm_γ f q.2, ← CFq_Fm, ← map_mul, (CFq.{0} M).coord_Fm]
  rfl

end LMat


section Phi

variable {R : Type} [CommRing R]

/-- The matrix of `g ∈ SL_2(Clf(q_R))`. -/
abbrev gm (g : glgSL2Subgroup (qR M R)) : Matrix (Fin 2) (Fin 2) (Clf (qR M R)) :=
  ((g : glgGL2Submonoid (qR M R)) : Matrix (Fin 2) (Fin 2) (Clf (qR M R)))

theorem gm_mul (g h : glgSL2Subgroup (qR M R)) : gm M (g * h) = gm M g * gm M h := rfl

theorem gm_one : gm M (1 : glgSL2Subgroup (qR M R)) = 1 := rfl

theorem lmat_gm_mul_inv (g : glgSL2Subgroup (qR M R)) :
    lmat M (gm M g) * lmat M (gm M g⁻¹) = 1 := by
  rw [← lmat_mul, ← gm_mul, mul_inv_cancel, gm_one, lmat_one]

theorem lmat_gm_inv_mul (g : glgSL2Subgroup (qR M R)) :
    lmat M (gm M g⁻¹) * lmat M (gm M g) = 1 := by
  rw [← lmat_mul, ← gm_mul, inv_mul_cancel, gm_one, lmat_one]

/-- `g ↦ diag(L_g, (L_g⁻¹)ᵀ)`, `L_g` the left multiplication matrix (`lmat`). -/
noncomputable def bmat (g : glgSL2Subgroup (qR M R)) : Matrix (Ix m ⊕ Ix m) (Ix m ⊕ Ix m) R :=
  fromBlocks (lmat M (gm M g)) 0 0 (lmat M (gm M g⁻¹))ᵀ

/-- `bmat` as a monoid homomorphism. -/
noncomputable def bhom : glgSL2Subgroup (qR M R) →* Matrix (Ix m ⊕ Ix m) (Ix m ⊕ Ix m) R where
  toFun := bmat M
  map_one' := by simp [bmat, gm_one, lmat_one]
  map_mul' g h := by
    simp only [bmat, fromBlocks_multiply, _root_.mul_inv_rev, gm_mul, lmat_mul, Matrix.transpose_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- The size `k = 2 · 2 · 2^m` of the ambient `SL_k`. -/
abbrev kk (m : ℕ) : ℕ := Fintype.card (Ix m) + Fintype.card (Ix m)

/-- The identification `Ix ⊕ Ix ≃ Fin k`. -/
noncomputable def eIx (m : ℕ) : Ix m ⊕ Ix m ≃ Fin (kk m) :=
  (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv

/-- The embedding `SL_2(Clf(q_R)) → SL_k(R)`, `g ↦ diag(L_g, (L_g⁻¹)ᵀ)` reindexed by `eIx`. -/
noncomputable def Phi (R : Type) [CommRing R] : glgSL2Subgroup (qR M R) →* (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ :=
  (((reindexAlgEquiv R R (eIx m)).toRingEquiv.toMonoidHom).comp (bhom M)).toHomUnits

theorem Phi_val (g : glgSL2Subgroup (qR M R)) :
    ((Phi M R g : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) : Matrix (Fin (kk m)) (Fin (kk m)) R) =
      reindex (eIx m) (eIx m) (bmat M g) := rfl

theorem Phi_apply (g : glgSL2Subgroup (qR M R)) (x y : Ix m ⊕ Ix m) :
    ((Phi M R g : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) : Matrix (Fin (kk m)) (Fin (kk m)) R)
      (eIx m x) (eIx m y) = bmat M g x y := by
  rw [Phi_val, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Phi


section Equations

/-- The variable `X_a` as a natural function. -/
def npVar {ι : Type} (a : ι) : NatPoly.{0} ι := ⟨fun _ _ c => c a, fun _ _ _ _ _ _ => rfl⟩

/-- Difference of natural functions. -/
def npSub {ι : Type} (P Q : NatPoly.{0} ι) : NatPoly.{0} ι :=
  ⟨fun R _ c => P.toFun R c - Q.toFun R c, fun R S _ _ f c => by
    rw [map_sub, P.natural, Q.natural]⟩

/-- Precomposition with a map of variables. -/
def npComp {ι ι' : Type} (P : NatPoly.{0} ι') (p : ι' → ι) : NatPoly.{0} ι :=
  ⟨fun R _ c => P.toFun R (c ∘ p), fun R S _ _ f c => P.natural R S f (c ∘ p)⟩

/-- `X_{(1,1)}(e₁ ⊗ ·) X_{(2,2)}ᵀ - 1`, entry `(p, q)`: `Σ_r X_{p r} X'_{q r} - δ_{pq}`. -/
noncomputable def npInv (p q : Ix m) : NatPoly.{0} (Fin (kk m) × Fin (kk m)) :=
  ⟨fun R _ c => (∑ r, c (eIx m (.inl p), eIx m (.inl r)) * c (eIx m (.inr q), eIx m (.inr r))) -
      (if p = q then 1 else 0), fun R S _ _ f c => by
    simp only [map_sub, map_sum, map_mul]
    split_ifs <;> simp⟩

/-- The coordinates `(i, j, S) ↦ (row (i,S), column (j,∅))` of the first block: the
`γ_S`-coordinate of `A_{ij} = L_A(γ_∅ e_j)_i`. -/
noncomputable def p0 : Fin 2 × Fin 2 × Finset (Fin m) → Fin (kk m) × Fin (kk m) :=
  fun x => (eIx m (.inl (x.1, x.2.2)), eIx m (.inl (x.2.1, ∅)))

/-- The equations of `SL_2(Clf_q) ⊂ SL_k` (as natural functions of the entries `X_{ab}`):
(a) the off-diagonal blocks vanish; (b) the first block is the left multiplication matrix of
the `2 × 2` Clifford matrix `A` read off from its columns `(j, ∅)`; (c) `A` satisfies the
equations `sl2Polys` of `SL_2(Clf_q)` (`thm:group-schemes`); (d) first block times the
transpose of the second block is `1`. -/
noncomputable def sl2Eqns :=
  Sum.elim (fun pq : Ix m × Ix m => npVar (eIx m (.inl pq.1), eIx m (.inr pq.2))) <|
  Sum.elim (fun pq : Ix m × Ix m => npVar (eIx m (.inr pq.1), eIx m (.inl pq.2))) <|
  Sum.elim (fun pq : Ix m × Ix m => npSub (npVar (eIx m (.inl pq.1), eIx m (.inl pq.2)))
      ((ent.{0} M (p0 (m := m)) pq.1.1 pq.2.1 * NatElem.const pq.2.2).coordPoly pq.1.2)) <|
  Sum.elim (fun kk' => npComp (sl2Polys.{0} M kk') (p0 (m := m)))
    (fun pq : Ix m × Ix m => npInv pq.1 pq.2)

end Equations


section Scheme

variable (R : Type) [CommRing R]

theorem γ_empty' : (CFq.{0} M).γ R (∅ : Finset (Fin m)) = 1 := (CFq.{0} M).γ_empty R

theorem sl2Eqns_of_Phi (A : glgSL2Subgroup (qR M R)) (kk' : _) :
    (sl2Eqns M kk').toFun R (fun ij =>
      ((Phi M R A : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) : Matrix _ _ R) ij.1 ij.2) = 0 := by
  set c : Fin (kk m) × Fin (kk m) → R := fun ij =>
      ((Phi M R A : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) : Matrix _ _ R) ij.1 ij.2 with hcdef
  have hX : ∀ x y, c (eIx m x, eIx m y) = bmat M A x y := fun x y => Phi_apply M A x y
  have hc : c ∘ p0 = sl2Coord.{0} M (gm M A) := by
    funext ⟨i, j, u⟩
    simp only [Function.comp_apply, p0, hX, bmat, fromBlocks_apply₁₁, lmat, Matrix.of_apply,
      γ_empty', mul_one, sl2Coord]
  have hA : matOf.{0} M id (c ∘ p0) = gm M A := by rw [hc, matOf_sl2Coord]
  rcases kk' with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | kk' | ⟨p, q⟩
  · exact (hX _ _).trans (fromBlocks_apply₁₂ _ _ _ _ _ _)
  · exact (hX _ _).trans (fromBlocks_apply₂₁ _ _ _ _ _ _)
  · change c _ - (CFq.{0} M).coord R (matOf.{0} M id (c ∘ p0) p.1 q.1 * (CFq.{0} M).γ R q.2) p.2 = 0
    rw [hA, hX, sub_eq_zero]
    rfl
  · change (sl2Polys.{0} M kk').toFun R (c ∘ p0) = 0
    rw [hc]
    refine (sl2Polys_iff.{0} M R _).2 ?_ kk'
    rw [matOf_sl2Coord]
    exact (glgSL2Subgroup_mem_iff _).1 A.2
  · change (∑ r, c (eIx m (.inl p), eIx m (.inl r)) * c (eIx m (.inr q), eIx m (.inr r))) -
      (if p = q then 1 else 0) = 0
    simp only [hX, bmat, fromBlocks_apply₁₁, fromBlocks_apply₂₂, transpose_apply]
    rw [← Matrix.mul_apply, lmat_gm_mul_inv, Matrix.one_apply, sub_self]

theorem det_Phi (A : glgSL2Subgroup (qR M R)) :
    ((Phi M R A : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) :
      Matrix (Fin (kk m)) (Fin (kk m)) R).det = 1 := by
  rw [Phi_val, det_reindex_self, bmat, det_fromBlocks_zero₂₁, det_transpose, ← det_mul,
    lmat_gm_mul_inv, det_one]

theorem mem_range_Phi_iff (g : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) :
    g ∈ (Phi M R).range ↔ ((g : Matrix (Fin (kk m)) (Fin (kk m)) R).det = 1 ∧
      ∀ f ∈ Set.range (fun kk' => (sl2Eqns M kk').poly), MvPolynomial.eval₂ (Int.castRingHom R)
        (fun ij => (g : Matrix (Fin (kk m)) (Fin (kk m)) R) ij.1 ij.2) f = 0) := by
  simp only [Set.forall_mem_range, NatPoly.eval_poly]
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨det_Phi M R A, sl2Eqns_of_Phi M R A⟩
  · rintro ⟨-, hE⟩
    set c : Fin (kk m) × Fin (kk m) → R := fun ij =>
      (g : Matrix (Fin (kk m)) (Fin (kk m)) R) ij.1 ij.2 with hcdef
    have hA' : matOf.{0} M id (c ∘ p0) ∈ glgSL2 (qR M R) :=
      (sl2Polys_iff.{0} M R (c ∘ p0)).1 (fun kk' => hE (.inr (.inr (.inr (.inl kk')))))
    let A : glgSL2Subgroup (qR M R) :=
      ⟨⟨_, (glgGL2Submonoid_mem _).2 hA'.1⟩, (glgSL2Subgroup_mem_iff _).2 hA'⟩
    have h11 : ∀ p q, c (eIx m (.inl p), eIx m (.inl q)) = lmat M (gm M A) p q := by
      intro p q
      have h := hE (.inr (.inr (.inl (p, q))))
      change c _ - (CFq.{0} M).coord R (matOf.{0} M id (c ∘ p0) p.1 q.1 *
        (CFq.{0} M).γ R q.2) p.2 = 0 at h
      rw [sub_eq_zero] at h
      exact h
    let X₂ : Matrix (Ix m) (Ix m) R := Matrix.of fun p q => c (eIx m (.inr p), eIx m (.inr q))
    have hd : lmat M (gm M A) * X₂ᵀ = 1 := by
      ext p q
      have h := hE (.inr (.inr (.inr (.inr (p, q)))))
      change (∑ r, c (eIx m (.inl p), eIx m (.inl r)) * c (eIx m (.inr q), eIx m (.inr r))) -
        (if p = q then 1 else 0) = 0 at h
      simp only [h11] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [X₂, sub_eq_zero] using h
    have h22 : X₂ᵀ = lmat M (gm M A⁻¹) := by
      calc X₂ᵀ = (lmat M (gm M A⁻¹) * lmat M (gm M A)) * X₂ᵀ := by
            rw [lmat_gm_inv_mul, Matrix.one_mul]
        _ = lmat M (gm M A⁻¹) := by rw [Matrix.mul_assoc, hd, Matrix.mul_one]
    refine ⟨A, Units.ext ?_⟩
    ext a b
    obtain ⟨x, rfl⟩ := (eIx m).surjective a
    obtain ⟨y, rfl⟩ := (eIx m).surjective b
    rw [Phi_apply]
    rcases x with p | p <;> rcases y with q | q
    · exact (h11 p q).symm
    · exact (hE (.inl (p, q))).symm
    · exact (hE (.inr (.inl (p, q)))).symm
    · change (lmat M (gm M A⁻¹))ᵀ p q = X₂ p q
      rw [← h22]
      rfl

/-- **`SL_2(Clf_q)` as a closed `ℤ`-subgroup scheme of `SL_k`**, `k = 4 · 2^m`: its `R`-points
are the matrices `diag(L_g, (L_g⁻¹)ᵀ)` (`Phi`), `L_g` the matrix of left multiplication by
`g ∈ SL_2(Clf(q_R))` on `Clf(q_R)^2`, cut out by `sl2Eqns`. -/
noncomputable def SL2C : ClosedSubgroupScheme (kk m) where
  eqns := Set.range fun kk' => (sl2Eqns M kk').poly
  pts R _ := (Phi M R).range
  mem_pts R _ g := mem_range_Phi_iff M R g

theorem Phi_injective : Function.Injective (Phi M R) := by
  intro A B h
  have hA : ∀ i j, gm M A i j = gm M B i j := by
    intro i j
    rw [← (CFq.{0} M).elt_coord R (gm M A i j), ← (CFq.{0} M).elt_coord R (gm M B i j)]
    congr 1
    funext u
    have := congrArg (fun g : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ =>
      (g : Matrix _ _ R) (eIx m (.inl (i, u))) (eIx m (.inl (j, ∅)))) h
    simp only [Phi_apply, bmat, fromBlocks_apply₁₁, lmat, Matrix.of_apply,
      γ_empty', mul_one] at this
    exact this
  exact Subtype.ext (Subtype.ext (Matrix.ext hA))

end Scheme


section Iota

theorem Phi_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : glgSL2Subgroup (qR M R)) :
    f.mapMatrix ((Phi M R A : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) :
      Matrix (Fin (kk m)) (Fin (kk m)) R) =
      ((Phi M S (sl2Map M f A) : (Matrix (Fin (kk m)) (Fin (kk m)) S)ˣ) :
        Matrix (Fin (kk m)) (Fin (kk m)) S) := by
  have h1 : gm M (sl2Map M f A) = (FW M f).mapMatrix (gm M A) := rfl
  have h2 : gm M (sl2Map M f A)⁻¹ = (FW M f).mapMatrix (gm M A⁻¹) := by
    rw [← map_inv]; rfl
  ext a b
  obtain ⟨x, rfl⟩ := (eIx m).surjective a
  obtain ⟨y, rfl⟩ := (eIx m).surjective b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Phi_apply, Phi_apply]
  simp only [bmat, h1, h2, lmat_natural]
  rcases x with p | p <;> rcases y with q | q <;> simp

theorem sl2Map_comp_apply {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (f₂ : S →+* T) (A : glgSL2Subgroup (qR M R)) :
    sl2Map M (f₂.comp f) A = sl2Map M f₂ (sl2Map M f A) := by
  refine Subtype.ext (Subtype.ext ?_)
  ext i j
  exact FW_comp M f f₂ _

/-- `ι : SL_2(Clf_q(ℚ)) → G(ℝ)`, `g ↦ Phi_ℝ(g)` (base change `ℚ → ℝ`, then `Phi`), for
`G = SL2C M`. -/
noncomputable def iota : SL2Q M →* (SL2C M).pts ℝ :=
  (Phi M ℝ).rangeRestrict.comp (sl2Map M (algebraMap ℚ ℝ))

theorem iota_val (g : SL2Q M) :
    ((iota M g : (SL2C M).pts ℝ) : (Matrix (Fin (kk m)) (Fin (kk m)) ℝ)ˣ) =
      Phi M ℝ (sl2Map M (algebraMap ℚ ℝ) g) := rfl

theorem mem_intPoints_iff (x : (SL2C M).pts ℝ) :
    x ∈ (SL2C M).intPoints ↔ ∃ A : glgSL2Subgroup (qR M ℤ),
      Phi M ℝ (sl2Map M (Int.castRingHom ℝ) A) = x := by
  change (x : (Matrix (Fin (kk m)) (Fin (kk m)) ℝ)ˣ) ∈ ((Phi M ℤ).range).map _ ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨A, rfl⟩, h⟩
    refine ⟨A, ?_⟩
    rw [← h]
    exact Units.ext (Phi_natural M (Int.castRingHom ℝ) A).symm
  · rintro ⟨A, h⟩
    refine ⟨_, ⟨A, rfl⟩, ?_⟩
    rw [← h]
    exact Units.ext (Phi_natural M (Int.castRingHom ℝ) A)

/-- `Int.cast ℤ → ℚ` is injective on `Clf` (coordinates). -/
theorem FW_int_injective : Function.Injective (FW M (Int.castRingHom ℚ)) := by
  intro x y h
  apply (CFq.{0} M).coord_injective ℤ
  have := congrArg ((CFq.{0} M).coord ℚ) h
  rw [← CFq_Fm, (CFq.{0} M).coord_Fm, (CFq.{0} M).coord_Fm] at this
  funext s
  exact Int.cast_injective (congrFun this s)

/-- A rational `SL_2` matrix with entries in `Λ` comes from `SL_2(Clf(q_ℤ))`. -/
theorem exists_int_of_mem_lam (g : SL2Q M) (hg : ∀ i j, jQ M g i j ∈ Lam M) :
    ∃ A : glgSL2Subgroup (qR M ℤ), sl2Map M (Int.castRingHom ℚ) A = g := by
  choose a ha using fun i j => RingHom.mem_range.1 (hg i j)
  let a' : Matrix (Fin 2) (Fin 2) (Clf (qR M ℤ)) := Matrix.of a
  have hga : (FW M (Int.castRingHom ℚ)).mapMatrix a' = gm M g := by
    ext i j; exact ha i j
  have hmem : a' ∈ glgSL2 (qR M ℤ) := by
    rw [← matOf_sl2Coord.{0} M a']
    refine (sl2Polys_iff.{0} M ℤ _).1 fun kk' => ?_
    have hq : (sl2Polys.{0} M kk').toFun ℚ (sl2Coord.{0} M (gm M g)) = 0 := by
      refine (sl2Polys_iff.{0} M ℚ _).2 ?_ kk'
      rw [matOf_sl2Coord]
      exact (glgSL2Subgroup_mem_iff _).1 g.2
    rw [← hga, sl2Coord_natural, ← (sl2Polys.{0} M kk').natural] at hq
    simpa using hq
  refine ⟨⟨⟨a', (glgGL2Submonoid_mem _).2 hmem.1⟩, (glgSL2Subgroup_mem_iff _).2 hmem⟩, ?_⟩
  exact Subtype.ext (Subtype.ext hga)

theorem algebraMap_comp_intCast : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
  RingHom.ext_int _ _

/-- **`hι` discharged**: `ι(SL_2(Λ)) = G(ℤ)` for `G = SL2C M`. -/
theorem iota_map_sl2Lam : (sl2Of M (Lam M)).map (iota M) = (SL2C M).intPoints := by
  ext x
  rw [Subgroup.mem_map, mem_intPoints_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨A, rfl⟩ := exists_int_of_mem_lam M g hg.1
    refine ⟨A, ?_⟩
    rw [iota_val, ← sl2Map_comp_apply, algebraMap_comp_intCast]
  · rintro ⟨A, hA⟩
    refine ⟨sl2Map M (Int.castRingHom ℚ) A, ⟨fun i j => ⟨gm M A i j, rfl⟩, fun i j => ?_⟩, ?_⟩
    · rw [← map_inv]
      exact ⟨gm M A⁻¹ i j, rfl⟩
    · apply Subtype.ext
      rw [iota_val, ← sl2Map_comp_apply, algebraMap_comp_intCast, hA]

end Iota


section Packaged

open SOSemisimple FromBlackBoxes MeasureTheory

/-- `ψ = Ψ_ℝ ∘ ι`, corestricted to `O_Q(ℝ)°` (given that it lands there, `hconn`). -/
noncomputable def psiOf (Ψ : QHom (SL2C M) (SOQ (bigU M)))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M)) : SL2Q M →* OQc (bigU M) :=
  ((Ψ.map ℝ).comp (iota M)).codRestrict (OQc (bigU M)) hconn

theorem psiOf_spec (Ψ : QHom (SL2C M) (SOQ (bigU M)))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M)) (g : SL2Q M) :
    ((psiOf M Ψ hconn g : OQc (bigU M)) : (SOQ (bigU M)).pts ℝ) = Ψ.map ℝ (iota M g) := rfl

/-- `hσ` for `φ = ψ` (with `σ = id`). -/
theorem hσ_refl (ψ : SL2Q M →* OQc (bigU M)) :
    ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (ψ g) = ψ g :=
  ⟨ContinuousMulEquiv.refl _, fun _ => rfl⟩

/-- `thm:arithmeticity` (semisimple form, `SOSemisimple.thm_arithmeticity_ss'`) with `G`, `ι`,
`hι`, `hψ` discharged: `G = SL2C M`, `ι = iota M`, `ψ = psiOf M Ψ hconn`. Remaining: `hσ` for
the given `φ`, and `Ψ`, `hΨ`, `hG`, `hconn`. -/
theorem thm_arithmeticity_SL2C (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (Ψ : QHom (SL2C M) (SOQ (bigU M))) (hΨ : Ψ.IsSurjective)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M Ψ hconn g) = φ g)
    (hM : (M + Mᵀ).det ≠ 0) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map φ) :=
  thm_arithmeticity_ss' M hMorrisBB O hO hOs Γ hΓ φ (psiOf M Ψ hconn) hσ (SL2C M) hG Ψ hΨ
    (iota M) (iota_map_sl2Lam M) (psiOf_spec M Ψ hconn) hM

/-- The same for `φ = ψ`: `ψ(Γ)` is a (semisimple) arithmetic subgroup of `O_Q(ℝ)°`; `hσ` is
not needed. -/
theorem thm_arithmeticity_psi (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (Ψ : QHom (SL2C M) (SOQ (bigU M))) (hΨ : Ψ.IsSurjective)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M))
    (hM : (M + Mᵀ).det ≠ 0) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map (psiOf M Ψ hconn)) :=
  thm_arithmeticity_SL2C M hMorrisBB O hO hOs Γ hΓ Ψ hΨ hG hconn _ (hσ_refl M _) hM

/-- `thm:arithmeticity-main`, discreteness, with `G, ι, hι, hψ` discharged. -/
theorem arithmeticity_main_discrete_SL2C (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (Ψ : QHom (SL2C M) (SOQ (bigU M))) (hΨ : Ψ.IsSurjective)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M Ψ hconn g) = φ g)
    (hM : (M + Mᵀ).det ≠ 0) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU M))) : Set (OQc (bigU M))) :=
  arithmeticity_main_discrete' M hMorrisBB hBHC O hO hOs Γ hΓ φ (psiOf M Ψ hconn) hσ (SL2C M)
    hG Ψ hΨ (iota M) (iota_map_sl2Lam M) (psiOf_spec M Ψ hconn) hM

set_option synthInstance.maxHeartbeats 200000 in
/-- Proper discontinuity, with `G, ι, hι, hψ` discharged. -/
theorem arithmeticity_main_properlyDiscontinuous_SL2C (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (Ψ : QHom (SL2C M) (SOQ (bigU M))) (hΨ : Ψ.IsSurjective)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M Ψ hconn g) = φ g)
    (hM : (M + Mᵀ).det ≠ 0)
    (K : Subgroup (OQc (bigU M))) (hK : IsCompact (K : Set (OQc (bigU M)))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M)) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous' M hMorrisBB hBHC O hO hOs Γ hΓ φ (psiOf M Ψ hconn)
    hσ (SL2C M) hG Ψ hΨ (iota M) (iota_map_sl2Lam M) (psiOf_spec M Ψ hconn) hM K hK

set_option synthInstance.maxHeartbeats 200000 in
/-- Discrete orbits on `O_Q(ℝ)°/K`, with `G, ι, hι, hψ` discharged. -/
theorem arithmeticity_main_orbit_isDiscrete_SL2C (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (Ψ : QHom (SL2C M) (SOQ (bigU M))) (hΨ : Ψ.IsSurjective)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M Ψ hconn g) = φ g)
    (hM : (M + Mᵀ).det ≠ 0)
    (K : Subgroup (OQc (bigU M))) [T2Space (OQc (bigU M) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU M) ⧸ K)] (hK : IsCompact (K : Set (OQc (bigU M))))
    (x : OQc (bigU M) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  arithmeticity_main_orbit_isDiscrete' M hMorrisBB hBHC O hO hOs Γ hΓ φ (psiOf M Ψ hconn)
    hσ (SL2C M) hG Ψ hΨ (iota M) (iota_map_sl2Lam M) (psiOf_spec M Ψ hconn) hM K hK x

/-- Finite volume, with `G, ι, hι, hψ` discharged. -/
theorem arithmeticity_main_finiteVolume_SL2C (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (Ψ : QHom (SL2C M) (SOQ (bigU M))) (hΨ : Ψ.IsSurjective)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, Ψ.map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M Ψ hconn g) = φ g)
    (hM : (M + Mᵀ).det ≠ 0)
    (K : Subgroup (OQc (bigU M)))
    [MeasurableSpace (OQc (bigU M))] [BorelSpace (OQc (bigU M))]
    (ν : Measure (OQc (bigU M))) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (OQc (bigU M)) ν]
    [MeasurableConstSMul (Γ.map φ) (OQc (bigU M))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (OQc (bigU M)))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (OQc (bigU M)) ν] :
    IsFiniteMeasure (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) K)) :=
  arithmeticity_main_finiteVolume' M hMorrisBB hBHC O hO hOs Γ hΓ φ (psiOf M Ψ hconn) hσ
    (SL2C M) hG Ψ hΨ (iota M) (iota_map_sl2Lam M) (psiOf_spec M Ψ hconn) hM K ν μ

end Packaged


end CliffAuto.Arithmeticity.DischargePsi
