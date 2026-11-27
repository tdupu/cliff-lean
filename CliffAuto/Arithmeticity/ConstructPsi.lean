import CliffAuto.Arithmeticity.DischargePsi
import CliffAuto.Clifford.SpinGroupBridge
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Surjectivity
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

/-!
# `thm:arithmeticity`: constructing `Ψ = ρ ∘ ψ` (NIGHT-QUEUE item 77)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, proof of
`thm:arithmeticity` (theorem at line 4322), "The case `𝒪 = Λ`": "`ψ` is a surjective
homomorphism defined over `ℚ`", `ψ` being the composite of the McInroy isomorphism
`SL_2(Clf_q) ≅ Spin_Q` (`thm:mcinroy`) with the vector representation `Spin_Q → SO_Q`,
`ρ(z) : w ↦ z w z^*`.

Item 73 (`DischargePsi.lean`) reduced the arithmeticity theorems to a `ℚ`-homomorphism
`Ψ : QHom (SL2C M) (SOQ (bigU M))` with `hΨ` (surjective on `ℂ`-points), `hG`, `hconn` and `hσ`.
This file constructs `Ψ` and proves `hΨ`. No black box is introduced.

## Main declarations

* `readoff`, `rho M A : W_Q →ₗ W_Q`: `ρ_A(v) = readoff(A · M_v · A^τ)` (`M_v = glgMx v ∈ X`);
  `rho_spec`, `rho_mul`, `rho_one`; **`ι_rho`**: `ι(ρ_A v) = ψ(A) ι(v) ψ(A)^*`, so `ρ_A` is the
  vector representation of `z = ψ(A) ∈ Spin(Q_R)`; `glgQ_rho`: `ρ_A` preserves `Q` (from
  `z z^* = z^* z = 1`), over every commutative ring `R`.
* `eVec`: the coordinates `((w, (y, z)), x) ↦ (x, y, z, w)` of `bigU`, with
  `Q(eVec v) = -glgQ(v) = x² - yz + q(w)` (`quad_eVec`); `rhoMat M A`, the matrix of `ρ_A`;
  `rhoMat_qequiv` (`ρ_A ∈ O_Q(R)`), `rhoMat_natural` (naturality in `R`).
* **Key lemma `det_rhoMat`**: for every commutative `ℚ`-algebra `R` and `A ∈ SL_2(Clf(q_R))`,
  `det ρ_A = 1`, i.e. `Spin_Q(R) → O_Q(R)` lands in `SO_Q(R)`. There is no Cartan–Dieudonné
  over `R`; the argument is uniform: (1) `e = det ρ_A` has `e² = 1` because `ρ_A` is orthogonal
  for a form whose Gram determinant `-2 det(M + Mᵀ)` is a unit (`det_sq_eq_one`); (2) for every
  prime `P ⊂ R`, naturality and the field case over `K = Frac(R/P)` give `e ≡ 1 (mod P)`, so
  `e - 1` is nilpotent; (3) `(e - 1)(e + 1) = 0` with `e + 1 = 2 + (e - 1)` a unit gives `e = 1`.
  The field case `det_rho_field` uses `glgSpin = spinGroup` (`SpinGroupBridge`, needs `Q_K`
  nondegenerate: `glgQ_nondegenerate`, and a unit value: `glgQ_isUnit`) and Tau Ceti's
  `spinToSpecialOrthogonal` (`det` of an even Lipschitz element is `1`).
* `rhoNP`: the entries of `ρ` as natural functions (`NatPoly`) of the entries of `SL_k`, hence
  integral polynomials (Yoneda, `NatPoly.eval_poly`).
* **`Psi M hM : QHom (SL2C M) (SOQ (bigU M))`**, `Psi_spec`, `Psi_map_apply`.
* **`Psi_isSurjective`** (`hΨ`): via Tau Ceti's `spinToSpecialOrthogonal_surjective` over the
  algebraically closed `ℂ` (`rhoSO_surjective`).
* `thm_arithmeticity_Psi`, `thm_arithmeticity_Psi_psi`, `arithmeticity_main_discrete_Psi`,
  `arithmeticity_main_properlyDiscontinuous_Psi`, `arithmeticity_main_orbit_isDiscrete_Psi`,
  `arithmeticity_main_finiteVolume_Psi`: the item-73 theorems with `Ψ` and `hΨ` discharged.

## What remains (explicit hypotheses of the `*_Psi` theorems)

* The black boxes `MorrisCommensurableImage` (and `BorelHarishChandra` for the corollaries).
* `hM : det(M + Mᵀ) ≠ 0` (`q` nondegenerate over `ℚ`; true for the paper's positive definite `q`).
* `hG : IsSemisimpleScheme (SL2C M)`: not discharged. The route is `dΨ : Lie(SL2C) ≅ so(B)`
  (then `SOSemisimple.isSemisimple_so`). `dρ(B)(M) = B M + M B^τ` is a Lie algebra map by a
  direct identity, but the identification of `schemeLieSet (SL2C M)` (dual-number points), the
  injectivity of `dΨ` (kernel `μ₂` étale) and its surjectivity onto `so(B)` are not formalized.
* `hconn : ∀ g, Ψ_ℝ(ι g) ∈ O_Q(ℝ)°`: not discharged. It needs the real topology of `SO_Q(ℝ)`
  (spinor norm / time orientation), proved in `Mobius/IsometriesItem5.lean` only for
  `q = sumSq`; transporting it to a general positive definite `q_M` (a real change of basis
  compatible with `ψ`) is not done.
* `hσ` for the Möbius `φ` (see `DischargePsi.lean`); for `φ = ψ` it is not needed
  (`thm_arithmeticity_Psi_psi`).

## Divergences

* `Ψ` is built for every integral `M` with `det(M + Mᵀ) ≠ 0`, a hypothesis of the construction
  (it is used for `det ρ = 1`). The paper's `q` is diagonal positive definite.
* Matrices of `SO_Q` are written in the coordinates `(x, y, z, x_1, …, x_m)` of `bigU`, where
  `Q = x² - yz + q`; the workspace's Clifford form `glgQ` on `W_Q` is `-Q` (`quad_eVec`), and
  `SO(Q) = SO(-Q)`.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 77) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.ConstructPsi

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.BlackBox Matrix CliffordAlgebra

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- `W_Q = R^m ⊕ Rf ⊕ Rg ⊕ Re`, points `((w, (y, z)), x)`. -/
abbrev WQ (m : ℕ) (R : Type) := ((Fin m → R) × (R × R)) × R

section Rho

variable {R : Type} [CommRing R]

theorem glgQ_apply (v : WQ m R) :
    glgQ (qR M R) v = -(v.2 * v.2 - v.1.2.1 * v.1.2.2 + qR M R v.1.1) := by
  simp only [glgQ, EquivEven.Q'_apply, _root_.neg_apply, bott1Form_apply]
  ring

theorem coord_clfι (w : Fin m → R) (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (clfι (qR M R) w) s = ∑ i, w i * (if {i} = s then 1 else 0) := by
  have hw : w = ∑ i, w i • (Pi.basisFun R (Fin m)) i := ((Pi.basisFun R (Fin m)).sum_repr w).symm
  conv_lhs => rw [hw]
  rw [map_sum, coord_sum M]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, coord_smul M]
  have : clfι (qR M R) ((Pi.basisFun R (Fin m)) i) = (CFq.{0} M).γ R {i} :=
    ((CFq.{0} M).γ_singleton R i).symm
  rw [this, coord_γ M]

theorem coord_clfι_single (w : Fin m → R) (j : Fin m) :
    (CFq.{0} M).coord R (clfι (qR M R) w) {j} = w j := by
  rw [coord_clfι]
  simp [Finset.singleton_inj]

theorem coord_clfι_empty (w : Fin m → R) :
    (CFq.{0} M).coord R (clfι (qR M R) w) ∅ = 0 := by
  rw [coord_clfι]
  simp

theorem coord_clfι_fun (w : Fin m → R) :
    (fun i => (CFq.{0} M).coord R (clfι (qR M R) w) {i}) = w :=
  funext fun j => coord_clfι_single M w j

theorem coord_alg (r : R) (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (algebraMap R (Clf (qR M R)) r) s = if s = ∅ then r else 0 :=
  (CFq.{0} M).coord_algebraMap R r s

/-- Read off `m ∈ W_Q` from a matrix `(p v; s p̄)`, `p = -x + w`. -/
noncomputable def readoff (N : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) : WQ m R :=
  ((fun i => (CFq.{0} M).coord R (N 0 0) {i},
    ((CFq.{0} M).coord R (N 0 1) ∅, (CFq.{0} M).coord R (N 1 0) ∅)),
    -(CFq.{0} M).coord R (N 0 0) ∅)

theorem readoff_glgMx (v : WQ m R) : readoff M (glgMx (q := qR M R) v) = v := by
  simp only [readoff, glgMx, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, coord_add M, coord_alg M]
  simp [coord_clfι_fun M, coord_clfι_empty M]

theorem glgMx_readoff {N : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hN : N ∈ glgX (qR M R)) :
    glgMx (readoff M N) = N := by
  obtain ⟨p, hp, v, s, rfl⟩ := (glgX_mem_iff _ N).1 hN
  obtain ⟨r, w, rfl⟩ := (mem_Vec_iff _ p).1 hp
  have hw : (fun i => (CFq.{0} M).coord R (algebraMap R (Clf (qR M R)) r + clfι (qR M R) w) {i})
      = w := by
    funext i; rw [coord_add M, coord_alg M, coord_clfι_single M]; simp
  have h0 : (CFq.{0} M).coord R (algebraMap R (Clf (qR M R)) r + clfι (qR M R) w) ∅ = r := by
    rw [coord_add M, coord_alg M, coord_clfι_empty M]; simp
  have h1 : ∀ t : R, (CFq.{0} M).coord R (algebraMap R (Clf (qR M R)) t) ∅ = t := fun t => by
    rw [coord_alg M]; simp
  simp only [readoff, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, hw, h0, h1, glgMx, neg_neg]

theorem glgMx_add (a b : WQ m R) :
    glgMx (q := qR M R) (a + b) = glgMx (q := qR M R) a + glgMx (q := qR M R) b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [glgMx, map_add] <;> abel

theorem glgMx_smul (r : R) (a : WQ m R) :
    glgMx (q := qR M R) (r • a) = r • glgMx (q := qR M R) a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glgMx, smul_add, map_smul, Algebra.algebraMap_eq_smul_one, smul_smul]

theorem readoff_add (N N' : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    readoff M (N + N') = readoff M N + readoff M N' := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)) ?_ <;>
    simp [readoff, Matrix.add_apply, coord_add M, add_comm]

theorem readoff_smul (r : R) (N : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    readoff M (r • N) = r • readoff M N := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)) ?_ <;>
    simp [readoff, Matrix.smul_apply, coord_smul M]

/-- `ρ_A(v) = readoff(A · M_v · A^τ)`: the vector representation in matrix form. -/
noncomputable def rho (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) : WQ m R →ₗ[R] WQ m R where
  toFun v := readoff M (A * glgMx v * matTau (qR M R) A)
  map_add' a b := by rw [glgMx_add, mul_add, add_mul, readoff_add]
  map_smul' r a := by
    rw [glgMx_smul, Matrix.mul_smul, Matrix.smul_mul, readoff_smul]; rfl

theorem rho_apply (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) (v : WQ m R) :
    rho M A v = readoff M (A * glgMx v * matTau (qR M R) A) := rfl

/-- `A X A^τ ⊆ X`. -/
def PresX (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) : Prop :=
  ∀ N ∈ glgX (qR M R), A * N * matTau (qR M R) A ∈ glgX (qR M R)

theorem presX_of_mem {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hA : A ∈ glgGL2 (qR M R)) :
    PresX M A :=
  ((glgGL2_iff _ A).1 hA).2

theorem rho_spec {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hA : PresX M A) (v : WQ m R) :
    glgMx (rho M A v) = A * glgMx v * matTau (qR M R) A :=
  glgMx_readoff M (hA _ (glgMx_mem v))

theorem rho_one (v : WQ m R) : rho M 1 v = v := by
  rw [rho_apply, glg_matTau_one, Matrix.one_mul, Matrix.mul_one, readoff_glgMx]

theorem rho_mul (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R)))
    {B : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hB : PresX M B) (v : WQ m R) :
    rho M (A * B) v = rho M A (rho M B v) := by
  rw [rho_apply, rho_apply, rho_spec M hB, glg_matTau_mul]
  simp only [Matrix.mul_assoc]

theorem ι_rho {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hA : PresX M A) (v : WQ m R) :
    ι (glgQ (qR M R)) (rho M A v) =
      glgPsiC (qR M R) A * ι (glgQ (qR M R)) v * reverse (glgPsiC (qR M R) A) := by
  apply glg_cancel_e (q := qR M R)
  rw [← glgPsiC_Mx, rho_spec M hA, glgPsiC_mul, glgPsiC_mul, glgPsiC_Mx, mul_assoc,
    mul_assoc, glgPsiC_tau]
  simp only [mul_assoc]

theorem glgQ_rho {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hA : A ∈ glgSL2 (qR M R))
    (v : WQ m R) : glgQ (qR M R) (rho M A v) = glgQ (qR M R) v := by
  set z := glgPsiC (qR M R) A
  have hz : z ∈ glgSpin (glgQ (qR M R)) := (glgPsiC_mem_spin_iff A).2 hA
  have h1 : z * reverse z = 1 := hz.2.2.1
  have := glg_cliffordAlgebra_finite (Qm := glgQ (qR M R))
  have h2 : reverse z * z = 1 := mul_eq_one_symm_of_finite (R := R) h1
  apply glg_algebraMap_injective (Qm := glgQ (qR M R))
  rw [← ι_sq_scalar, ← ι_sq_scalar, ι_rho M (presX_of_mem M hA.1)]
  calc z * ι (glgQ (qR M R)) v * reverse z * (z * ι (glgQ (qR M R)) v * reverse z)
      = z * ι (glgQ (qR M R)) v * (reverse z * z) * ι (glgQ (qR M R)) v * reverse z := by
        simp only [mul_assoc]
    _ = z * (ι (glgQ (qR M R)) v * ι (glgQ (qR M R)) v) * reverse z := by
        rw [h2, mul_one, mul_assoc z]
    _ = algebraMap R _ (glgQ (qR M R) v) * (z * reverse z) := by
        rw [ι_sq_scalar, ← Algebra.commutes, mul_assoc]
    _ = _ := by rw [h1, mul_one, ι_sq_scalar]

end Rho

section Mat

open CliffAuto.Arithmeticity

variable {R : Type} [CommRing R]

theorem c0 : (Fin.castAdd m (0 : Fin 3) : Fin (3 + m)) = 0 := Fin.ext (by simp)
theorem c1 : (Fin.castAdd m (1 : Fin 3) : Fin (3 + m)) = 1 := Fin.ext (by
  show 1 = 1 % (3 + m); exact (Nat.mod_eq_of_lt (by omega)).symm)
theorem c2 : (Fin.castAdd m (2 : Fin 3) : Fin (3 + m)) = 2 := Fin.ext (by
  show 2 = 2 % (3 + m); exact (Nat.mod_eq_of_lt (by omega)).symm)

/-- Coordinates `(x, y, z, x_1, …, x_m)` of `((w, (y, z)), x) ∈ W_Q`, as in `bigU`. -/
noncomputable def eVec : WQ m R ≃ₗ[R] (Fin (3 + m) → R) where
  toFun v := Fin.append ![v.2, v.1.2.1, v.1.2.2] v.1.1
  invFun x := ((fun i => x (Fin.natAdd 3 i), (x (Fin.castAdd m 1), x (Fin.castAdd m 2))),
    x (Fin.castAdd m 0))
  map_add' a b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' r a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> simp [Fin.append_left]
    · simp [Fin.append_right]
  left_inv v := by simp [Fin.append_left, Fin.append_right]
  right_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> simp [Fin.append_left]
    · simp [Fin.append_right]

theorem eVec_apply (v : WQ m R) : eVec v = Fin.append ![v.2, v.1.2.1, v.1.2.2] v.1.1 := rfl

theorem quad_eVec (v : WQ m R) :
    eVec v ⬝ᵥ (bigU M).map (Int.cast : ℤ → R) *ᵥ eVec v = -glgQ (qR M R) v := by
  rw [bigU_quad, glgQ_apply, ← c0, ← c1, ← c2]
  simp only [eVec_apply, Fin.append_left, Fin.append_right]
  simp
  ring

/-- The matrix of `ρ_A` in the coordinates `eVec`. -/
noncomputable def rhoMat (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    Matrix (Fin (3 + m)) (Fin (3 + m)) R :=
  LinearMap.toMatrix' ((eVec : WQ m R ≃ₗ[R] _).toLinearMap ∘ₗ rho M A ∘ₗ
    (eVec : WQ m R ≃ₗ[R] _).symm.toLinearMap)

theorem rhoMat_mulVec (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) (x : Fin (3 + m) → R) :
    rhoMat M A *ᵥ x = eVec (rho M A (eVec.symm x)) := by
  rw [rhoMat, LinearMap.toMatrix'_mulVec]; rfl

theorem rhoMat_one : rhoMat M (1 : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) = 1 := by
  have : ((eVec : WQ m R ≃ₗ[R] _).toLinearMap ∘ₗ rho M 1 ∘ₗ
      (eVec : WQ m R ≃ₗ[R] _).symm.toLinearMap) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [rho_one]
  rw [rhoMat, this, LinearMap.toMatrix'_id]

theorem rhoMat_mul (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R)))
    {B : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hB : PresX M B) :
    rhoMat M (A * B) = rhoMat M A * rhoMat M B := by
  rw [rhoMat, rhoMat, rhoMat, ← LinearMap.toMatrix'_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [rho_mul M A hB]

theorem rhoMat_det (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    (rhoMat M A).det = LinearMap.det (rho M A) := by
  rw [rhoMat, LinearMap.det_toMatrix', LinearMap.det_conj]

theorem rhoMat_qequiv {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))} (hA : A ∈ glgSL2 (qR M R)) :
    QEquiv ((rhoMat M A)ᵀ * (bigU M).map (Int.cast : ℤ → R) * rhoMat M A)
      ((bigU M).map (Int.cast : ℤ → R)) := by
  refine (qequiv_iff_preserves _ _).2 fun x => ?_
  rw [rhoMat_mulVec]
  obtain ⟨v, rfl⟩ := (eVec : WQ m R ≃ₗ[R] _).surjective x
  rw [LinearEquiv.symm_apply_apply, quad_eVec, quad_eVec, glgQ_rho M hA]

end Mat

section Natural

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem FW_alg (r : R) : FW M f (algebraMap R (Clf (qR M R)) r) = algebraMap S _ (f r) :=
  cliffMap_algebraMap _ _ r

theorem FW_clfι (w : Fin m → R) : FW M f (clfι (qR M R) w) = clfι (qR M S) (f ∘ w) :=
  cliffMap_ι _ _ w

theorem FW_bar (x : Clf (qR M R)) : FW M f (bar (qR M R) x) = bar (qR M S) (FW M f x) := by
  simp only [bar_apply, FW, cliffMap_involute, cliffMap_reverse]

theorem glgMx_natural (v : WQ m R) :
    glgMx (q := qR M S) (gQ f v) = (FW M f).mapMatrix (glgMx (q := qR M R) v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glgMx, gQ_apply, g1_apply, FW_alg, FW_clfι, FW_bar, map_add, map_neg]

theorem matTau_natural (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    matTau (qR M S) ((FW M f).mapMatrix A) = (FW M f).mapMatrix (matTau (qR M R) A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matTau, FW_bar]

theorem readoff_natural (N : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    readoff M ((FW M f).mapMatrix N) = gQ f (readoff M N) := by
  have h : ∀ (x : Clf (qR M R)) (s : Finset (Fin m)),
      (CFq.{0} M).coord S (FW M f x) s = f ((CFq.{0} M).coord R x s) := fun x s => by
    rw [← CFq_Fm, (CFq.{0} M).coord_Fm]; rfl
  simp only [readoff, RingHom.mapMatrix_apply, Matrix.map_apply, h, gQ_apply, g1_apply, map_neg]
  rfl

theorem rho_natural (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) (v : WQ m R) :
    rho M ((FW M f).mapMatrix A) (gQ f v) = gQ f (rho M A v) := by
  rw [rho_apply, rho_apply, glgMx_natural, matTau_natural, ← map_mul, ← map_mul,
    readoff_natural]

theorem eVec_natural (v : WQ m R) : eVec (gQ f v) = f ∘ eVec v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [eVec_apply, gQ_apply, g1_apply, Fin.append_left]
  · simp [eVec_apply, gQ_apply, g1_apply, Fin.append_right]

theorem eVec_symm_natural (x : Fin (3 + m) → R) :
    (eVec : WQ m S ≃ₗ[S] _).symm (f ∘ x) = gQ f ((eVec : WQ m R ≃ₗ[R] _).symm x) := by
  apply (eVec : WQ m S ≃ₗ[S] _).injective
  rw [LinearEquiv.apply_symm_apply, eVec_natural, LinearEquiv.apply_symm_apply]

theorem rhoMat_natural (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    rhoMat M ((FW M f).mapMatrix A) = (rhoMat M A).map f := by
  ext i j
  simp only [rhoMat, LinearMap.toMatrix'_apply, Matrix.map_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  have hs : (Pi.single j (1 : S) : Fin (3 + m) → S) = f ∘ Pi.single j (1 : R) := by
    funext l; by_cases h : l = j <;> simp [h]
  rw [hs, eVec_symm_natural, rho_natural, eVec_natural]
  rfl

end Natural

section Field

open CliffAuto.Clifford.SpinGroupBridge

variable {K : Type} [Field K] [Invertible (2 : K)]

theorem polar_glgQ {R : Type} [CommRing R] (v n : WQ m R) :
    QuadraticMap.polar (glgQ (qR M R)) v n = -(2 * v.2 * n.2 - (v.1.2.1 * n.1.2.2 +
      n.1.2.1 * v.1.2.2) + QuadraticMap.polar (qR M R) v.1.1 n.1.1) := by
  simp only [QuadraticMap.polar, glgQ_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem polar_qR_single {R : Type} [CommRing R] (w : Fin m → R) (i : Fin m) :
    QuadraticMap.polar (qR M R) w (Pi.single i 1) =
      ((M + Mᵀ).map (Int.cast : ℤ → R) *ᵥ w) i := by
  rw [qR, LinearMap.BilinMap.polar_toQuadraticMap]
  simp only [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
    Int.cast_add, eq_intCast]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem glgQ_nondegenerate (hdet : ((M + Mᵀ).det : K) ≠ 0) :
    (glgQ (qR M K)).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, eq_bot_iff]
  intro v hv
  rw [QuadraticMap.radical_eq_ker_polarBilin] at hv
  have hp : ∀ n, QuadraticMap.polar (glgQ (qR M K)) v n = 0 := fun n => by
    have := congrArg (fun F => F n) (LinearMap.mem_ker.1 hv)
    simpa using this
  have hw : v.1.1 = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := (M + Mᵀ).map (Int.cast : ℤ → K))
    · have e : ((M + Mᵀ).map (Int.cast : ℤ → K)).det = ((M + Mᵀ).det : K) := by
        rw [show (M + Mᵀ).map (Int.cast : ℤ → K) = (Int.castRingHom K).mapMatrix (M + Mᵀ) from rfl,
          ← RingHom.map_det]; rfl
      rw [e]; exact hdet
    funext i
    have := hp ((Pi.single i 1, (0, 0)), 0)
    rw [polar_glgQ, polar_qR_single] at this
    simpa using this
  have hz := hp ((0, (1, 0)), 0)
  have hy := hp ((0, (0, 1)), 0)
  have hx := hp ((0, (0, 0)), 1)
  rw [polar_glgQ] at hz hy hx
  simp at hz hy hx
  rw [Submodule.mem_bot]
  refine Prod.ext (Prod.ext hw (Prod.ext ?_ ?_)) ?_
  · simpa using hy
  · simpa using hz
  · have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
    simpa [h2] using hx

omit [Invertible (2 : K)] in
theorem glgQ_isUnit : ∃ v : WQ m K, IsUnit (glgQ (qR M K) v) :=
  ⟨((0, (0, 0)), 1), by rw [glgQ_apply]; simp⟩

/-- **Field case of `det ρ = 1`**: over a field with `2 ≠ 0` and `det(M + Mᵀ) ≠ 0`, the vector
representation of `A ∈ SL_2(Clf(q_K))` has determinant `1` (Tau Ceti's
`spinToSpecialOrthogonal`, via `glgSpin = spinGroup`, `SpinGroupBridge`). -/
theorem det_rho_field (hdet : ((M + Mᵀ).det : K) ≠ 0) {A : Matrix (Fin 2) (Fin 2) (Clf (qR M K))}
    (hA : A ∈ glgSL2 (qR M K)) : LinearMap.det (rho M A) = 1 := by
  set z := glgPsiC (qR M K) A
  have hz : z ∈ glgSpin (glgQ (qR M K)) := (glgPsiC_mem_spin_iff A).2 hA
  have hzs : z ∈ (spinGroup (glgQ (qR M K)) : Set _) :=
    glgSpin_subset_spinGroup (glgQ_nondegenerate M hdet) (glgQ_isUnit M) hz
  let x : spinGroup (glgQ (qR M K)) := ⟨z, hzs⟩
  have hT := (spinToSpecialOrthogonal (glgQ (qR M K)) x).2
  rw [TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff] at hT
  have heq : ((spinToSpecialOrthogonal (glgQ (qR M K)) x :
      TauCeti.QuadraticMap.specialOrthogonalGroup (glgQ (qR M K))) : WQ m K ≃ₗ[K] WQ m K).toLinearMap
      = rho M A := by
    refine LinearMap.ext fun v => ?_
    apply ι_injective (glgQ (qR M K))
    rw [LinearEquiv.coe_coe, coe_spinToSpecialOrthogonal_apply, ι_spinVectorAction_apply,
      ι_rho M (presX_of_mem M hA.1)]
    change z * _ * star z = _
    rw [star_eq_reverse_of_even (glgPsiC_even A)]
  rw [← heq, ← LinearEquiv.coe_det, hT.2, Units.val_one]

end Field

section General

open CliffAuto.Arithmeticity SOSemisimple

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem isUnit_intCast {n : ℤ} (hn : n ≠ 0) : IsUnit (n : R) := by
  rw [← map_intCast (algebraMap ℚ R)]
  exact (Ne.isUnit (by exact_mod_cast hn : (n : ℚ) ≠ 0)).map _

theorem det_sq_eq_one (hM : (M + Mᵀ).det ≠ 0) {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))}
    (hA : A ∈ glgSL2 (qR M R)) : (rhoMat M A).det * (rhoMat M A).det = 1 := by
  have hq := (rhoMat_qequiv M hA).1
  set g := rhoMat M A
  set U := (bigU M).map (Int.cast : ℤ → R)
  have h : gᵀ * (U + Uᵀ) * g = U + Uᵀ := by
    refine Eq.trans ?_ hq
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hU : (U + Uᵀ).det = ((bigU M + (bigU M)ᵀ).det : R) := by
    rw [show U + Uᵀ = (Int.castRingHom R).mapMatrix (bigU M + (bigU M)ᵀ) by
      ext i j; simp [U]]
    rw [← RingHom.map_det]; rfl
  have hu : IsUnit (U + Uᵀ).det := by
    rw [hU, det_bigU_add_transpose]
    exact isUnit_intCast (mul_ne_zero (by norm_num) hM)
  have : (g.det * g.det) * (U + Uᵀ).det = 1 * (U + Uᵀ).det := by linear_combination hd
  exact hu.mul_right_cancel this

/-- **`det ρ(z) = 1`** for every `A ∈ SL_2(Clf(q_R))`, `R` a `ℚ`-algebra, `det(M + Mᵀ) ≠ 0`:
the vector representation `Spin_Q → O_Q` lands in `SO_Q`. Proof: `e = det ρ_A` satisfies
`e² = 1` (`ρ_A` is orthogonal for a form with unit Gram determinant), and `e ≡ 1` modulo every
prime `P` of `R` by the field case (`det_rho_field`) over `Frac(R/P)` and naturality, so `e - 1`
is nilpotent; as `2` is a unit, `(e - 1)(e + 1) = 0` forces `e = 1`. -/
theorem det_rhoMat (hM : (M + Mᵀ).det ≠ 0) {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))}
    (hA : A ∈ glgSL2 (qR M R)) : (rhoMat M A).det = 1 := by
  set e := (rhoMat M A).det
  have hnil : IsNilpotent (e - 1) := by
    rw [nilpotent_iff_mem_prime]
    intro P hP
    let K := FractionRing (R ⧸ P)
    let f : R →+* K := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
    have hf2 : IsUnit (2 : K) := by
      have := (isUnit_intCast (R := R) (n := 2) two_ne_zero).map f
      rw [map_intCast] at this
      simpa using this
    let _ : Invertible (2 : K) := hf2.invertible
    have hdK : ((M + Mᵀ).det : K) ≠ 0 := by
      have := (isUnit_intCast (R := R) hM).map f
      rw [map_intCast] at this
      exact this.ne_zero
    have h1 := det_rho_field M hdK (FW_mem_sl2 M f hA)
    rw [← rhoMat_det, rhoMat_natural] at h1
    have h1' : f e = 1 := by rw [RingHom.map_det]; exact h1
    have h0 : f (e - 1) = 0 := by rw [map_sub, h1', map_one, sub_self]
    have hinj : Function.Injective (algebraMap (R ⧸ P) K) := IsFractionRing.injective _ _
    rw [RingHom.comp_apply, ← map_zero (algebraMap (R ⧸ P) K)] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj h0)
  have hsq := det_sq_eq_one M hM hA
  have h2u : IsUnit (2 : R) := by
    have := isUnit_intCast (R := R) (n := 2) two_ne_zero
    simpa using this
  have h2 : IsUnit (2 + (e - 1)) := hnil.isUnit_add_left_of_commute h2u (Commute.all _ _)
  have h3 : (e - 1) * (2 + (e - 1)) = 0 := by linear_combination hsq
  rw [IsUnit.mul_left_eq_zero h2] at h3
  linear_combination h3

end General

section QHomPsi

open CliffAuto.Arithmeticity

variable (R : Type) [CommRing R]

/-- `g ↦ ρ_g` on `SL_2(Clf(q_R))`. -/
noncomputable def rhoMon : glgSL2Subgroup (qR M R) →* Matrix (Fin (3 + m)) (Fin (3 + m)) R where
  toFun g := rhoMat M (gm M g)
  map_one' := rhoMat_one M
  map_mul' _ h := rhoMat_mul M _ (presX_of_mem M (h : glgGL2Submonoid (qR M R)).2)

variable [Algebra ℚ R]

theorem rhoMon_mem_soPts (hM : (M + Mᵀ).det ≠ 0) (g : glgSL2Subgroup (qR M R)) :
    ((rhoMon M R).toHomUnits g) ∈ (SOQ (bigU M)).pts R := by
  have hA : gm M g ∈ glgSL2 (qR M R) := (glgSL2Subgroup_mem_iff _).1 g.2
  exact ⟨det_rhoMat M hM hA, rhoMat_qequiv M hA⟩

/-- **`ρ ∘ ψ_R : SL_2(Clf(q_R)) → SO_Q(R)`**, the vector representation. -/
noncomputable def rhoSO (hM : (M + Mᵀ).det ≠ 0) : glgSL2Subgroup (qR M R) →* (SOQ (bigU M)).pts R :=
  ((rhoMon M R).toHomUnits).codRestrict _ (rhoMon_mem_soPts M R hM)

theorem rhoSO_val (hM : (M + Mᵀ).det ≠ 0) (g : glgSL2Subgroup (qR M R)) :
    (((rhoSO M R hM g : (SOQ (bigU M)).pts R) : (Matrix (Fin (3 + m)) (Fin (3 + m)) R)ˣ) :
      Matrix (Fin (3 + m)) (Fin (3 + m)) R) = rhoMat M (gm M g) := rfl

end QHomPsi

section Poly

variable {R : Type} [CommRing R]

theorem matOf_natural {S : Type} [CommRing S] (f : R →+* S) (c : Fin (kk m) × Fin (kk m) → R) :
    matOf.{0} M (p0 (m := m)) (f ∘ c) = (FW M f).mapMatrix (matOf.{0} M (p0 (m := m)) c) := by
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, matOf, matOf, ← CFq_Fm, (ent.{0} M _ a b).natural]

/-- The entries of `ρ` as natural functions of the entries `X_{ab}` of `SL_k`. -/
noncomputable def rhoNP (i j : Fin (3 + m)) : NatPoly.{0} (Fin (kk m) × Fin (kk m)) :=
  ⟨fun R _ c => rhoMat M (matOf.{0} M (p0 (m := m)) c) i j, fun R S _ _ f c => by
    rw [matOf_natural, rhoMat_natural]; rfl⟩

theorem matOf_Phi (A : glgSL2Subgroup (qR M R)) :
    matOf.{0} M (p0 (m := m)) (fun ij =>
      ((Phi M R A : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) : Matrix _ _ R) ij.1 ij.2) = gm M A := by
  have hc : (fun ij : Fin (kk m) × Fin (kk m) =>
      ((Phi M R A : (Matrix (Fin (kk m)) (Fin (kk m)) R)ˣ) : Matrix _ _ R) ij.1 ij.2) ∘ p0 =
      sl2Coord.{0} M (gm M A) := by
    funext ⟨i, j, u⟩
    simp only [Function.comp_apply, p0, Phi_apply, bmat, fromBlocks_apply₁₁, lmat,
      Matrix.of_apply, γ_empty', mul_one, sl2Coord]
  have := matOf_sl2Coord.{0} M (gm M A)
  rw [← hc] at this
  exact this

end Poly

section Psi

variable (hM : (M + Mᵀ).det ≠ 0)

/-- **`Ψ : SL_2(Clf_q)_ℚ → SO_{Q,ℚ}`**, `Ψ = ρ ∘ ψ`, as a homomorphism of `ℚ`-groups
(`QHom`) between the closed `ℤ`-subgroup schemes `SL2C M ⊂ SL_k` and `SO_Q ⊂ SL_{n+2}`. -/
noncomputable def Psi : QHom (SL2C M) (SOQ (bigU M)) where
  poly ij := MvPolynomial.map (Int.castRingHom ℚ) (rhoNP M ij.1 ij.2).poly
  map R _ _ := (rhoSO M R hM).comp
    (MonoidHom.ofInjective (Phi_injective M R)).symm.toMonoidHom
  map_apply R _ _ g i j := by
    obtain ⟨A, hA⟩ : ∃ A, MonoidHom.ofInjective (Phi_injective M R) A = g :=
      ⟨_, MulEquiv.apply_symm_apply _ g⟩
    subst hA
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      show (algebraMap ℚ R).comp (Int.castRingHom ℚ) = Int.castRingHom R from RingHom.ext_int _ _,
      NatPoly.eval_poly]
    change rhoMat M (gm M ((MonoidHom.ofInjective (Phi_injective M R)).symm
      (MonoidHom.ofInjective (Phi_injective M R) A))) i j = _
    rw [MulEquiv.symm_apply_apply]
    change _ = rhoMat M (matOf.{0} M (p0 (m := m)) _) i j
    rw [MonoidHom.ofInjective_apply, matOf_Phi]

/-- `Ψ` is the vector representation: on `Phi(A)`, `A ∈ SL_2(Clf(q_R))`, its matrix `X` satisfies
`X (eVec v) = eVec (ρ_A v)` with `ι(ρ_A v) = ψ(A) ι(v) ψ(A)^*` (`ι_rho`), i.e. `w ↦ z w z^*` for
`z = ψ(A) ∈ Spin(Q_R)`. -/
theorem Psi_spec (R : Type) [CommRing R] [Algebra ℚ R] (A : glgSL2Subgroup (qR M R))
    (v : WQ m R) :
    ((((Psi M hM).map R (MonoidHom.ofInjective (Phi_injective M R) A) : (SOQ (bigU M)).pts R) :
      (Matrix (Fin (3 + m)) (Fin (3 + m)) R)ˣ) : Matrix _ _ R) *ᵥ eVec v = eVec (rho M (gm M A) v) ∧
    ι (glgQ (qR M R)) (rho M (gm M A) v) = glgPsiC (qR M R) (gm M A) * ι (glgQ (qR M R)) v *
      reverse (glgPsiC (qR M R) (gm M A)) := by
  refine ⟨?_, ι_rho M (presX_of_mem M (A : glgGL2Submonoid (qR M R)).2) v⟩
  change rhoMat M (gm M ((MonoidHom.ofInjective (Phi_injective M R)).symm
    (MonoidHom.ofInjective (Phi_injective M R) A))) *ᵥ _ = _
  rw [MulEquiv.symm_apply_apply, rhoMat_mulVec, LinearEquiv.symm_apply_apply]

theorem Psi_map_apply (R : Type) [CommRing R] [Algebra ℚ R] (g : (SL2C M).pts R) :
    (Psi M hM).map R g = rhoSO M R hM ((MonoidHom.ofInjective (Phi_injective M R)).symm g) := rfl

end Psi

section Surj

open CliffAuto.Arithmeticity CliffAuto.Clifford.SpinGroupBridge

variable (hM : (M + Mᵀ).det ≠ 0)

/-- `2` is invertible in `ℂ` (local instance for the Spin API). -/
noncomputable local instance invTwoC : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero

/-- A unit matrix as a linear automorphism. -/
noncomputable def unitLin {n : ℕ} (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ))
    (Matrix.toLin' ((g⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])

/-- **`hΨ`**: `ρ ∘ ψ : SL_2(Clf(q_ℂ)) → SO_Q(ℂ)` is surjective (Tau Ceti's
`spinToSpecialOrthogonal_surjective` over the algebraically closed field `ℂ`, transported along
`glgSpin = spinGroup` and `ψ : SL_2 ≅ Spin`). -/
theorem rhoSO_surjective : Function.Surjective (rhoSO M ℂ hM) := by
  intro g
  have hdet : ((M + Mᵀ).det : ℂ) ≠ 0 := by exact_mod_cast hM
  set G : Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ :=
    ((g : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ)ˣ) : Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ)
  have hg : G.det = 1 ∧ QEquiv (Gᵀ * (bigU M).map (Int.cast : ℤ → ℂ) * G)
      ((bigU M).map (Int.cast : ℤ → ℂ)) := g.2
  let T : WQ m ℂ ≃ₗ[ℂ] WQ m ℂ :=
    ((eVec : WQ m ℂ ≃ₗ[ℂ] _).trans (unitLin (g : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ)ˣ))).trans eVec.symm
  have hTv : ∀ v, eVec (T v) = G *ᵥ eVec v := fun v => by
    simp [T, unitLin, Matrix.toLin'_apply, G]
  have hTo : T ∈ TauCeti.QuadraticMap.orthogonalGroup (glgQ (qR M ℂ)) := by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro v
    have h1 := quad_eVec M (T v)
    have h2 := quad_eVec M v
    rw [hTv, (qequiv_iff_preserves _ _).1 hg.2] at h1
    rw [h1] at h2
    exact neg_inj.1 h2
  have hTd : LinearEquiv.det T = 1 := by
    have := LinearEquiv.det_conj (unitLin (g : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ)ˣ))
      (eVec : WQ m ℂ ≃ₗ[ℂ] _).symm
    rw [LinearEquiv.symm_symm] at this
    change LinearEquiv.det T = 1
    rw [show T = ((eVec : WQ m ℂ ≃ₗ[ℂ] _).symm.symm.trans
      (unitLin (g : (Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ)ˣ))).trans eVec.symm from rfl, LinearEquiv.symm_symm, this]
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    change LinearMap.det (Matrix.toLin' G) = 1
    rw [LinearMap.det_toLin', hg.1]
  have hTs : T ∈ TauCeti.QuadraticMap.specialOrthogonalGroup (glgQ (qR M ℂ)) :=
    TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.2 ⟨hTo, hTd⟩
  obtain ⟨x, hx⟩ := spinToSpecialOrthogonal_surjective (glgQ (qR M ℂ))
    (glgQ_nondegenerate M hdet) ⟨T, hTs⟩
  have hxs : (x : CliffordAlgebra (glgQ (qR M ℂ))) ∈ glgSpin (glgQ (qR M ℂ)) :=
    spinGroup_subset_glgSpin x.2
  obtain ⟨A, hA⟩ := glgPsiC_surj hxs.1
  have hAsl : A ∈ glgSL2 (qR M ℂ) := (glgPsiC_mem_spin_iff A).1 (hA ▸ hxs)
  let a : glgSL2Subgroup (qR M ℂ) :=
    ⟨⟨A, (glgGL2Submonoid_mem _).2 hAsl.1⟩, (glgSL2Subgroup_mem_iff _).2 hAsl⟩
  have hrho : rho M A = T.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    apply ι_injective (glgQ (qR M ℂ))
    rw [ι_rho M (presX_of_mem M hAsl.1), hA, LinearEquiv.coe_coe]
    have : T v = spinVectorAction (glgQ (qR M ℂ)) x v := by
      rw [← coe_spinToSpecialOrthogonal_apply, hx]
    rw [this, ι_spinVectorAction_apply, star_eq_reverse_of_even hxs.1]
  refine ⟨a, Subtype.ext (Units.ext ?_)⟩
  rw [rhoSO_val]
  change rhoMat M A = G
  rw [rhoMat, hrho]
  have : (eVec : WQ m ℂ ≃ₗ[ℂ] _).toLinearMap ∘ₗ T.toLinearMap ∘ₗ
      (eVec : WQ m ℂ ≃ₗ[ℂ] _).symm.toLinearMap = Matrix.toLin' G := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := (eVec : WQ m ℂ ≃ₗ[ℂ] _).surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    exact hTv v
  rw [this, LinearMap.toMatrix'_toLin']

/-- **`hΨ` discharged**: `Ψ` is surjective on `ℂ`-points. -/
theorem Psi_isSurjective : (Psi M hM).IsSurjective := by
  intro g
  obtain ⟨a, ha⟩ := rhoSO_surjective M hM g
  refine ⟨MonoidHom.ofInjective (Phi_injective M ℂ) a, ?_⟩
  change rhoSO M ℂ hM ((MonoidHom.ofInjective (Phi_injective M ℂ)).symm
    (MonoidHom.ofInjective (Phi_injective M ℂ) a)) = g
  rw [MulEquiv.symm_apply_apply, ha]

end Surj

section Packaged

open CliffAuto.Arithmeticity CliffAuto.Orders.ClosedUnderConj SOSemisimple MeasureTheory

variable (hM : (M + Mᵀ).det ≠ 0)

/-- **`thm:arithmeticity`** with `G = SL2C M`, `ι`, `hι`, `hψ` (item 73) and now `Ψ = ρ ∘ ψ`
and `hΨ` discharged. Remaining hypotheses: the black box `MorrisCommensurableImage`,
`hM : det(M + Mᵀ) ≠ 0`, `hG`, `hconn`, and `hσ` relating the given `φ` to `ψ = Ψ_ℝ ∘ ι`. -/
theorem thm_arithmeticity_Psi (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map φ) :=
  thm_arithmeticity_SL2C M hMorrisBB O hO hOs Γ hΓ (Psi M hM) (Psi_isSurjective M hM) hG hconn
    φ hσ hM

/-- `thm:arithmeticity` for `φ = ψ = Ψ_ℝ ∘ ι` (no `hσ`). -/
theorem thm_arithmeticity_Psi_psi (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M)) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map (psiOf M (Psi M hM) hconn)) :=
  thm_arithmeticity_psi M hMorrisBB O hO hOs Γ hΓ (Psi M hM) (Psi_isSurjective M hM) hG hconn hM

/-- `thm:arithmeticity-main`, discreteness, with `Ψ`, `hΨ` discharged. -/
theorem arithmeticity_main_discrete_Psi (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU M))) : Set (OQc (bigU M))) :=
  arithmeticity_main_discrete_SL2C M hMorrisBB hBHC O hO hOs Γ hΓ (Psi M hM)
    (Psi_isSurjective M hM) hG hconn φ hσ hM

set_option synthInstance.maxHeartbeats 200000 in
/-- Proper discontinuity, with `Ψ`, `hΨ` discharged. -/
theorem arithmeticity_main_properlyDiscontinuous_Psi (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g)
    (K : Subgroup (OQc (bigU M))) (hK : IsCompact (K : Set (OQc (bigU M)))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M)) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous_SL2C M hMorrisBB hBHC O hO hOs Γ hΓ (Psi M hM)
    (Psi_isSurjective M hM) hG hconn φ hσ hM K hK

set_option synthInstance.maxHeartbeats 200000 in
/-- Discrete orbits on `O_Q(ℝ)°/K`, with `Ψ`, `hΨ` discharged. -/
theorem arithmeticity_main_orbit_isDiscrete_Psi (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g)
    (K : Subgroup (OQc (bigU M))) [T2Space (OQc (bigU M) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU M) ⧸ K)] (hK : IsCompact (K : Set (OQc (bigU M))))
    (x : OQc (bigU M) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  arithmeticity_main_orbit_isDiscrete_SL2C M hMorrisBB hBHC O hO hOs Γ hΓ (Psi M hM)
    (Psi_isSurjective M hM) hG hconn φ hσ hM K hK x

/-- Finite volume, with `Ψ`, `hΨ` discharged. -/
theorem arithmeticity_main_finiteVolume_Psi (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hG : IsSemisimpleScheme (SL2C M))
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g)
    (K : Subgroup (OQc (bigU M)))
    [MeasurableSpace (OQc (bigU M))] [BorelSpace (OQc (bigU M))]
    (ν : Measure (OQc (bigU M))) [ν.IsHaarMeasure]
    [Countable (Γ.map φ)] [SMulInvariantMeasure (Γ.map φ) (OQc (bigU M)) ν]
    [MeasurableConstSMul (Γ.map φ) (OQc (bigU M))]
    (μ : Measure (Quotient (MulAction.orbitRel (Γ.map φ) (OQc (bigU M)))))
    [QuotientMeasureEqMeasurePreimage ν μ]
    [HasFundamentalDomain (Γ.map φ) (OQc (bigU M)) ν] :
    IsFiniteMeasure (μ.map (FiniteVolumeDoubleQuotient.doubleQuotientMap (Γ.map φ) K)) :=
  arithmeticity_main_finiteVolume_SL2C M hMorrisBB hBHC O hO hOs Γ hΓ (Psi M hM)
    (Psi_isSurjective M hM) hG hconn φ hσ hM K ν μ

end Packaged


end CliffAuto.Arithmeticity.ConstructPsi
