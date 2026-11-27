import CliffAuto.Arithmeticity.ConstructPsi

/-!
# `thm:arithmeticity`: `SL_2(Clf_q)` is semisimple (NIGHT-QUEUE item 79)

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, proof of
`thm:arithmeticity` (theorem at line 4322), "The case `𝒪 = Λ`": the ambient group
`SL_2(ℂ_n) ≅ Spin_Q` is semisimple, which is the hypothesis `hG : IsSemisimpleScheme (SL2C M)`
left open by item 77 (`ConstructPsi.lean`). This file proves it; no black box is used.

## Main declarations

* General (any closed `ℤ`-subgroup scheme `G ⊂ SL_k`): `lieSub G`, the dual-number Lie algebra
  `schemeLieSet G` as a Lie subalgebra of `M_k(ℝ)` (`coe_lieSub`). Closure under `+` and
  scalars comes from the group law and the endomorphisms `ε ↦ cε` of `D = ℝ[ε]`; closure under
  the bracket from the commutator `[1 + ε₁X, 1 + ε₂Y] = 1 + ε₁ε₂[X, Y]` in
  `D₂ = ℝ[ε₁, ε₂]/(ε₁², ε₂²)` and the injective `jj : D → D₂`, `ε ↦ ε₁ε₂` (`tU_commutator`).
* General (any `ℚ`-homomorphism `F : QHom G G'`): `dF F : lieSub G →ₗ⁅ℝ⁆ lieSub G'`, the
  differential at `1` (`F(1 + εX) = 1 + ε dF(X)`, `fmap_tU`), a Lie algebra homomorphism.
* `dF_Psi_injective`: `dΨ` is injective. The kernel computation `kernel_triv`: if
  `N = 1 + εB ∈ SL_2(Clf(q_D))` acts trivially on `W_Q`, then `Z = ψ(B) ∈ Clf(Q_ℝ)` is even,
  `Z + Z^* = 0`, and commutes with every vector; Tau Ceti's
  `CliffordAlgebra.exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul` (nondegenerate `Q_ℝ`) makes it
  a scalar, hence `0`.
* `dF_Psi_surj`: the image of `dΨ` is all of `so(B)`, `B = gram (bigU M)`: for basis vectors
  `u, u'` the element `z = 1 + ε(uu' - u'u) ∈ Spin(Q_D)` (`z_spin`) gives `A = ψ^{-1}(z)` with
  `dΨ(Phi(A) - 1) = 2 (E_{ba} - E_{ab}) B` (`gen_exists`, `rhoMat_bA_snd`), and these span
  `so(B)` (`so_decomp`).
* **`dPsiEquiv`**: `Lie(SL2C M) ≃ₗ⁅ℝ⁆ so(B)`.
* **`isSemisimpleScheme_SL2C (hM : (M + Mᵀ).det ≠ 0) : IsSemisimpleScheme (SL2C M)`**, by
  transporting `SOSemisimple.isSemisimple_so` (via `IsKilling` and `isKilling_of_equiv`).
* `thm_arithmeticity_Psi'`, `thm_arithmeticity_Psi_psi'`, `arithmeticity_main_discrete_Psi'`,
  `arithmeticity_main_properlyDiscontinuous_Psi'`, `arithmeticity_main_orbit_isDiscrete_Psi'`,
  `arithmeticity_main_finiteVolume_Psi'`: the `ConstructPsi` `*_Psi` theorems without `hG`.

## Divergences

* `hM : det(M + Mᵀ) ≠ 0` is assumed (as for `Ψ` itself); in the manuscript `q` is positive
  definite, so it holds there.
* `IsSemisimpleScheme` is about the dual-number tangent space of the given integral model
  `SL2C M ⊂ SL_k`; the identification with the Lie algebra of the Lie group `SL_2(ℂ_n)` is the
  docstring convention of `BlackBox/BorelHarishChandra.lean`, not proved here.

## AI statement

This file was written by an AI agent (Claude Opus 5.5, model id `claude-opus-5-5`, running in
Claude Code as a lean-auto child agent, NIGHT-QUEUE item 79) on 2026-11-16, working for Taylor
Dupuy. All Lean statements and proofs in this file are AI-generated. The proofs are checked by
the Lean kernel; the fidelity of the statements to the manuscript has NOT been reviewed by a
human.
-/

namespace CliffAuto.Arithmeticity.SL2Semisimple

open CliffAuto.Arithmeticity CliffAuto.BlackBox Matrix DualNumber TrivSqZeroExt

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {k : ℕ}

/-- `D = ℝ[ε]`. -/
noncomputable abbrev D := DualNumber ℝ
/-- `D₂ = ℝ[ε₁, ε₂]/(ε₁², ε₂²)`, as `D[ε₁]` (a plain `def`, with a single instance path). -/
def D2 : Type := DualNumber D

noncomputable instance : CommRing D2 := inferInstanceAs (CommRing (DualNumber D))

/-- The identity `D[ε₁] → D₂`. -/
noncomputable def toD2 : DualNumber D →+* D2 where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toD2_injective : Function.Injective toD2 := fun _ _ h => h

/-- `ℝ → D₂`. -/
noncomputable def ofR2 : ℝ →+* D2 := toD2.comp (algebraMap ℝ (DualNumber D))

noncomputable instance : Algebra ℝ D2 := ofR2.toAlgebra
noncomputable instance : Algebra ℚ D2 := (ofR2.comp (algebraMap ℚ ℝ)).toAlgebra

theorem pts_map (G : ClosedSubgroupScheme k) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {g : (Matrix (Fin k) (Fin k) R)ˣ} (hg : g ∈ G.pts R) :
    Units.map f.mapMatrix.toMonoidHom g ∈ G.pts S := by
  rw [G.mem_pts] at hg ⊢
  refine ⟨?_, fun P hP => ?_⟩
  · rw [Units.coe_map]
    change (f.mapMatrix (g : Matrix (Fin k) (Fin k) R)).det = 1
    rw [← RingHom.map_det, hg.1, map_one]
  · have h := hg.2 P hP
    have e : (Int.castRingHom S) = f.comp (Int.castRingHom R) := RingHom.ext_int _ _
    rw [e]
    have := MvPolynomial.eval₂_comp_left f (Int.castRingHom R)
      (fun ij => (g : Matrix (Fin k) (Fin k) R) ij.1 ij.2) P
    rw [h, map_zero] at this
    exact this.symm

theorem pts_of_map (G : ClosedSubgroupScheme k) {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f)
    {g : (Matrix (Fin k) (Fin k) R)ˣ} (hg : Units.map f.mapMatrix.toMonoidHom g ∈ G.pts S) :
    g ∈ G.pts R := by
  rw [G.mem_pts] at hg ⊢
  refine ⟨?_, fun P hP => ?_⟩
  · apply hf
    rw [RingHom.map_det, map_one]
    exact hg.1
  · have h := hg.2 P hP
    have e : (Int.castRingHom S) = f.comp (Int.castRingHom R) := RingHom.ext_int _ _
    rw [e] at h
    apply hf
    rw [map_zero, MvPolynomial.eval₂_comp_left]
    exact h

variable {S : Type} [CommRing S] [Algebra ℝ S]

/-- The unit `1 + e X` of `M_k(S)` for `e² = 0`. -/
noncomputable def tU (e : S) (he : e * e = 0) (X : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix (Fin k) (Fin k) S)ˣ where
  val := 1 + e • X.map (algebraMap ℝ S)
  inv := 1 - e • X.map (algebraMap ℝ S)
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he,
      zero_smul, sub_zero]
    abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he,
      zero_smul, add_zero]
    abel

theorem tU_val (e : S) (he : e * e = 0) (X : Matrix (Fin k) (Fin k) ℝ) :
    ((tU e he X : (Matrix (Fin k) (Fin k) S)ˣ) : Matrix (Fin k) (Fin k) S) =
      1 + e • X.map (algebraMap ℝ S) := rfl

theorem tU_mul (e : S) (he : e * e = 0) (X Y : Matrix (Fin k) (Fin k) ℝ) :
    tU e he X * tU e he Y = tU e he (X + Y) := by
  ext : 1
  simp only [Units.val_mul, tU_val, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, he, zero_smul, add_zero]
  rw [Matrix.map_add _ (map_add _), smul_add, add_assoc]

theorem tU_zero (e : S) (he : e * e = 0) : tU e he (0 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext : 1
  simp [tU_val]

theorem tU_inv (e : S) (he : e * e = 0) (X : Matrix (Fin k) (Fin k) ℝ) :
    (tU e he X)⁻¹ = tU e he (-X) := by
  rw [inv_eq_iff_mul_eq_one, tU_mul, add_neg_cancel, tU_zero]

theorem map_tU {S' : Type} [CommRing S'] [Algebra ℝ S'] (φ : S →+* S')
    (hφ : ∀ r : ℝ, φ (algebraMap ℝ S r) = algebraMap ℝ S' r) (e : S)
    (he : e * e = 0) (X : Matrix (Fin k) (Fin k) ℝ) :
    Units.map φ.mapMatrix.toMonoidHom (tU e he X) =
      tU (φ e) (by rw [← map_mul, he, map_zero]) X := by
  ext i j
  rw [Units.coe_map]
  change φ.mapMatrix (1 + e • X.map (algebraMap ℝ S)) i j = _
  rw [tU_val]
  by_cases h : i = j <;> simp [h, hφ]

/-- `tU` is injective when `x ↦ x e` is. -/
theorem tU_injective (e : S) (he : e * e = 0) (hinj : ∀ x : ℝ, algebraMap ℝ S x * e = 0 → x = 0)
    {X Y : Matrix (Fin k) (Fin k) ℝ} (h : tU e he X = tU e he Y) : X = Y := by
  ext i j
  have := congrArg (fun u : (Matrix (Fin k) (Fin k) S)ˣ => (u : Matrix _ _ S) i j) h
  simp only [tU_val, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    add_right_inj] at this
  rw [← sub_eq_zero]
  apply hinj
  rw [map_sub, sub_mul, mul_comm, this, mul_comm, sub_self]

theorem eps_inj : ∀ x : ℝ, algebraMap ℝ D x * ε = 0 → x = 0 := by
  intro x hx
  have := congrArg TrivSqZeroExt.snd hx
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

theorem mem_schemeLieSet_iff (G : ClosedSubgroupScheme k) (X : Matrix (Fin k) (Fin k) ℝ) :
    X ∈ schemeLieSet G ↔ tU (ε : D) eps_mul_eps X ∈ G.pts D := by
  have hv : 1 + X.map (fun x => x • (ε : D)) = 1 + (ε : D) • X.map (algebraMap ℝ D) := by
    congr 1
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  constructor
  · rintro ⟨u, hu, h⟩
    have : u = tU (ε : D) eps_mul_eps X := Units.ext (by rw [h, hv]; rfl)
    rwa [← this]
  · intro h
    exact ⟨_, h, by rw [hv]; rfl⟩

theorem tU_eq {e e' : S} (he : e * e = 0) (he' : e' * e' = 0) (h : e = e')
    (X : Matrix (Fin k) (Fin k) ℝ) : tU e he X = tU e' he' X := by
  subst h; rfl

theorem tU_smul (c : ℝ) (e : S) (he : e * e = 0) (hce : (c • e) * (c • e) = 0)
    (X : Matrix (Fin k) (Fin k) ℝ) : tU (c • e) hce X = tU e he (c • X) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [tU_val, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [Algebra.smul_def, map_mul]
  ring

/-- The commutator `[1 + eX, 1 + fY] = 1 + ef[X, Y]` for `e² = f² = 0`. -/
theorem tU_commutator (e f : S) (he : e * e = 0) (hf : f * f = 0)
    (hef : (e * f) * (e * f) = 0) (X Y : Matrix (Fin k) (Fin k) ℝ) :
    tU e he X * tU f hf Y * tU e he (-X) * tU f hf (-Y) = tU (e * f) hef (X * Y - Y * X) := by
  ext : 1
  simp only [Units.val_mul, tU_val]
  set a := e • X.map (algebraMap ℝ S)
  set b := f • Y.map (algebraMap ℝ S)
  have hna : e • (-X).map (algebraMap ℝ S) = -a := by
    rw [Matrix.map_neg _ (map_neg _), smul_neg]
  have hnb : f • (-Y).map (algebraMap ℝ S) = -b := by
    rw [Matrix.map_neg _ (map_neg _), smul_neg]
  have hc : (e * f) • (X * Y - Y * X).map (algebraMap ℝ S) = a * b - b * a := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, smul_sub]
    simp only [a, b, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm f e]
  have haa : a * a = 0 := by
    simp only [a, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, zero_smul]
  have hbb : b * b = 0 := by
    simp only [b, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hf, zero_smul]
  have haba : a * b * a = 0 := by
    simp only [a, b, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show e * (f * e) = (e * e) * f by ring, he, zero_mul, zero_smul]
  have hbab : b * a * b = 0 := by
    simp only [a, b, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show f * (e * f) = (f * f) * e by ring, hf, zero_mul, zero_smul]
  rw [hna, hnb, hc]
  have s1 : (1 + a) * (1 + b) * (1 + -a) = 1 + b + (a * b - b * a) - a * a - a * b * a := by
    noncomm_ring
  rw [s1, haa, haba, sub_zero, sub_zero]
  have s2 : (1 + b + (a * b - b * a)) * (1 + -b) =
      1 + (a * b - b * a) - b * b - a * (b * b) + b * a * b := by
    noncomm_ring
  rw [s2, hbb, hbab, mul_zero, sub_zero, sub_zero, add_zero]

theorem tU_fst (X : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    (((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) : Matrix (Fin k) (Fin k) D) i j
      ).fst = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
  by_cases h : i = j
  · subst h; simp [tU_val, TrivSqZeroExt.algebraMap_eq_inl]
  · simp [tU_val, h, TrivSqZeroExt.algebraMap_eq_inl]

theorem tU_snd (X : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    (((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) : Matrix (Fin k) (Fin k) D) i j
      ).snd = X i j := by
  by_cases h : i = j <;> simp [tU_val, h, TrivSqZeroExt.algebraMap_eq_inl]

/-- `x ↦ x(ε ↦ cε)`. -/
noncomputable def sc (c : ℝ) : D →+* D where
  toFun x := inl x.fst + inr (c * x.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp <;> ring
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> ring

theorem sc_alg (c r : ℝ) : sc c (algebraMap ℝ D r) = algebraMap ℝ D r := by
  apply TrivSqZeroExt.ext <;> simp [sc, TrivSqZeroExt.algebraMap_eq_inl]

theorem sc_eps (c : ℝ) : sc c (ε : D) = c • (ε : D) := by
  apply TrivSqZeroExt.ext <;> simp [sc]

/-- `ε₁ ∈ D₂`. -/
noncomputable def eps1 : D2 := toD2 (ε : DualNumber D)
/-- `ε₂ ∈ D₂`. -/
noncomputable def e2 : D2 := toD2 (inl (ε : D) : DualNumber D)

theorem eps1_sq : eps1 * eps1 = 0 := by
  rw [eps1, ← map_mul, eps_mul_eps, map_zero]

theorem e2_sq : e2 * e2 = 0 := by
  rw [e2, ← map_mul]
  have : (inl (ε : D) : DualNumber D) * inl (ε : D) = 0 := by
    apply TrivSqZeroExt.ext <;> simp
  rw [this, map_zero]

theorem e12_val : eps1 * e2 = toD2 ((ε : DualNumber D) * inl (ε : D)) := by
  rw [eps1, e2, map_mul]

theorem e12_sq : (eps1 * e2) * (eps1 * e2) = 0 := by
  rw [e12_val, ← map_mul]
  have : ((ε : DualNumber D) * inl (ε : D)) * ((ε : DualNumber D) * inl (ε : D)) = 0 := by
    apply TrivSqZeroExt.ext <;> simp
  rw [this, map_zero]

/-- `ε ↦ ε₁` into `D[ε₁]`. -/
noncomputable def i1D : D →+* DualNumber D where
  toFun x := inl (inl x.fst : D) + inr (inl x.snd : D)
  map_one' := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp <;> ring
  map_zero' := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp <;> ring

/-- `ε ↦ ε₁ ε₂` into `D[ε₁]`. -/
noncomputable def jjD : D →+* DualNumber D where
  toFun x := inl (inl x.fst : D) + inr (inr x.snd : D)
  map_one' := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp <;> ring
  map_zero' := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp <;> ring

/-- `ε ↦ ε₁`. -/
noncomputable def i1 : D →+* D2 := toD2.comp i1D
/-- `ε ↦ ε₂`. -/
noncomputable def i2 : D →+* D2 := toD2.comp (TrivSqZeroExt.inlHom D D)
/-- `ε ↦ ε₁ ε₂`, injective. -/
noncomputable def jj : D →+* D2 := toD2.comp jjD

theorem jj_injective : Function.Injective jj := by
  intro x y h
  have h' : jjD x = jjD y := toD2_injective h
  have h1 := congrArg (fun z : DualNumber D => z.fst.fst) h'
  have h2 := congrArg (fun z : DualNumber D => z.snd.snd) h'
  simp [jjD] at h1 h2
  exact TrivSqZeroExt.ext h1 h2

theorem i1_alg (r : ℝ) : i1 (algebraMap ℝ D r) = algebraMap ℝ D2 r := by
  show toD2 (i1D (algebraMap ℝ D r)) = toD2 (algebraMap ℝ (DualNumber D) r)
  congr 1
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [i1D, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.algebraMap_eq_inl']

theorem i2_alg (r : ℝ) : i2 (algebraMap ℝ D r) = algebraMap ℝ D2 r := by
  show toD2 (inl (algebraMap ℝ D r)) = toD2 (algebraMap ℝ (DualNumber D) r)
  rfl

theorem jj_alg (r : ℝ) : jj (algebraMap ℝ D r) = algebraMap ℝ D2 r := by
  show toD2 (jjD (algebraMap ℝ D r)) = toD2 (algebraMap ℝ (DualNumber D) r)
  congr 1
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [jjD, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.algebraMap_eq_inl']

theorem i1_eps : i1 (ε : D) = eps1 := by
  show toD2 (i1D (ε : D)) = toD2 (ε : DualNumber D)
  congr 1
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [i1D]

theorem i2_eps : i2 (ε : D) = e2 := rfl

theorem jj_eps : jj (ε : D) = eps1 * e2 := by
  rw [e12_val]
  show toD2 (jjD (ε : D)) = _
  congr 1
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [jjD]

end General

section LieSub

variable {k : ℕ} (G : ClosedSubgroupScheme k)

theorem tU_mem_of (X : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G) {S : Type}
    [CommRing S] [Algebra ℝ S] (φ : D →+* S)
    (hφ : ∀ r : ℝ, φ (algebraMap ℝ D r) = algebraMap ℝ S r) (he : φ ε * φ ε = 0) :
    tU (φ ε) he X ∈ G.pts S := by
  rw [mem_schemeLieSet_iff] at hX
  have := pts_map G φ hX
  rwa [map_tU φ hφ] at this

theorem tU2_mem' {X : Matrix (Fin k) (Fin k) ℝ} (hX : X ∈ schemeLieSet G) :
    tU eps1 eps1_sq X ∈ G.pts D2 := by
  have := tU_mem_of G X hX i1 i1_alg (by rw [← map_mul, eps_mul_eps, map_zero])
  rwa [tU_eq _ eps1_sq i1_eps] at this

theorem tUe2_mem {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y ∈ schemeLieSet G) :
    tU e2 e2_sq Y ∈ G.pts D2 :=
  tU_mem_of G Y hY i2 i2_alg e2_sq

/-- **The Lie algebra of a closed subgroup scheme**: `schemeLieSet G` is a Lie subalgebra of
`M_k(ℝ)` (commutator bracket), for every `G` (dual numbers and the commutator trick over
`ℝ[ε₁, ε₂]`). -/
noncomputable def lieSub : LieSubalgebra ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := schemeLieSet G
  zero_mem' := by
    change (0 : Matrix (Fin k) (Fin k) ℝ) ∈ schemeLieSet G
    rw [mem_schemeLieSet_iff, tU_zero]
    exact one_mem _
  add_mem' := by
    intro X Y hX hY
    change X + Y ∈ schemeLieSet G
    rw [mem_schemeLieSet_iff] at hX hY ⊢
    rw [← tU_mul]
    exact mul_mem hX hY
  smul_mem' := by
    intro c X hX
    change c • X ∈ schemeLieSet G
    rw [mem_schemeLieSet_iff, ← tU_smul c (ε : D) eps_mul_eps
      (by apply TrivSqZeroExt.ext <;> simp),
      tU_eq _ (by rw [← map_mul, eps_mul_eps, map_zero]) (sc_eps c).symm]
    exact tU_mem_of G X hX (sc c) (sc_alg c) _
  lie_mem' := by
    intro X Y hX hY
    change ⁅X, Y⁆ ∈ schemeLieSet G
    rw [Ring.lie_def, mem_schemeLieSet_iff]
    refine pts_of_map G jj jj_injective ?_
    have h1 := tU2_mem' G hX
    have h2 := tUe2_mem G hY
    have h1' : tU eps1 eps1_sq (-X) ∈ G.pts D2 := by
      rw [← tU_inv]; exact inv_mem h1
    have h2' : tU e2 e2_sq (-Y) ∈ G.pts D2 := by
      rw [← tU_inv]; exact inv_mem h2
    have hc := mul_mem (mul_mem (mul_mem h1 h2) h1') h2'
    rw [tU_commutator _ _ eps1_sq e2_sq e12_sq,
      tU_eq e12_sq (by rw [← map_mul, eps_mul_eps, map_zero]) jj_eps.symm] at hc
    rwa [map_tU jj jj_alg]

theorem coe_lieSub : (lieSub G : Set (Matrix (Fin k) (Fin k) ℝ)) = schemeLieSet G := rfl

end LieSub

section QHomLie

theorem sc_tU {k : ℕ} (c : ℝ) (X : Matrix (Fin k) (Fin k) ℝ) :
    (sc c).mapMatrix ((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) :
      Matrix (Fin k) (Fin k) D) = ((tU (ε : D) eps_mul_eps (c • X) : (Matrix (Fin k) (Fin k) D)ˣ) :
        Matrix (Fin k) (Fin k) D) := by
  have h := congrArg Units.val (map_tU (sc c) (sc_alg c) (ε : D) eps_mul_eps X)
  refine h.trans ?_
  rw [tU_eq _ (by apply TrivSqZeroExt.ext <;> simp) (sc_eps c), tU_smul c (ε : D) eps_mul_eps]

theorem i1_tU {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    i1.mapMatrix ((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) :
      Matrix (Fin k) (Fin k) D) = ((tU eps1 eps1_sq X : (Matrix (Fin k) (Fin k) D2)ˣ) :
        Matrix (Fin k) (Fin k) D2) := by
  have h := congrArg Units.val (map_tU i1 i1_alg (ε : D) eps_mul_eps X)
  refine h.trans ?_
  rw [tU_eq _ eps1_sq i1_eps]

theorem i2_tU {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    i2.mapMatrix ((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) :
      Matrix (Fin k) (Fin k) D) = ((tU e2 e2_sq X : (Matrix (Fin k) (Fin k) D2)ˣ) :
        Matrix (Fin k) (Fin k) D2) :=
  congrArg Units.val (map_tU i2 i2_alg (ε : D) eps_mul_eps X)

theorem jj_tU {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    jj.mapMatrix ((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) :
      Matrix (Fin k) (Fin k) D) = ((tU (eps1 * e2) e12_sq X : (Matrix (Fin k) (Fin k) D2)ˣ) :
        Matrix (Fin k) (Fin k) D2) := by
  have h := congrArg Units.val (map_tU jj jj_alg (ε : D) eps_mul_eps X)
  refine h.trans ?_
  rw [tU_eq _ e12_sq jj_eps]

theorem e12_inj : ∀ x : ℝ, algebraMap ℝ D2 x * (eps1 * e2) = 0 → x = 0 := by
  intro x hx
  rw [← jj_alg, ← jj_eps, ← map_mul] at hx
  exact eps_inj x (jj_injective (hx.trans (map_zero jj).symm))

variable {k k' : ℕ} {G : ClosedSubgroupScheme k} {G' : ClosedSubgroupScheme k'} (F : QHom G G')

/-- Naturality of a `ℚ`-homomorphism in the ring. -/
theorem qhom_natural {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (g : G.pts R) (g' : G.pts S)
    (h : ((g' : (Matrix (Fin k) (Fin k) S)ˣ) : Matrix (Fin k) (Fin k) S) =
      φ.mapMatrix ((g : (Matrix (Fin k) (Fin k) R)ˣ) : Matrix (Fin k) (Fin k) R)) :
    (((F.map S g' : G'.pts S) : (Matrix (Fin k') (Fin k') S)ˣ) : Matrix (Fin k') (Fin k') S) =
      φ.mapMatrix (((F.map R g : G'.pts R) : (Matrix (Fin k') (Fin k') R)ˣ) :
        Matrix (Fin k') (Fin k') R) := by
  ext i j
  rw [F.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply, F.map_apply, h]
  exact (MvPolynomial.comp_aeval_apply _ φ.toRatAlgHom _).symm

/-- The differential `dF` on the Lie algebra. -/
noncomputable def dFun (X : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G) :
    Matrix (Fin k') (Fin k') ℝ :=
  ((((F.map D ⟨tU (ε : D) eps_mul_eps X, (mem_schemeLieSet_iff G X).1 hX⟩ : G'.pts D) :
    (Matrix (Fin k') (Fin k') D)ˣ) : Matrix (Fin k') (Fin k') D)).map TrivSqZeroExt.snd

theorem dFun_congr {X X' : Matrix (Fin k) (Fin k) ℝ} (h : X = X') (hX : X ∈ schemeLieSet G)
    (hX' : X' ∈ schemeLieSet G) : dFun F X hX = dFun F X' hX' := by
  subst h; rfl

theorem fmap_tU (X : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G) :
    ((F.map D ⟨tU (ε : D) eps_mul_eps X, (mem_schemeLieSet_iff G X).1 hX⟩ : G'.pts D) :
      (Matrix (Fin k') (Fin k') D)ˣ) = tU (ε : D) eps_mul_eps (dFun F X hX) := by
  have hfst := qhom_natural F (TrivSqZeroExt.fstHom ℝ ℝ ℝ : D →+* ℝ)
    ⟨tU (ε : D) eps_mul_eps X, (mem_schemeLieSet_iff G X).1 hX⟩ 1 (by
      refine Matrix.ext fun i j => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      exact (tU_fst X i j).symm)
  rw [map_one] at hfst
  refine Units.ext (Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_)
  · rw [tU_fst]
    have := congrFun (congrFun hfst i) j
    exact this.symm
  · rw [tU_snd]; rfl

theorem dFun_mem (X : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G) :
    dFun F X hX ∈ schemeLieSet G' := by
  rw [mem_schemeLieSet_iff, ← fmap_tU]
  exact (F.map D _).2

theorem dFun_add (X Y : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G)
    (hY : Y ∈ schemeLieSet G) (hXY : X + Y ∈ schemeLieSet G) :
    dFun F (X + Y) hXY = dFun F X hX + dFun F Y hY := by
  apply tU_injective (ε : D) eps_mul_eps eps_inj
  have hm : (⟨tU (ε : D) eps_mul_eps (X + Y), (mem_schemeLieSet_iff G _).1 hXY⟩ : G.pts D) =
      ⟨tU (ε : D) eps_mul_eps X, (mem_schemeLieSet_iff G X).1 hX⟩ *
        ⟨tU (ε : D) eps_mul_eps Y, (mem_schemeLieSet_iff G Y).1 hY⟩ :=
    Subtype.ext (tU_mul (ε : D) eps_mul_eps X Y).symm
  rw [← tU_mul, ← fmap_tU, ← fmap_tU, ← fmap_tU, hm, (F.map D).map_mul, Subgroup.coe_mul]

theorem dFun_smul (c : ℝ) (X : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G)
    (hcX : c • X ∈ schemeLieSet G) :
    dFun F (c • X) hcX = c • dFun F X hX := by
  apply tU_injective (ε : D) eps_mul_eps eps_inj
  rw [← fmap_tU]
  refine Units.ext ?_
  rw [qhom_natural F (sc c)
    ⟨tU (ε : D) eps_mul_eps X, (mem_schemeLieSet_iff G X).1 hX⟩
    ⟨tU (ε : D) eps_mul_eps (c • X), (mem_schemeLieSet_iff G _).1 hcX⟩ (sc_tU c X).symm,
    fmap_tU, sc_tU]

theorem dFun_lie (X Y : Matrix (Fin k) (Fin k) ℝ) (hX : X ∈ schemeLieSet G)
    (hY : Y ∈ schemeLieSet G) (hXY : X * Y - Y * X ∈ schemeLieSet G) :
    dFun F (X * Y - Y * X) hXY = dFun F X hX * dFun F Y hY - dFun F Y hY * dFun F X hX := by
  let A : G.pts D2 := ⟨_, tU2_mem' G hX⟩
  let B : G.pts D2 := ⟨_, tUe2_mem G hY⟩
  have hA : (((F.map D2 A : G'.pts D2) : (Matrix (Fin k') (Fin k') D2)ˣ)) =
      tU eps1 eps1_sq (dFun F X hX) := by
    refine Units.ext ?_
    rw [qhom_natural F i1
      ⟨tU (ε : D) eps_mul_eps X, (mem_schemeLieSet_iff G X).1 hX⟩ A (i1_tU X).symm, fmap_tU, i1_tU]
  have hB : (((F.map D2 B : G'.pts D2) : (Matrix (Fin k') (Fin k') D2)ˣ)) =
      tU e2 e2_sq (dFun F Y hY) := by
    refine Units.ext ?_
    rw [qhom_natural F i2
      ⟨tU (ε : D) eps_mul_eps Y, (mem_schemeLieSet_iff G Y).1 hY⟩ B (i2_tU Y).symm, fmap_tU, i2_tU]
  have hC : (((A * B * A⁻¹ * B⁻¹ : G.pts D2) : (Matrix (Fin k) (Fin k) D2)ˣ) :
      Matrix (Fin k) (Fin k) D2) = jj.mapMatrix
        ((tU (ε : D) eps_mul_eps (X * Y - Y * X) : (Matrix (Fin k) (Fin k) D)ˣ) :
          Matrix (Fin k) (Fin k) D) := by
    rw [jj_tU, ← tU_commutator _ _ eps1_sq e2_sq e12_sq, ← tU_inv, ← tU_inv]
    rfl
  have h1 := qhom_natural F jj
    ⟨tU (ε : D) eps_mul_eps (X * Y - Y * X), (mem_schemeLieSet_iff G _).1 hXY⟩ _ hC
  rw [fmap_tU, jj_tU, (F.map D2).map_mul, (F.map D2).map_mul, (F.map D2).map_mul,
    (F.map D2).map_inv, (F.map D2).map_inv] at h1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hA, hB, tU_inv] at h1
  rw [tU_commutator _ _ eps1_sq e2_sq e12_sq] at h1
  exact (tU_injective _ e12_sq e12_inj (Units.ext h1)).symm

/-- **The differential of a `ℚ`-homomorphism** `F : G → G'` at `1`, as a Lie algebra
homomorphism `Lie(G) → Lie(G')` (dual numbers; brackets by the commutator over `ℝ[ε₁, ε₂]`). -/
noncomputable def dF : lieSub G →ₗ⁅ℝ⁆ lieSub G' where
  toFun x := ⟨dFun F x.1 x.2, dFun_mem F x.1 x.2⟩
  map_add' x y := Subtype.ext (dFun_add F x.1 y.1 x.2 y.2 (x + y).2)
  map_smul' c x := Subtype.ext (dFun_smul F c x.1 x.2 (c • x).2)
  map_lie' {x y} := Subtype.ext (by
    change dFun F (⁅x, y⁆ : lieSub G).1 (⁅x, y⁆ : lieSub G).2 = ⁅dFun F x.1 x.2, dFun F y.1 y.2⁆
    have e : ((⁅x, y⁆ : lieSub G) : Matrix (Fin k) (Fin k) ℝ) = x.1 * y.1 - y.1 * x.1 := by
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    rw [dFun_congr F e (⁅x, y⁆ : lieSub G).2 (e ▸ (⁅x, y⁆ : lieSub G).2), Ring.lie_def]
    exact dFun_lie F _ _ x.2 y.2 _)

theorem dF_apply (x : lieSub G) : ((dF F x : lieSub G') : Matrix (Fin k') (Fin k') ℝ) =
    dFun F x.1 x.2 := rfl

end QHomLie

section Concrete

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.Arithmeticity.ConstructPsi CliffordAlgebra

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

/-- `ℝ → D`. -/
noncomputable abbrev iR : ℝ →+* D := algebraMap ℝ D
/-- `D → ℝ`, `ε ↦ 0`. -/
noncomputable abbrev pR : D →+* ℝ := (TrivSqZeroExt.fstHom ℝ ℝ ℝ : D →+* ℝ)

theorem FW_smul' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R)
    (x : Clf (qR M R)) : FW M f (r • x) = f r • FW M f x := cliffMap_smul _ _ r x

theorem FW_transpose {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Clf (qR M R)) :
    FW M f (transpose (qR M R) x) = transpose (qR M S) (FW M f x) := by
  show FW M f (reverse x) = reverse (FW M f x)
  simp only [FW, cliffMap_reverse]

theorem coord_FW {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Clf (qR M R))
    (s : Finset (Fin m)) :
    (CFq.{0} M).coord S (FW M f x) s = f ((CFq.{0} M).coord R x s) := by
  rw [← CFq_Fm, (CFq.{0} M).coord_Fm]; rfl

theorem coord_zero' (R : Type) [CommRing R] (s : Finset (Fin m)) :
    (CFq.{0} M).coord R (0 : Clf (qR M R)) s = 0 := by
  simp [CliffFamily.coord]

/-- The `ε`-part of `x ∈ Clf(q_D)`, in `Clf(q_ℝ)`. -/
noncomputable def sndPart (x : Clf (qR M D)) : Clf (qR M ℝ) :=
  (CFq.{0} M).elt ℝ (fun s => ((CFq.{0} M).coord D x s).snd)

theorem decomp (x : Clf (qR M D)) :
    x = FW M iR (FW M pR x) + (ε : D) • FW M iR (sndPart M x) := by
  apply (CFq.{0} M).coord_injective D
  funext s
  rw [coord_add M, coord_smul M, coord_FW, coord_FW, coord_FW, sndPart, (CFq.{0} M).coord_elt]
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem eps_FW_eq_zero {y : Clf (qR M ℝ)} (h : (ε : D) • FW M iR y = 0) : y = 0 := by
  apply (CFq.{0} M).coord_injective ℝ
  funext s
  have := congrArg (fun x => (CFq.{0} M).coord D x s) h
  simp only [coord_smul M, coord_FW, coord_zero'] at this
  rw [coord_zero']
  have := congrArg TrivSqZeroExt.snd this
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

theorem decompM (N : Matrix (Fin 2) (Fin 2) (Clf (qR M D))) (hN : (FW M pR).mapMatrix N = 1) :
    N = 1 + (ε : D) • (FW M iR).mapMatrix (N.map (sndPart M)) := by
  refine Matrix.ext fun i j => ?_
  have h := congrFun (congrFun hN i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h
  conv_lhs => rw [decomp M (N i j), h]
  simp only [Matrix.add_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem eps_FWM_zero {B : Matrix (Fin 2) (Fin 2) (Clf (qR M ℝ))}
    (h : (ε : D) • (FW M iR).mapMatrix B = 0) : B = 0 :=
  Matrix.ext fun i j => eps_FW_eq_zero M (by
    have := congrFun (congrFun h i) j
    simpa using this)

section Mat2

variable {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
  (q : QuadraticForm R W)

theorem matTau_add' (A B : Matrix (Fin 2) (Fin 2) (Clf q)) :
    matTau q (A + B) = matTau q A + matTau q B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTau]

theorem matTau_smul' (r : R) (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    matTau q (r • A) = r • matTau q A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matTau]

theorem adj_add' (A B : Matrix (Fin 2) (Fin 2) (Clf q)) :
    cliffordAdj q (A + B) = cliffordAdj q A + cliffordAdj q B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffordAdj] <;> abel

theorem adj_smul' (r : R) (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    cliffordAdj q (r • A) = r • cliffordAdj q A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffordAdj]

theorem adj_one' : cliffordAdj q (1 : Matrix (Fin 2) (Fin 2) (Clf q)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cliffordAdj]

theorem glgPsiC_add' (A B : Matrix (Fin 2) (Fin 2) (Clf q)) :
    glgPsiC q (A + B) = glgPsiC q A + glgPsiC q B := by simp [glgPsiC]

theorem glgPsiC_zero' : glgPsiC q (0 : Matrix (Fin 2) (Fin 2) (Clf q)) = 0 := by simp [glgPsiC]

theorem glgPsiC_smul' (r : R) (A : Matrix (Fin 2) (Fin 2) (Clf q)) :
    glgPsiC q (r • A) = r • glgPsiC q A := by simp [glgPsiC]

end Mat2

theorem adj_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))) :
    cliffordAdj (qR M S) ((FW M f).mapMatrix A) = (FW M f).mapMatrix (cliffordAdj (qR M R) A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cliffordAdj, FW_transpose]

theorem one_eps_mul {R : Type} [CommRing R] {A : Type} [Ring A] [Algebra R A] (e : R)
    (he : e * e = 0) (P Q : Matrix (Fin 2) (Fin 2) A) :
    (1 + e • P) * (1 + e • Q) = 1 + e • (P + Q) := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    he, zero_smul, add_zero, smul_add]
  abel

theorem one_eps_conj {R : Type} [CommRing R] {A : Type} [Ring A] [Algebra R A] (e : R)
    (he : e * e = 0) (P X Q : Matrix (Fin 2) (Fin 2) A) :
    (1 + e • P) * X * (1 + e • Q) = X + e • (P * X + X * Q) := by
  simp only [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    he, zero_smul, add_zero, smul_add]
  abel

theorem sub_of_add_eq {A : Type} [AddCommGroup A] {x y : A} (h : x + y = x) : y = 0 := by
  simpa using h

noncomputable local instance invTwoR : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- **The tangent kernel of `ρ` is trivial**: an `N ∈ SL_2(Clf(q_D))` reducing to `1` mod `ε`
whose vector representation fixes every real vector is `1`. -/
theorem kernel_triv (hM : (M + Mᵀ).det ≠ 0) (N : Matrix (Fin 2) (Fin 2) (Clf (qR M D)))
    (hN : N ∈ glgSL2 (qR M D)) (hred : (FW M pR).mapMatrix N = 1)
    (hrho : ∀ v : WQ m ℝ, rho M N (gQ iR v) = gQ iR v) : N = 1 := by
  set B := N.map (sndPart M) with hBdef
  have hND := decompM M N hred
  rw [← hBdef] at hND
  have hu : N * cliffordAdj (qR M D) N = 1 := by
    rw [← map_one (algebraMap D (Matrix (Fin 2) (Fin 2) (Clf (qR M D)))), glg_cond_i]
    exact ⟨by rw [hN.2, map_one], hN.1.2.1⟩
  have hadj : B + cliffordAdj (qR M ℝ) B = 0 := by
    apply eps_FWM_zero M
    rw [hND, adj_add', adj_one', adj_smul', adj_natural, one_eps_mul (ε : D) eps_mul_eps] at hu
    rw [map_add]
    exact sub_of_add_eq hu
  have hconj : ∀ v : WQ m ℝ,
      B * glgMx (q := qR M ℝ) v + glgMx (q := qR M ℝ) v * matTau (qR M ℝ) B = 0 := by
    intro v
    apply eps_FWM_zero M
    have h1 := rho_spec M (presX_of_mem M hN.1) (gQ iR v)
    rw [hrho v, glgMx_natural, hND, matTau_add', glg_matTau_one, matTau_smul', matTau_natural,
      one_eps_conj (ε : D) eps_mul_eps] at h1
    rw [map_add, map_mul, map_mul]
    exact sub_of_add_eq h1.symm
  set Z := glgPsiC (qR M ℝ) B with hZdef
  have hZ1 : Z + reverse Z = 0 := by
    have := congrArg (glgPsiC (qR M ℝ)) hadj
    rwa [glgPsiC_add', glgPsiC_adj, glgPsiC_zero'] at this
  have hr : reverse Z = -Z := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hZ1
  have hZ2 : ∀ v, Z * ι (glgQ (qR M ℝ)) v = ι (glgQ (qR M ℝ)) v * Z := by
    intro v
    have h := congrArg (glgPsiC (qR M ℝ)) (hconj v)
    rw [glgPsiC_add', glgPsiC_mul, glgPsiC_mul, glgPsiC_Mx, glgPsiC_zero',
      mul_assoc (ι _ v) (bottE _), glgPsiC_tau, ← mul_assoc, ← mul_assoc, ← add_mul,
      ← hZdef] at h
    have h' := glg_cancel_e (q := qR M ℝ) (x := Z * ι (glgQ (qR M ℝ)) v +
      ι (glgQ (qR M ℝ)) v * reverse Z) (y := 0) (by rw [h, zero_mul])
    rw [hr, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h'
    exact h'
  have hev : involute Z = Z := involute_eq_of_mem_even (glgPsiC_even B)
  have hQ := glgQ_nondegenerate M (K := ℝ) (by exact_mod_cast hM)
  obtain ⟨r, hrZ⟩ := exists_eq_algebraMap_of_involute_mul_ι_eq_ι_mul (glgQ (qR M ℝ)) hQ Z
    (fun v => by rw [hev]; exact hZ2 v)
  have hZ0 : Z = 0 := by
    rw [hrZ, reverse.commutes, ← map_add] at hZ1
    rw [hrZ, show r = (1 / 2 : ℝ) * (r + r) by ring, map_mul, hZ1, mul_zero]
  have hB0 : B = 0 := glgPsiC_injective (hZ0.trans (glgPsiC_zero' _).symm)
  rw [hND, hB0, map_zero, smul_zero, add_zero]

/-- The value of `Ψ` on `Phi(A)`. -/
theorem psi_val (hM : (M + Mᵀ).det ≠ 0) (A : glgSL2Subgroup (qR M D)) :
    ((((Psi M hM).map D (MonoidHom.ofInjective (Phi_injective M D) A) : (SOQ (bigU M)).pts D) :
      (Matrix (Fin (3 + m)) (Fin (3 + m)) D)ˣ) : Matrix (Fin (3 + m)) (Fin (3 + m)) D) =
      rhoMat M (gm M A) := by
  change rhoMat M (gm M ((MonoidHom.ofInjective (Phi_injective M D)).symm
    (MonoidHom.ofInjective (Phi_injective M D) A))) = _
  rw [MulEquiv.symm_apply_apply]

theorem rho_of_rhoMat {R : Type} [CommRing R] {A : Matrix (Fin 2) (Fin 2) (Clf (qR M R))}
    (h : rhoMat M A = 1) (v : WQ m R) : rho M A v = v := by
  have := rhoMat_mulVec M A (eVec v)
  rw [h, Matrix.one_mulVec, LinearEquiv.symm_apply_apply] at this
  exact (eVec : WQ m R ≃ₗ[R] _).injective this.symm

theorem fst_of_tU {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    pR.mapMatrix ((tU (ε : D) eps_mul_eps X : (Matrix (Fin k) (Fin k) D)ˣ) :
      Matrix (Fin k) (Fin k) D) = 1 :=
  Matrix.ext fun i j => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact tU_fst X i j

theorem tU_of_fst {k : ℕ} (g : Matrix (Fin k) (Fin k) D) (h : pR.mapMatrix g = 1) :
    g = ((tU (ε : D) eps_mul_eps (g.map TrivSqZeroExt.snd) : (Matrix (Fin k) (Fin k) D)ˣ) :
      Matrix (Fin k) (Fin k) D) := by
  refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
  · rw [tU_fst]
    have := congrFun (congrFun h i) j
    exact this
  · rw [tU_snd]; rfl

/-- **`dΨ` is injective.** -/
theorem dF_Psi_eq_zero (hM : (M + Mᵀ).det ≠ 0) (x : lieSub (SL2C M))
    (h : dF (Psi M hM) x = 0) : x = 0 := by
  obtain ⟨X, hX⟩ := x
  have hd : dFun (Psi M hM) X hX = 0 := congrArg Subtype.val h
  have hX' := (mem_schemeLieSet_iff (SL2C M) X).1 hX
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 hX'
  have hg : (⟨tU (ε : D) eps_mul_eps X, hX'⟩ : (SL2C M).pts D) =
      MonoidHom.ofInjective (Phi_injective M D) A := Subtype.ext hA.symm
  have hF := fmap_tU (Psi M hM) X hX
  rw [hd, tU_zero, hg] at hF
  have hR : rhoMat M (gm M A) = 1 := by rw [← psi_val M hM A, hF]; rfl
  have hred : (FW M pR).mapMatrix (gm M A) = 1 := by
    have hn := Phi_natural M pR A
    rw [hA, fst_of_tU] at hn
    have h1 : sl2Map M pR A = 1 :=
      Phi_injective M ℝ (Units.ext (by rw [map_one]; exact hn.symm))
    exact congrArg (gm M) h1
  have hN := kernel_triv M hM (gm M A) ((glgSL2Subgroup_mem_iff _).1 A.2) hred
    (fun v => rho_of_rhoMat M hR _)
  have hA1 : A = 1 := Subtype.ext (Subtype.ext hN)
  have : tU (ε : D) eps_mul_eps X = tU (ε : D) eps_mul_eps 0 := by
    rw [← hA, hA1, map_one, tU_zero]
  exact Subtype.ext (tU_injective _ _ eps_inj this)

theorem dF_Psi_injective (hM : (M + Mᵀ).det ≠ 0) : Function.Injective (dF (Psi M hM)) :=
  fun x y h => sub_eq_zero.1 (dF_Psi_eq_zero M hM _ (by
    rw [show (dF (Psi M hM)) (x - y) = (dF (Psi M hM)).toLinearMap (x - y) from rfl, map_sub]
    exact sub_eq_zero.2 h))

end Concrete

section Surj

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.Arithmeticity.ConstructPsi CliffordAlgebra
open CliffAuto.Arithmeticity.SOSemisimple

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)

section Gen

variable {R : Type} [CommRing R]

/-- The bivector `Z = u u' - u' u ∈ Clf(Q_R)`. -/
noncomputable def bZ (u u' : WQ m R) : CliffordAlgebra (glgQ (qR M R)) :=
  ι (glgQ (qR M R)) u * ι (glgQ (qR M R)) u' - ι (glgQ (qR M R)) u' * ι (glgQ (qR M R)) u

/-- `[Z, v] = T(v)`, `T(v) = 2 (B(u', v) u - B(u, v) u')`. -/
noncomputable def bT (u u' v : WQ m R) : WQ m R :=
  (2 : R) • (QuadraticMap.polar (glgQ (qR M R)) u' v • u -
    QuadraticMap.polar (glgQ (qR M R)) u v • u')

theorem bZ_even (u u' : WQ m R) : bZ M u u' ∈ evenOdd (glgQ (qR M R)) 0 :=
  Submodule.sub_mem _ (ι_mul_ι_mem_evenOdd_zero _ _ _) (ι_mul_ι_mem_evenOdd_zero _ _ _)

theorem rev_bZ (u u' : WQ m R) : reverse (bZ M u u') = -bZ M u u' := by
  simp only [bZ, map_sub, reverse.map_mul, reverse_ι, neg_sub]

theorem comm_bZ (u u' v : WQ m R) :
    bZ M u u' * ι (glgQ (qR M R)) v - ι (glgQ (qR M R)) v * bZ M u u' =
      ι (glgQ (qR M R)) (bT M u u' v) := by
  set a := ι (glgQ (qR M R)) u
  set b := ι (glgQ (qR M R)) u'
  set c := ι (glgQ (qR M R)) v
  set p1 := QuadraticMap.polar (glgQ (qR M R)) u' v
  set p2 := QuadraticMap.polar (glgQ (qR M R)) u v
  have hbc : b * c = algebraMap R _ p1 - c * b := eq_sub_of_add_eq (ι_mul_ι_add_swap u' v)
  have hac : a * c = algebraMap R _ p2 - c * a := eq_sub_of_add_eq (ι_mul_ι_add_swap u v)
  have key : bZ M u u' * c - c * bZ M u u' =
      (a * algebraMap R _ p1 + algebraMap R _ p1 * a) -
      (b * algebraMap R _ p2 + algebraMap R _ p2 * b) := by
    calc bZ M u u' * c - c * bZ M u u' = a * (b * c) - b * (a * c) - c * a * b + c * b * a := by
          simp only [bZ]; noncomm_ring
      _ = a * (algebraMap R _ p1 - c * b) - b * (algebraMap R _ p2 - c * a) -
            c * a * b + c * b * a := by rw [hbc, hac]
      _ = a * algebraMap R _ p1 - (a * c) * b - b * algebraMap R _ p2 + (b * c) * a -
            c * a * b + c * b * a := by noncomm_ring
      _ = a * algebraMap R _ p1 - (algebraMap R _ p2 - c * a) * b - b * algebraMap R _ p2 +
            (algebraMap R _ p1 - c * b) * a - c * a * b + c * b * a := by rw [hac, hbc]
      _ = _ := by noncomm_ring
  rw [key, bT, map_smul, map_sub, map_smul, map_smul, ← Algebra.commutes _ a,
    ← Algebra.commutes _ b, ← Algebra.smul_def, ← Algebra.smul_def, smul_sub, two_smul,
    two_smul]

variable (e : R) (he : e * e = 0)

theorem rev_z (u u' : WQ m R) :
    reverse (1 + e • bZ M u u') = 1 - e • bZ M u u' := by
  rw [map_add, reverse.map_one, map_smul, rev_bZ, smul_neg, sub_eq_add_neg]

include he in
theorem z_mul_rev (u u' : WQ m R) :
    (1 + e • bZ M u u') * reverse (1 + e • bZ M u u') = 1 := by
  rw [rev_z]
  have h : ∀ x : CliffordAlgebra (glgQ (qR M R)), (1 + x) * (1 - x) = 1 - x * x :=
    fun x => by noncomm_ring
  rw [h, smul_mul_assoc, mul_smul_comm, smul_smul, he, zero_smul, sub_zero]

include he in
theorem conj_z (u u' v : WQ m R) :
    (1 + e • bZ M u u') * ι (glgQ (qR M R)) v * reverse (1 + e • bZ M u u') =
      ι (glgQ (qR M R)) (v + e • bT M u u' v) := by
  rw [rev_z]
  have h : ∀ x y : CliffordAlgebra (glgQ (qR M R)),
      (1 + x) * y * (1 - x) = y + (x * y - y * x) - x * y * x := fun x y => by noncomm_ring
  rw [h]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, he, zero_smul, sub_zero]
  rw [← smul_sub, comm_bZ, map_add, map_smul]

include he in
theorem z_spin (u u' : WQ m R) : 1 + e • bZ M u u' ∈ glgSpin (glgQ (qR M R)) := by
  have hev : 1 + e • bZ M u u' ∈ evenOdd (glgQ (qR M R)) 0 :=
    Submodule.add_mem _ (one_le_evenOdd_zero _ (Submodule.mem_one.2 ⟨1, map_one _⟩))
      (Submodule.smul_mem _ _ (bZ_even M u u'))
  have hns := z_mul_rev M e he u u'
  have hW : ∀ w ∈ glgBigW (glgQ (qR M R)),
      (1 + e • bZ M u u') * w * reverse (1 + e • bZ M u u') ∈ glgBigW (glgQ (qR M R)) := by
    rintro _ ⟨v, rfl⟩
    rw [conj_z M e he]
    exact ⟨_, rfl⟩
  refine ⟨hev, ⟨?_, glg_vec_of_W (r := 1) (by rw [hns, map_one]) hW⟩, hns, hW⟩
  rw [glg_even_bar hev, hns]
  exact Submodule.mem_one.2 ⟨1, map_one _⟩

end Gen

/-- The matrix `A = ψ^{-1}(1 + εZ) = 1 + ε ψ^{-1}(Z) ∈ SL_2(Clf(q_D))`. -/
noncomputable def bA (u u' : WQ m D) : Matrix (Fin 2) (Fin 2) (Clf (qR M D)) :=
  1 + (ε : D) • glgPsiInv (qR M D) (bZ_even M u u')

theorem psi_bA (u u' : WQ m D) :
    glgPsiC (qR M D) (bA M u u') = 1 + (ε : D) • bZ M u u' := by
  rw [bA, glgPsiC_add', glgPsiC_one, glgPsiC_smul', glgPsiC_psiInv]

theorem bA_mem (u u' : WQ m D) : bA M u u' ∈ glgSL2 (qR M D) :=
  (glgPsiC_mem_spin_iff _).1 (by rw [psi_bA]; exact z_spin M (ε : D) eps_mul_eps u u')

theorem bA_red (u u' : WQ m D) : (FW M pR).mapMatrix (bA M u u') = 1 := by
  rw [bA, map_add, map_one]
  have : (FW M pR).mapMatrix ((ε : D) • glgPsiInv (qR M D) (bZ_even M u u')) = 0 :=
    Matrix.ext fun i j => by simp [FW_smul']
  rw [this, add_zero]

theorem rho_bA (u u' v : WQ m D) : rho M (bA M u u') v = v + (ε : D) • bT M u u' v := by
  have h : bA M u u' * glgMx (q := qR M D) v * matTau (qR M D) (bA M u u') =
      glgMx (q := qR M D) (v + (ε : D) • bT M u u' v) := by
    apply glgPsiC_injective
    rw [glgPsiC_mul, glgPsiC_mul, glgPsiC_Mx, glgPsiC_Mx, ← conj_z M (ε : D) eps_mul_eps u u' v]
    simp only [mul_assoc]
    rw [glgPsiC_tau, psi_bA]
  rw [rho_apply, h, readoff_glgMx]

/-- `A` as an element of `SL_2(Clf(q_D))`. -/
noncomputable def bAg (u u' : WQ m D) : glgSL2Subgroup (qR M D) :=
  ⟨⟨bA M u u', (glgGL2Submonoid_mem _).2 (bA_mem M u u').1⟩,
    (glgSL2Subgroup_mem_iff _).2 (bA_mem M u u')⟩

theorem phi_bAg_red (u u' : WQ m D) :
    pR.mapMatrix (((Phi M D (bAg M u u')) : (Matrix (Fin (kk m)) (Fin (kk m)) D)ˣ) :
      Matrix (Fin (kk m)) (Fin (kk m)) D) = 1 := by
  rw [Phi_natural M pR (bAg M u u')]
  have : sl2Map M pR (bAg M u u') = 1 := Subtype.ext (Subtype.ext (bA_red M u u'))
  rw [this, map_one, Units.val_one]

/-- The tangent vector `X = Phi(A) - 1` (over `ε`). -/
noncomputable def genX (u u' : WQ m D) : Matrix (Fin (kk m)) (Fin (kk m)) ℝ :=
  (((Phi M D (bAg M u u')) : (Matrix (Fin (kk m)) (Fin (kk m)) D)ˣ) :
    Matrix (Fin (kk m)) (Fin (kk m)) D).map TrivSqZeroExt.snd

theorem phi_bAg_eq (u u' : WQ m D) :
    Phi M D (bAg M u u') = tU (ε : D) eps_mul_eps (genX M u u') :=
  Units.ext (tU_of_fst _ (phi_bAg_red M u u'))

theorem genX_mem (u u' : WQ m D) : genX M u u' ∈ schemeLieSet (SL2C M) :=
  (mem_schemeLieSet_iff _ _).2 (MonoidHom.mem_range.2 ⟨bAg M u u', phi_bAg_eq M u u'⟩)

theorem dFun_genX (hM : (M + Mᵀ).det ≠ 0) (u u' : WQ m D) :
    dFun (Psi M hM) (genX M u u') (genX_mem M u u') =
      (rhoMat M (bA M u u')).map TrivSqZeroExt.snd := by
  have hg : (⟨tU (ε : D) eps_mul_eps (genX M u u'),
      (mem_schemeLieSet_iff _ _).1 (genX_mem M u u')⟩ : (SL2C M).pts D) =
      MonoidHom.ofInjective (Phi_injective M D) (bAg M u u') :=
    Subtype.ext (phi_bAg_eq M u u').symm
  have hF := fmap_tU (Psi M hM) (genX M u u') (genX_mem M u u')
  rw [hg] at hF
  have hv := congrArg Units.val hF
  rw [psi_val] at hv
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, ← tU_snd (dFun (Psi M hM) (genX M u u') (genX_mem M u u')) i j, ← hv]
  rfl

theorem polar_eVec {R : Type} [CommRing R] (x y : Fin (3 + m) → R) :
    QuadraticMap.polar (glgQ (qR M R)) ((eVec : WQ m R ≃ₗ[R] _).symm x)
      ((eVec : WQ m R ≃ₗ[R] _).symm y) =
      -(x ⬝ᵥ ((bigU M).map (Int.cast : ℤ → R) *ᵥ y) +
        y ⬝ᵥ ((bigU M).map (Int.cast : ℤ → R) *ᵥ x)) := by
  have hq : ∀ z : Fin (3 + m) → R, glgQ (qR M R) ((eVec : WQ m R ≃ₗ[R] _).symm z) =
      -(z ⬝ᵥ (bigU M).map (Int.cast : ℤ → R) *ᵥ z) := fun z => by
    have h := quad_eVec M ((eVec : WQ m R ≃ₗ[R] _).symm z)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h, neg_neg]
  rw [QuadraticMap.polar, ← map_add, hq, hq, hq]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

theorem polar_single (x y : Fin (3 + m)) :
    QuadraticMap.polar (glgQ (qR M D)) ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single x 1))
      ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single y 1)) =
      -(((bigU M x y : ℤ) : D) + ((bigU M y x : ℤ) : D)) := by
  rw [polar_eVec]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The generator `2 (E_{ba} - E_{ab}) B` of `so(B)`, `B = SOSemisimple.gram (bigU M)`. -/
noncomputable def Yg (a b : Fin (3 + m)) : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ :=
  Matrix.of fun i j => 2 * ((if i = b then SOSemisimple.gram (bigU M) a j else 0) -
    (if i = a then SOSemisimple.gram (bigU M) b j else 0))

theorem rhoMat_bA_snd (a b i j : Fin (3 + m)) :
    (rhoMat M (bA M ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single a 1))
      ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single b 1))) i j).snd = Yg M a b i j := by
  have h1 := congrFun (rhoMat_mulVec M (bA M ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single a 1))
      ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single b 1))) (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h1
  rw [h1, rho_bA, map_add, map_smul, LinearEquiv.apply_symm_apply, bT, map_smul, map_sub,
    map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    polar_single, polar_single]
  have h2 : (2 : D).fst = 2 := by
    rw [show (2 : D) = ((2 : ℕ) : D) by norm_num, TrivSqZeroExt.fst_natCast]; norm_num
  simp only [Yg, SOSemisimple.gram, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.map_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp [h2] <;> ring

theorem gen_exists (hM : (M + Mᵀ).det ≠ 0) (a b : Fin (3 + m)) :
    ∃ x : lieSub (SL2C M), ((dF (Psi M hM) x : lieSub (SOQ (bigU M))) :
      Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) = Yg M a b := by
  refine ⟨⟨genX M _ _, genX_mem M ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single a 1))
    ((eVec : WQ m D ≃ₗ[D] _).symm (Pi.single b 1))⟩, ?_⟩
  rw [dF_apply]
  change dFun (Psi M hM) (genX M _ _) (genX_mem M _ _) = _
  rw [dFun_genX]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, rhoMat_bA_snd]

theorem gram_det_ne (hM : (M + Mᵀ).det ≠ 0) : (SOSemisimple.gram (bigU M)).det ≠ 0 := by
  rw [det_gram_bigU]
  have : ((M + Mᵀ).det : ℝ) ≠ 0 := by exact_mod_cast hM
  positivity

theorem so_decomp (hM : (M + Mᵀ).det ≠ 0) (Y : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)
    (hY : Y ∈ skewAdjointMatricesLieSubalgebra (SOSemisimple.gram (bigU M))) :
    ∑ a, ∑ b, ((Y * (SOSemisimple.gram (bigU M))⁻¹) b a / 4) • Yg M a b = Y := by
  set G := SOSemisimple.gram (bigU M)
  set N := Y * G⁻¹
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (gram_det_ne M hM)
  have hNG : N * G = Y := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hYs := (mem_so_iff _ _).1 hY
  have hNtG : Nᵀ * G = -Y := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gram_transpose, Matrix.mul_assoc, hYs,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  refine Matrix.ext fun i j => ?_
  have e1 := congrFun (congrFun hNG i) j
  have e2 := congrFun (congrFun hNtG i) j
  rw [Matrix.mul_apply] at e1 e2
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at e2
  have hterm : ∀ a b, (N b a / 4) * (2 * ((if i = b then G a j else 0) -
      (if i = a then G b j else 0))) =
      (if i = b then N b a * G a j / 2 else 0) - (if i = a then N b a * G b j / 2 else 0) := by
    intro a b; split_ifs <;> ring
  have h1 : ∑ a, ∑ b, (if i = b then N b a * G a j / 2 else 0) = ∑ a, N i a * G a j / 2 := by
    simp
  have h2 : ∑ a, ∑ b, (if i = a then N b a * G b j / 2 else 0) = ∑ b, N b i * G b j / 2 := by
    rw [Finset.sum_comm]; simp
  simp only [Matrix.sum_apply, Matrix.smul_apply, Yg, Matrix.of_apply, smul_eq_mul]
  change ∑ a, ∑ b, N b a / 4 * (2 * ((if i = b then G a j else 0) -
    (if i = a then G b j else 0))) = Y i j
  simp only [hterm, Finset.sum_sub_distrib]
  rw [h1, h2, ← Finset.sum_div, ← Finset.sum_div, e1, e2]
  ring

theorem dF_Psi_surj (hM : (M + Mᵀ).det ≠ 0) (Y : Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ)
    (hY : Y ∈ skewAdjointMatricesLieSubalgebra (SOSemisimple.gram (bigU M))) :
    ∃ x : lieSub (SL2C M), ((dF (Psi M hM) x : lieSub (SOQ (bigU M))) :
      Matrix (Fin (3 + m)) (Fin (3 + m)) ℝ) = Y := by
  choose xs hxs using gen_exists M hM
  refine ⟨∑ a, ∑ b, ((Y * (SOSemisimple.gram (bigU M))⁻¹) b a / 4) • xs a b, ?_⟩
  rw [map_sum]
  simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hxs]
  exact so_decomp M hM Y hY

theorem lieSub_SOQ_eq (hM : (M + Mᵀ).det ≠ 0) :
    lieSub (SOQ (bigU M)) = skewAdjointMatricesLieSubalgebra (SOSemisimple.gram (bigU M)) :=
  SetLike.coe_injective (by rw [coe_lieSub]; exact schemeLieSet_SOQ _ (gram_det_ne M hM))

/-- **`dΨ : Lie(SL_2(Clf_q)) ≅ so(B)`** as real Lie algebras. -/
noncomputable def dPsiEquiv (hM : (M + Mᵀ).det ≠ 0) :
    lieSub (SL2C M) ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (SOSemisimple.gram (bigU M)) :=
  LieEquiv.ofBijective ((LieSubalgebra.inclusion (lieSub_SOQ_eq M hM).le).comp (dF (Psi M hM)))
    ⟨by
      rw [LieHom.coe_comp]
      exact (LieSubalgebra.inclusion_injective _).comp (dF_Psi_injective M hM),
    fun y => by
      obtain ⟨x, hx⟩ := dF_Psi_surj M hM y.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

open LieAlgebra in
/-- **`hG` discharged**: `SL_2(Clf_q)` is semisimple (`IsSemisimpleScheme (SL2C M)`) whenever
`det(M + Mᵀ) ≠ 0`. -/
theorem isSemisimpleScheme_SL2C (hM : (M + Mᵀ).det ≠ 0) : IsSemisimpleScheme (SL2C M) := by
  have : IsSemisimple ℝ (skewAdjointMatricesLieSubalgebra (SOSemisimple.gram (bigU M))) :=
    isSemisimple_so (by omega) (gram_transpose _) (gram_det_ne M hM)
  have : IsKilling ℝ (skewAdjointMatricesLieSubalgebra (SOSemisimple.gram (bigU M))) := inferInstance
  have := isKilling_of_equiv (dPsiEquiv M hM).symm
  exact ⟨lieSub (SL2C M), coe_lieSub _, inferInstance⟩

end Surj

section Packaged

open CliffAuto.Clifford CliffAuto.Representability CliffAuto.Orders
open CliffAuto.Arithmeticity.DischargePsi CliffAuto.Arithmeticity.ConstructPsi
open CliffAuto.Orders.ClosedUnderConj MeasureTheory

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (hM : (M + Mᵀ).det ≠ 0)

/-- `thm:arithmeticity` (`ConstructPsi.thm_arithmeticity_Psi`) with `hG` discharged. -/
theorem thm_arithmeticity_Psi' (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map φ) :=
  thm_arithmeticity_Psi M hM hMorrisBB O hO hOs Γ hΓ (isSemisimpleScheme_SL2C M hM) hconn φ hσ

/-- `thm:arithmeticity` for `φ = ψ` (`ConstructPsi.thm_arithmeticity_Psi_psi`) with `hG`
discharged. -/
theorem thm_arithmeticity_Psi_psi' (hMorrisBB : MorrisCommensurableImage)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M)) :
    IsSSArithmetic (OQc (bigU M)) (Γ.map (psiOf M (Psi M hM) hconn)) :=
  thm_arithmeticity_Psi_psi M hM hMorrisBB O hO hOs Γ hΓ (isSemisimpleScheme_SL2C M hM) hconn

/-- `thm:arithmeticity-main`, discreteness, with `hG` discharged. -/
theorem arithmeticity_main_discrete_Psi' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g) :
    IsDiscrete ((Γ.map φ : Subgroup (OQc (bigU M))) : Set (OQc (bigU M))) :=
  arithmeticity_main_discrete_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C M hM) hconn φ hσ

set_option synthInstance.maxHeartbeats 200000 in
/-- Proper discontinuity, with `hG` discharged. -/
theorem arithmeticity_main_properlyDiscontinuous_Psi' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g)
    (K : Subgroup (OQc (bigU M))) (hK : IsCompact (K : Set (OQc (bigU M)))) :
    ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M)) ∧
      ProperlyDiscontinuousSMul (Γ.map φ) (OQc (bigU M) ⧸ K) :=
  arithmeticity_main_properlyDiscontinuous_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C M hM) hconn φ hσ K hK

set_option synthInstance.maxHeartbeats 200000 in
/-- Discrete orbits on `O_Q(ℝ)°/K`, with `hG` discharged. -/
theorem arithmeticity_main_orbit_isDiscrete_Psi' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
    (hconn : ∀ g, (Psi M hM).map ℝ (iota M g) ∈ OQc (bigU M))
    (φ : SL2Q M →* OQc (bigU M))
    (hσ : ∃ σ : OQc (bigU M) ≃ₜ* OQc (bigU M), ∀ g, σ (psiOf M (Psi M hM) hconn g) = φ g)
    (K : Subgroup (OQc (bigU M))) [T2Space (OQc (bigU M) ⧸ K)]
    [LocallyCompactSpace (OQc (bigU M) ⧸ K)] (hK : IsCompact (K : Set (OQc (bigU M))))
    (x : OQc (bigU M) ⧸ K) :
    IsDiscrete (MulAction.orbit (Γ.map φ) x) :=
  arithmeticity_main_orbit_isDiscrete_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C M hM) hconn φ hσ K hK x

/-- Finite volume, with `hG` discharged. -/
theorem arithmeticity_main_finiteVolume_Psi' (hMorrisBB : MorrisCommensurableImage)
    (hBHC : BorelHarishChandra)
    (O : Subring (Clf (qR M ℚ))) (hO : IsOrder O)
    (hOs : IsStarStable (qR M ℚ) O) (Γ : Subgroup (SL2Q M))
    (hΓ : ∀ g, g ∈ Γ ↔ ∀ i j, jQ M g i j ∈ O)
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
  arithmeticity_main_finiteVolume_Psi M hM hMorrisBB hBHC O hO hOs Γ hΓ
    (isSemisimpleScheme_SL2C M hM) hconn φ hσ K ν μ

end Packaged


end CliffAuto.Arithmeticity.SL2Semisimple
