import CliffAuto.Representability.GroupSchemes
import CliffAuto.Representability.SpinMuTwoFiniteFreeBigFppfNoMatrix

/-!
# The orthogonal group scheme `O_q`

For `thm:short-exact-sequence`, clause (B) (auto-tex L3594–L3614), the target of
`π : Spin_q → O_q` is the orthogonal group scheme of `q`. The manuscript does not
define `O_q`; this module takes the natural reading: the affine `ℤ`-group scheme
representing `R ↦ O(q_R)`, the group of `R`-linear automorphisms of `R ⊗[ℤ] W`
preserving the base-changed form `q_R`. No nondegeneracy is assumed (so the
construction covers degenerate forms and forms at `2`).

## Construction (NIGHT-QUEUE item 97, ITEM35-PLAN.md step B1)

For any `CliffFamily` `CF` (free quadratic modules `(V_R, Q_R)` with compatible bases):

* `CF.orthSub R : Subgroup (Matrix (Fin n) (Fin n) R)ˣ` — invertible matrices whose
  linear map (in the basis `CF.b R`) preserves `Q_R`;
* `CF.orthToLinearEquiv R` identifies it with the isometric linear automorphisms
  (`orthToLinearEquiv_injective`, `mem_range_orthToLinearEquiv_iff`);
* `CF.orthFunctor : CommRingCat ⥤ GrpCat` and its representability
  `CF.orthIso` by `coordRing CF.orthPolys`: coordinates are the entries of `A` and
  of `A⁻¹`; equations are `AB = 1`, `BA = 1`, `Q(Ae_i) = Q(e_i)` and
  `polar Q (Ae_i) (Ae_j) = polar Q e_i e_j` (a quadratic form is determined by its
  values and polar values on a basis, `quadraticForm_eq_of_basis`);
* `orthGrp CF : Grp Scheme`, an affine group scheme (`orthGrp_isAffine`) with
  `orthGrpYonedaIso CF : yonedaGrp.obj (orthGrp CF) ≅ Scheme.Γ ⋙ CF.orthFunctor`.

`OrthogonalGroupScheme.orthGrpQ b q` specializes to the finite-free family of a
quadratic form `q` on `W` with basis `b`, where `V_R = R ⊗[ℤ] W` and
`Q_R = -(q_R)` (the paper's Clifford sign convention); isometries of `-(q_R)` are
exactly isometries of `q_R` (`isometry_iff_baseChangedForm`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code, lean-auto
child for NIGHT-QUEUE item 97) on 2026-11-17 for Taylor Dupuy. Kernel-checked;
fidelity not reviewed by a human.
-/

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace CliffAuto.Representability

universe u

/-- A quadratic form is determined by its values and its polar values on a basis. -/
theorem quadraticForm_eq_of_basis {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Q₁ Q₂ : QuadraticForm R V} (bm : Module.Basis ι R V)
    (h₁ : ∀ i, Q₁ (bm i) = Q₂ (bm i))
    (h₂ : ∀ i j, QuadraticMap.polar Q₁ (bm i) (bm j) = QuadraticMap.polar Q₂ (bm i) (bm j)) :
    Q₁ = Q₂ := by
  ext x
  rw [← QuadraticMap.sum_polar_sub_repr_sq Q₁ bm x, ← QuadraticMap.sum_polar_sub_repr_sq Q₂ bm x]
  have e1 : QuadraticMap.polarSym2 Q₁ ∘ Sym2.map bm = QuadraticMap.polarSym2 Q₂ ∘ Sym2.map bm := by
    funext z
    induction z using Sym2.ind with
    | h i j => simp [h₂]
  have e2 : (Q₁ ∘ bm) = Q₂ ∘ bm := funext h₁
  rw [e1, e2]

namespace CliffFamily

variable (CF : CliffFamily.{u})

section Pointwise

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Base change of basis coordinates: `[g_f w]_i = f([w]_i)`. -/
theorem repr_g (f : R →+* S) (w : CF.V R) (i : Fin CF.n) :
    (CF.b S).repr (CF.g f w) i = f ((CF.b R).repr w i) := by
  conv_lhs => rw [← (CF.b R).sum_repr w]
  rw [map_sum]
  simp only [LinearMap.map_smulₛₗ, CF.hb]
  rw [map_sum, Finset.sum_apply']
  simp [Finsupp.single_apply]

/-- Base change commutes with the linear map of a matrix. -/
theorem g_toLin (f : R →+* S) (A : Matrix (Fin CF.n) (Fin CF.n) R) (v : CF.V R) :
    CF.g f (Matrix.toLin (CF.b R) (CF.b R) A v) =
      Matrix.toLin (CF.b S) (CF.b S) (f.mapMatrix A) (CF.g f v) := by
  have key : ∀ {R' : Type u} [CommRing R'] (A' : Matrix (Fin CF.n) (Fin CF.n) R') (w : CF.V R'),
      (CF.b R').repr (Matrix.toLin (CF.b R') (CF.b R') A' w) = Matrix.mulVec A' ((CF.b R').repr w) := by
    intro R' _ A' w
    rw [← LinearMap.toMatrix_mulVec_repr (CF.b R') (CF.b R'), LinearMap.toMatrix_toLin]
  apply (CF.b S).repr.injective
  ext i
  rw [repr_g, key, key, RingHom.map_mulVec]
  congr 1
  funext j
  exact (repr_g CF f v j).symm

/-- The polar form is natural under base change. -/
theorem polar_g (f : R →+* S) (x y : CF.V R) :
    f (QuadraticMap.polar (CF.Q R) x y) = QuadraticMap.polar (CF.Q S) (CF.g f x) (CF.g f y) := by
  simp only [QuadraticMap.polar, map_sub, ← CF.hg, map_add]

/-- The `Q`-value equation `Q(A e_i) - Q(e_i)`. -/
def qEq (A : Matrix (Fin CF.n) (Fin CF.n) R) (i : Fin CF.n) : R :=
  CF.Q R (Matrix.toLin (CF.b R) (CF.b R) A (CF.b R i)) - CF.Q R (CF.b R i)

/-- The polar equation `polar Q (A e_i) (A e_j) - polar Q e_i e_j`. -/
def pEq (A : Matrix (Fin CF.n) (Fin CF.n) R) (i j : Fin CF.n) : R :=
  QuadraticMap.polar (CF.Q R) (Matrix.toLin (CF.b R) (CF.b R) A (CF.b R i))
      (Matrix.toLin (CF.b R) (CF.b R) A (CF.b R j)) -
    QuadraticMap.polar (CF.Q R) (CF.b R i) (CF.b R j)

theorem qEq_map (f : R →+* S) (A : Matrix (Fin CF.n) (Fin CF.n) R) (i : Fin CF.n) :
    f (CF.qEq A i) = CF.qEq (f.mapMatrix A) i := by
  simp only [qEq, map_sub, ← CF.hg, g_toLin, CF.hb]

theorem pEq_map (f : R →+* S) (A : Matrix (Fin CF.n) (Fin CF.n) R) (i j : Fin CF.n) :
    f (CF.pEq A i j) = CF.pEq (f.mapMatrix A) i j := by
  simp only [pEq, map_sub, polar_g, g_toLin, CF.hb]

/-- `A` is an isometry matrix: its linear map preserves `Q_R`. -/
def IsIsomMat (A : Matrix (Fin CF.n) (Fin CF.n) R) : Prop :=
  ∀ v, CF.Q R (Matrix.toLin (CF.b R) (CF.b R) A v) = CF.Q R v

theorem isIsomMat_iff (A : Matrix (Fin CF.n) (Fin CF.n) R) :
    CF.IsIsomMat A ↔ (∀ i, CF.qEq A i = 0) ∧ ∀ i j, CF.pEq A i j = 0 := by
  constructor
  · intro h
    refine ⟨fun i => by rw [qEq, h, sub_self], fun i j => by
      rw [pEq, QuadraticMap.polar, QuadraticMap.polar, ← map_add, h, h, h, sub_self]⟩
  · rintro ⟨h1, h2⟩ v
    have := quadraticForm_eq_of_basis (Q₁ := (CF.Q R).comp (Matrix.toLin (CF.b R) (CF.b R) A))
      (Q₂ := CF.Q R) (CF.b R) (fun i => sub_eq_zero.1 (h1 i)) (fun i j => by
        have h := sub_eq_zero.1 (h2 i j)
        rw [QuadraticMap.polar, QuadraticMap.polar] at h ⊢
        simpa only [QuadraticMap.comp_apply, map_add] using h)
    exact congrArg (fun Q : QuadraticForm R (CF.V R) => Q v) this

theorem isIsomMat_map (f : R →+* S) {A : Matrix (Fin CF.n) (Fin CF.n) R}
    (hA : CF.IsIsomMat A) : CF.IsIsomMat (f.mapMatrix A) := by
  rw [isIsomMat_iff] at hA ⊢
  exact ⟨fun i => by rw [← qEq_map, hA.1 i, map_zero],
    fun i j => by rw [← pEq_map, hA.2 i j, map_zero]⟩

variable (R) in
/-- The orthogonal group `O(Q_R)`, as invertible matrices in the basis `CF.b R`. -/
def orthSub : Subgroup (Matrix (Fin CF.n) (Fin CF.n) R)ˣ where
  carrier := {A | CF.IsIsomMat A.val}
  one_mem' := by
    intro v
    simp [Matrix.toLin_one]
  mul_mem' := by
    intro A B hA hB v
    change CF.Q R (Matrix.toLin (CF.b R) (CF.b R) (A.val * B.val) v) = _
    rw [Matrix.toLin_mul (CF.b R) (CF.b R) (CF.b R), LinearMap.comp_apply, hA, hB]
  inv_mem' := by
    intro A hA v
    have h := hA (Matrix.toLin (CF.b R) (CF.b R) (A⁻¹).val v)
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul (CF.b R) (CF.b R) (CF.b R)] at h
    change CF.Q R (Matrix.toLin (CF.b R) (CF.b R) (A * A⁻¹).val v) = _ at h
    rw [mul_inv_cancel, Units.val_one, Matrix.toLin_one, LinearMap.id_apply] at h
    exact h.symm

/-- `O(Q_R) → O(Q_S)`, applying `f` to the matrix entries. -/
def orthMap (f : R →+* S) : CF.orthSub R →* CF.orthSub S where
  toFun A := ⟨⟨f.mapMatrix A.1.val, f.mapMatrix A.1.inv,
      by rw [← map_mul, A.1.val_inv, map_one], by rw [← map_mul, A.1.inv_val, map_one]⟩,
    CF.isIsomMat_map f A.2⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    exact map_one f.mapMatrix
  map_mul' A B := by
    apply Subtype.ext; apply Units.ext
    exact map_mul f.mapMatrix A.1.val B.1.val

@[simp] theorem orthMap_val (f : R →+* S) (A : CF.orthSub R) :
    ((CF.orthMap f A : CF.orthSub S) : (Matrix (Fin CF.n) (Fin CF.n) S)ˣ).val =
      f.mapMatrix (A : (Matrix (Fin CF.n) (Fin CF.n) R)ˣ).val := rfl

variable (R) in
/-- An element of `O(Q_R)` as an `R`-linear automorphism of `V_R`. -/
def orthToLinearEquiv : CF.orthSub R →* (CF.V R ≃ₗ[R] CF.V R) where
  toFun A := Matrix.toLinOfInv (CF.b R) (CF.b R) (A.1.mul_inv) (A.1.inv_mul)
  map_one' := by
    ext v
    simp [Matrix.toLinOfInv, Matrix.toLin_one]
  map_mul' A B := by
    ext v
    change Matrix.toLin (CF.b R) (CF.b R) (A.1.val * B.1.val) v = _
    rw [Matrix.toLin_mul (CF.b R) (CF.b R) (CF.b R)]
    rfl

@[simp] theorem orthToLinearEquiv_apply (A : CF.orthSub R) (v : CF.V R) :
    CF.orthToLinearEquiv R A v = Matrix.toLin (CF.b R) (CF.b R) A.1.val v := rfl

/-- The linear automorphism of an element of `O(Q_R)` preserves `Q_R`. -/
theorem orthToLinearEquiv_isometry (A : CF.orthSub R) (v : CF.V R) :
    CF.Q R (CF.orthToLinearEquiv R A v) = CF.Q R v := A.2 v

theorem orthToLinearEquiv_injective : Function.Injective (CF.orthToLinearEquiv R) := by
  intro A B h
  apply Subtype.ext
  apply Units.ext
  have h' : Matrix.toLin (CF.b R) (CF.b R) A.1.val = Matrix.toLin (CF.b R) (CF.b R) B.1.val :=
    LinearMap.ext fun v => congrArg (fun e : CF.V R ≃ₗ[R] CF.V R => e v) h
  exact (Matrix.toLin (CF.b R) (CF.b R)).injective h'

/-- An element of `O(Q_R)` built from an isometric linear map with a two-sided inverse. -/
def orthOfLinear (e e' : CF.V R →ₗ[R] CF.V R) (h1 : e.comp e' = LinearMap.id)
    (h2 : e'.comp e = LinearMap.id) (he : ∀ v, CF.Q R (e v) = CF.Q R v) : CF.orthSub R :=
  ⟨⟨LinearMap.toMatrix (CF.b R) (CF.b R) e, LinearMap.toMatrix (CF.b R) (CF.b R) e',
    by rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, h1, LinearMap.toMatrix_id],
    by rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, h2, LinearMap.toMatrix_id]⟩,
    fun v => by
      change CF.Q R (Matrix.toLin (CF.b R) (CF.b R) (LinearMap.toMatrix (CF.b R) (CF.b R) e) v) = _
      rw [Matrix.toLin_toMatrix, he]⟩

@[simp] theorem orthToLinearEquiv_orthOfLinear (e e' : CF.V R →ₗ[R] CF.V R) (h1 h2 he)
    (v : CF.V R) : CF.orthToLinearEquiv R (CF.orthOfLinear e e' h1 h2 he) v = e v := by
  simp [orthOfLinear, Matrix.toLin_toMatrix]

/-- `O(Q_R)` is exactly the group of `Q_R`-isometric linear automorphisms of `V_R`. -/
theorem mem_range_orthToLinearEquiv_iff (e : CF.V R ≃ₗ[R] CF.V R) :
    e ∈ (CF.orthToLinearEquiv R).range ↔ ∀ v, CF.Q R (e v) = CF.Q R v := by
  constructor
  · rintro ⟨A, rfl⟩ v
    exact CF.orthToLinearEquiv_isometry A v
  · intro he
    refine ⟨CF.orthOfLinear e.toLinearMap e.symm.toLinearMap ?_ ?_ he, ?_⟩
    · ext v; simp
    · ext v; simp
    · ext v; exact CF.orthToLinearEquiv_orthOfLinear _ _ _ _ he v

end Pointwise

/-- The group functor `R ↦ O(Q_R)`. -/
def orthFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (CF.orthSub R)
  map f := GrpCat.ofHom (CF.orthMap f.hom)
  map_id R := by
    apply GrpCat.hom_ext; ext x : 1; apply Subtype.ext; apply Units.ext; ext i j; rfl
  map_comp f g := by
    apply GrpCat.hom_ext; ext x : 1; apply Subtype.ext; apply Units.ext; ext i j; rfl

/-! ### Representability -/

/-- Coordinates: the entries of `A` (left) and of `A⁻¹` (right). -/
abbrev OrthIdx : Type := (Fin CF.n × Fin CF.n) ⊕ (Fin CF.n × Fin CF.n)

/-- The matrix `A` of a coordinate point. -/
def matA {R : Type u} [CommRing R] (c : CF.OrthIdx → R) : Matrix (Fin CF.n) (Fin CF.n) R :=
  Matrix.of fun i j => c (Sum.inl (i, j))

/-- The matrix `B = A⁻¹` of a coordinate point. -/
def matB {R : Type u} [CommRing R] (c : CF.OrthIdx → R) : Matrix (Fin CF.n) (Fin CF.n) R :=
  Matrix.of fun i j => c (Sum.inr (i, j))

theorem matA_comp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (c : CF.OrthIdx → R) :
    CF.matA (f ∘ c) = f.mapMatrix (CF.matA c) := by ext; rfl

theorem matB_comp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (c : CF.OrthIdx → R) :
    CF.matB (f ∘ c) = f.mapMatrix (CF.matB c) := by ext; rfl

/-- The equations `(AB - 1)_{ij}`. -/
def eqAB : Fin CF.n × Fin CF.n → NatPoly.{u} CF.OrthIdx := fun p =>
  ⟨fun R _ c => (CF.matA c * CF.matB c - 1) p.1 p.2, fun R S _ _ f c => by
    rw [matA_comp, matB_comp, ← map_mul, ← map_one f.mapMatrix, ← map_sub]; rfl⟩

/-- The equations `(BA - 1)_{ij}`. -/
def eqBA : Fin CF.n × Fin CF.n → NatPoly.{u} CF.OrthIdx := fun p =>
  ⟨fun R _ c => (CF.matB c * CF.matA c - 1) p.1 p.2, fun R S _ _ f c => by
    rw [matA_comp, matB_comp, ← map_mul, ← map_one f.mapMatrix, ← map_sub]; rfl⟩

/-- The equations `Q(A e_i) = Q(e_i)`. -/
def eqQ : Fin CF.n → NatPoly.{u} CF.OrthIdx := fun i =>
  ⟨fun R _ c => CF.qEq (CF.matA c) i, fun R S _ _ f c => by rw [matA_comp, qEq_map]⟩

/-- The equations `polar Q (A e_i) (A e_j) = polar Q e_i e_j`. -/
def eqP : Fin CF.n × Fin CF.n → NatPoly.{u} CF.OrthIdx := fun p =>
  ⟨fun R _ c => CF.pEq (CF.matA c) p.1 p.2, fun R S _ _ f c => by rw [matA_comp, pEq_map]⟩

/-- The defining equations of `O_Q`. -/
def orthPolys :
    ((Fin CF.n × Fin CF.n) ⊕ (Fin CF.n × Fin CF.n) ⊕ Fin CF.n ⊕ (Fin CF.n × Fin CF.n)) →
      NatPoly.{u} CF.OrthIdx :=
  Sum.elim CF.eqAB (Sum.elim CF.eqBA (Sum.elim CF.eqQ CF.eqP))

theorem orthPolys_iff (R : Type u) [CommRing R] (c : CF.OrthIdx → R) :
    (∀ k, (CF.orthPolys k).toFun R c = 0) ↔
      CF.matA c * CF.matB c = 1 ∧ CF.matB c * CF.matA c = 1 ∧ CF.IsIsomMat (CF.matA c) := by
  rw [CF.isIsomMat_iff]
  simp only [orthPolys, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  change ((∀ i j, (CF.matA c * CF.matB c - 1) i j = 0) ∧
    (∀ i j, (CF.matB c * CF.matA c - 1) i j = 0) ∧
    (∀ i, CF.qEq (CF.matA c) i = 0) ∧ ∀ i j, CF.pEq (CF.matA c) i j = 0) ↔ _
  have h (X : Matrix (Fin CF.n) (Fin CF.n) R) : (∀ i j, (X - 1) i j = 0) ↔ X = 1 := by
    rw [← sub_eq_zero]
    exact ⟨fun h => Matrix.ext h, fun h i j => by rw [h]; rfl⟩
  rw [h, h]

/-- Coordinates of an element of `O(Q_R)`. -/
def orthCoord {R : Type u} [CommRing R] (A : CF.orthSub R) : CF.OrthIdx → R :=
  Sum.elim (fun p => A.1.val p.1 p.2) (fun p => A.1.inv p.1 p.2)

theorem matA_orthCoord {R : Type u} [CommRing R] (A : CF.orthSub R) :
    CF.matA (CF.orthCoord A) = A.1.val := by ext; rfl

theorem matB_orthCoord {R : Type u} [CommRing R] (A : CF.orthSub R) :
    CF.matB (CF.orthCoord A) = A.1.inv := by ext; rfl

/-- `O(Q_R)` is the zero locus of `orthPolys`. -/
def orthEquiv (R : Type u) [CommRing R] : CF.orthSub R ≃ ZeroLocus CF.orthPolys R :=
  zeroLocusEquiv CF.orthPolys (X := CF.orthSub R) CF.orthCoord
    (fun A B h => by
      apply Subtype.ext; apply Units.ext
      rw [← matA_orthCoord, ← matA_orthCoord, h])
    (fun A => (CF.orthPolys_iff R _).2 (by
      rw [matA_orthCoord, matB_orthCoord]
      exact ⟨A.1.val_inv, A.1.inv_val, A.2⟩))
    (fun c hc => by
      obtain ⟨h1, h2, h3⟩ := (CF.orthPolys_iff R c).1 hc
      refine ⟨⟨⟨CF.matA c, CF.matB c, h1, h2⟩, h3⟩, ?_⟩
      funext k
      rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl)

/-- **B1, representability.** `R ↦ O(Q_R)` is represented by `ℤ[a_ij, b_ij]/(orthPolys)`. -/
def orthIso : coyoneda.obj (op (coordRing CF.orthPolys)) ≅ CF.orthFunctor ⋙ forget GrpCat :=
  coyonedaIso CF.orthPolys _ (fun R => CF.orthEquiv R)
    (fun f A => by
      funext k
      rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl)

end CliffFamily

/-- **B1.** The orthogonal group scheme `O_Q = Spec ℤ[a_ij, b_ij]/(orthPolys)`. -/
def orthGrp (CF : CliffFamily.{u}) : Grp Scheme.{u} :=
  letI := specGrpObj _ _ CF.orthIso
  Grp.mk (Spec (coordRing CF.orthPolys))

theorem orthGrp_isAffine (CF : CliffFamily.{u}) : IsAffine (orthGrp CF).X :=
  inferInstanceAs (IsAffine (Spec _))

/-- `O_Q` represents `X ↦ O(Q_{Γ(X)})` as a group functor on all schemes. -/
def orthGrpYonedaIso (CF : CliffFamily.{u}) :
    (yonedaGrp (C := Scheme.{u})).obj (orthGrp CF) ≅ Scheme.Γ ⋙ CF.orthFunctor := by
  letI := specGrpObj _ _ CF.orthIso
  exact yonedaGrpObjIsoOfRepresentableBy (Spec (coordRing CF.orthPolys))
    (Scheme.Γ ⋙ CF.orthFunctor) (specRepresentableBy _ _ CF.orthIso)

namespace OrthogonalGroupScheme

open SpinMuTwoFiniteFreeFamily SpinMuTwoFiniteFreeBigFppfNoMatrix
open SpinMuTwoFiniteFreeBaseChange Module
open scoped TensorProduct

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

/-- The finite-free Clifford family of `q` (basis `b`, describing matrix chosen internally):
`V_R = R ⊗[ℤ] W`, `Q_R = -(q_R)`. -/
abbrev family (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) : CliffFamily.{0} :=
  finiteFreeFamily b q (describingMatrix b q) (describingMatrix_spec b q)

/-- **B1.** `O_q`, the affine `ℤ`-group scheme of isometries of `q`. -/
abbrev orthGrpQ (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) : Grp Scheme.{0} :=
  orthGrp (family b q)

/-- The sign convention is harmless: isometries of `-(q_R)` are isometries of `q_R`. -/
theorem isometry_iff_baseChangedForm (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (R : Type) [CommRing R] (e : R ⊗[ℤ] W ≃ₗ[R] R ⊗[ℤ] W) :
    (∀ v, (family b q).Q R (e v) = (family b q).Q R v) ↔
      ∀ v, baseChangedForm b q R (e v) = baseChangedForm b q R v := by
  simp only [family, finiteFreeFamily, neg_apply, neg_inj]

/-- **B1, summary.** `O_q` is an affine group scheme over `ℤ` whose points over every
scheme `X` (with `R = Γ(X)`) are, as a group, the `R`-linear automorphisms of
`R ⊗[ℤ] W` preserving `q_R`. -/
theorem orthGrpQ_spec (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    IsAffine (orthGrpQ b q).X ∧
      Nonempty ((yonedaGrp (C := Scheme)).obj (orthGrpQ b q) ≅
        Scheme.Γ ⋙ (family b q).orthFunctor) ∧
      ∀ (R : Type) [CommRing R],
        Function.Injective ((family b q).orthToLinearEquiv R) ∧
        ∀ e : R ⊗[ℤ] W ≃ₗ[R] R ⊗[ℤ] W,
          e ∈ ((family b q).orthToLinearEquiv R).range ↔
            ∀ v, baseChangedForm b q R (e v) = baseChangedForm b q R v := by
  refine ⟨orthGrp_isAffine _, ⟨orthGrpYonedaIso _⟩, fun R _ => ⟨?_, fun e => ?_⟩⟩
  · exact (family b q).orthToLinearEquiv_injective
  · rw [(family b q).mem_range_orthToLinearEquiv_iff, isometry_iff_baseChangedForm]

end OrthogonalGroupScheme

end CliffAuto.Representability
