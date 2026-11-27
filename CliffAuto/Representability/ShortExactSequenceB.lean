import CliffAuto.Representability.OrthogonalGroupScheme
import CliffAuto.Representability.SpinOrthogonalAction
import CliffAuto.Representability.ShortExactSequenceA

/-!
# `thm:short-exact-sequence`, clause (B): `π : Spin_q → O_q` factors through `PSpin_q`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`,
Theorem `thm:short-exact-sequence` (line 3594), clause at L3600:

> The morphism $\pi:\Spin_q\to\O_q$, $u\mapsto \pi_u$, where $\pi_u(x) = uxu^*$ on
> imaginary Clifford vectors $x$, factors through a morphism of $\ZZ$-group schemes
> $\overline{\pi}:\PSpin_q\to\O_q$.

Main declaration: `ShortExactSequenceB.thm_short_exact_sequence_B`.

## Steps (ITEM35-PLAN.md B2, B3)

* B2 (pointwise, any `CliffFamily`): `CliffFamily.spinToOrth R : Spin(Q_R) →* O(Q_R)`,
  `u ↦ π_u`, with `ι(π_u v) = u ι(v) u*` (`spinToOrth_spec`), natural in `R`
  (`spinToOrthNat`), trivial on `μ₂` (`spinToOrth_muTwo`).
* B2 (schemes): `spinToOrthGrp b q : spinGrpQ M ⟶ orthGrpQ b q`, a morphism of affine
  `ℤ`-group schemes obtained by Yoneda (`yonedaGrpFullyFaithful.preimage`); its values on
  `X`-points are `u ↦ π_u` (`spinToOrthGrp_points`); it kills the scalar subgroup scheme
  (`scalarGrpHomQ_comp_spinToOrthGrp`).
* B3: on the big fppf site, `piSheaf : Spin_q ⟶ O_q` kills `μ₂`, so it descends along the
  cokernel `proj_isCokernel` (clause (A)) to `piBarSheaf : PSpin_q ⟶ O_q`; since
  `PSpin_q` and `O_q` are representable and big-fppf Yoneda is fully faithful, this is
  `bigFppfYonedaGroup.map (piBar b q)` for a unique morphism of group schemes
  `piBar b q : PSpin_q ⟶ O_q`.

## Divergences / conventions

* `O_q` is not defined in the manuscript; it is taken to be the affine group scheme of all
  isometries of `q` (`OrthogonalGroupScheme.orthGrpQ`), with no nondegeneracy assumption.
  This matches `rem:spin-sequence-at-2` ("matrices preserving `Q`").
* As in clause (A), a basis `b` of `W` is chosen, and `Spin_q`, `PSpin_q` are the chosen
  models of clause (A) (`spinGrpQ M` for `M = describingMatrix b q`, and
  `candidateAbsoluteGroup M`). The scheme-level factorization (conjunct 3) is stated for
  the chosen-Hopf Spin model, related to `spinGrpQ M` by Codex's `chosenHopfToSpinGrpQIso`.
* Imaginary Clifford vectors are `ι(W_R)` with `W_R = R ⊗[ℤ] W`; `π_u` is recorded as the
  linear automorphism `v ↦ ι⁻¹(u ι(v) u*)` of `W_R`. The Clifford algebra is Mathlib's
  `CliffordAlgebra (-(q_R))` (the paper's sign convention), and `u*` is `reverse u`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code, lean-auto child
for NIGHT-QUEUE item 97) on 2026-11-17 for Taylor Dupuy. Kernel-checked; fidelity not
reviewed by a human.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite CliffordAlgebra
  CliffAuto.Clifford Module
open scoped CategoryTheory.MonObj

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

noncomputable section

namespace CliffAuto.Representability

universe u

/-! ## B2, pointwise: `u ↦ π_u` -/

namespace CliffFamily

open SpinOrthogonalAction

variable (CF : CliffFamily.{u})

/-- The vector action of Spin commutes with base change. -/
theorem spinVecAction_natural {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : CF.spinSub R) (v : CF.V R) :
    CF.g f (spinVecAction CF x v) = spinVecAction CF (CF.spinMap f x) (CF.g f v) := by
  apply iota_injective CF
  rw [← CF.Fm_ι, spinVecAction_spec, spinVecAction_spec, map_mul, map_mul, CF.Fm_reverse,
    CF.Fm_ι]
  rfl

variable (R : Type u) [CommRing R]

/-- `π : Spin(Q_R) → O(Q_R)`, `u ↦ π_u`, with `π_u(v) = ι⁻¹(u ι(v) u*)`. -/
def spinToOrth : CF.spinSub R →* CF.orthSub R where
  toFun x := CF.orthOfLinear (spinVecAction CF x) (spinVecAction CF x⁻¹)
    (by rw [← spinVecAction_mul, mul_inv_cancel, spinVecAction_one])
    (by rw [← spinVecAction_mul, inv_mul_cancel, spinVecAction_one])
    (spinVecAction_preserves_form CF x)
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change LinearMap.toMatrix (CF.b R) (CF.b R) (spinVecAction CF 1) = 1
    rw [spinVecAction_one, LinearMap.toMatrix_id]
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext
    change LinearMap.toMatrix (CF.b R) (CF.b R) (spinVecAction CF (x * y)) =
      LinearMap.toMatrix (CF.b R) (CF.b R) (spinVecAction CF x) *
        LinearMap.toMatrix (CF.b R) (CF.b R) (spinVecAction CF y)
    rw [spinVecAction_mul, ← LinearMap.toMatrix_mul]
    rfl

theorem spinToOrth_linear (x : CF.spinSub R) (v : CF.V R) :
    CF.orthToLinearEquiv R (CF.spinToOrth R x) v = spinVecAction CF x v := by
  simp only [spinToOrth, MonoidHom.coe_mk, OneHom.coe_mk, orthToLinearEquiv_orthOfLinear]

/-- The manuscript's formula: `π_u(x) = u x u*` on imaginary Clifford vectors `x = ι(v)`. -/
theorem spinToOrth_spec (x : CF.spinSub R) (v : CF.V R) :
    CliffordAlgebra.ι (CF.Q R) (CF.orthToLinearEquiv R (CF.spinToOrth R x) v) =
      (x : CF.C R) * CliffordAlgebra.ι (CF.Q R) v * reverse (x : CF.C R) := by
  rw [spinToOrth_linear, spinVecAction_spec]

/-- `π` is trivial on the scalar subgroup `μ₂`. -/
theorem spinToOrth_muTwo (ζ : rootsOfUnity 2 R) : CF.spinToOrth R (CF.muTwo R ζ) = 1 := by
  apply CF.orthToLinearEquiv_injective
  ext v
  rw [map_one, spinToOrth_linear, spinVecAction_muTwo]
  rfl

theorem spinToOrth_natural {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x : CF.spinSub R) :
    CF.orthMap f (CF.spinToOrth R x) = CF.spinToOrth S (CF.spinMap f x) := by
  apply Subtype.ext; apply Units.ext
  ext i j
  change f (LinearMap.toMatrix (CF.b R) (CF.b R) (spinVecAction CF x) i j) =
    LinearMap.toMatrix (CF.b S) (CF.b S) (spinVecAction CF (CF.spinMap f x)) i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← CF.hb f j,
    ← spinVecAction_natural, repr_g]

/-- `π` as a natural transformation of group functors on commutative rings. -/
def spinToOrthNat : CF.spinFunctor ⟶ CF.orthFunctor where
  app R := GrpCat.ofHom (CF.spinToOrth R)
  naturality R S f := by
    apply GrpCat.hom_ext
    ext x : 1
    exact (CF.spinToOrth_natural f.hom x).symm

end CliffFamily

/-! ## B2 on schemes and B3 -/

namespace ShortExactSequenceB

open SpinMuTwoFiniteFreeBigFppfNoMatrix SpinMuTwoGeneralFunctor SpinMuTwoFiniteFreeFamily
  SpinMuTwoFiniteFreeSpinFunctorIso SpinMuTwoFiniteFreeGroupYoneda
  SpinMuTwoGeneralCandidateBigFppfGroup SpinMuTwoGeneralBigFppfScalar
  SpinMuTwoFiniteFreeBigFppfProjection SpinMuTwoFiniteFreeBigFppfScalarTriangle
  SpinMuTwoGeneralChosenGroupIso ShortExactSequenceA OrthogonalGroupScheme

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

private theorem iso_inv_hom_apply {D : Type*} [Category D] {F G : D ⥤ GrpCat.{0}} (e : F ≅ G)
    (X : D) (y : G.obj X) : (e.hom.app X).hom ((e.inv.app X).hom y) = y := by
  have h := congrArg (fun φ => GrpCat.Hom.hom φ y) (e.inv_hom_id_app X)
  simpa only [GrpCat.hom_comp, MonoidHom.comp_apply, GrpCat.hom_id, MonoidHom.id_apply] using h

private theorem iso_hom_inv_apply {D : Type*} [Category D] {F G : D ⥤ GrpCat.{0}} (e : F ≅ G)
    (X : D) (y : F.obj X) : (e.inv.app X).hom ((e.hom.app X).hom y) = y := by
  have h := congrArg (fun φ => GrpCat.Hom.hom φ y) (e.hom_inv_id_app X)
  simpa only [GrpCat.hom_comp, MonoidHom.comp_apply, GrpCat.hom_id, MonoidHom.id_apply] using h

/-- A morphism of group schemes is trivial if it is trivial on all points. -/
private theorem grp_eq_zero {G H : Grp Scheme.{0}} (f : G ⟶ H)
    (hf : ∀ (X : Scheme.{0}ᵒᵖ) (x : ((yonedaGrp (C := Scheme)).obj G).obj X),
      (((yonedaGrp (C := Scheme)).map f).app X).hom x = 1) : f = 0 := by
  apply Grp.hom_ext
  have h := hf (op G.X) (𝟙 G.X)
  change 𝟙 G.X ≫ f.hom.hom = CartesianMonoidalCategory.toUnit G.X ≫ η at h
  rw [Category.id_comp] at h
  exact h

/-- The representing isomorphism of the matrix-model Spin group scheme. -/
def spinYonedaIso (M : Matrix (Fin m) (Fin m) ℤ) :
    (yonedaGrp (C := Scheme)).obj (spinGrpQ M) ≅ Scheme.Γ ⋙ (CFq.{0} M).spinFunctor := by
  letI := spinGroupScheme M
  exact yonedaGrpObjIsoOfRepresentableBy
    (Spec (coordRing ((CFq.{0} M).spinPolys (CFq.{0} M).idElem)))
    (Scheme.Γ ⋙ (CFq.{0} M).spinFunctor) (specRepresentableBy _ _ (CFq.{0} M).spinIso)

/-- `π` on points over all schemes, from the matrix-model Spin functor. -/
def spinToOrthNatQ (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Scheme.Γ ⋙ (CFq.{0} (describingMatrix b q)).spinFunctor ⟶
      Scheme.Γ ⋙ (family b q).orthFunctor :=
  Functor.whiskerLeft Scheme.Γ
    ((spinFunctorIso b q _ (describingMatrix_spec b q)).inv ≫ (family b q).spinToOrthNat)

/-- **B2.** `π : Spin_q → O_q` as a morphism of affine `ℤ`-group schemes. -/
def spinToOrthGrp (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    spinGrpQ (describingMatrix b q) ⟶ orthGrpQ b q :=
  (yonedaGrpFullyFaithful (C := Scheme)).preimage
    ((spinYonedaIso _).hom ≫ spinToOrthNatQ b q ≫ (orthGrpYonedaIso _).inv)

theorem yonedaGrp_map_spinToOrthGrp (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    (yonedaGrp (C := Scheme)).map (spinToOrthGrp b q) =
      (spinYonedaIso _).hom ≫ spinToOrthNatQ b q ≫ (orthGrpYonedaIso _).inv :=
  (yonedaGrpFullyFaithful (C := Scheme)).map_preimage _

/-- **B2, points.** On `X`-points (`R = Γ(X)`), with `Spin_q(X) = Spin(q_R)` via the
representing isomorphism `finiteFreeSpinGroupYonedaIso` and `O_q(X) = O(q_R)` via
`orthGrpYonedaIso`, the morphism `spinToOrthGrp` is `u ↦ π_u`. -/
theorem spinToOrthGrp_points (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) (X : Scheme)
    (x : (family b q).spinSub (Scheme.Γ.obj (op X))) :
    ((orthGrpYonedaIso (family b q)).hom.app (op X)).hom
      ((((yonedaGrp (C := Scheme)).map (spinToOrthGrp b q)).app (op X)).hom
        (((finiteFreeSpinGroupYonedaIso b q _ (describingMatrix_spec b q)).inv.app (op X)).hom
          x)) =
      (family b q).spinToOrth _ x := by
  rw [yonedaGrp_map_spinToOrthGrp]
  change ((orthGrpYonedaIso _).hom.app (op X)).hom (((orthGrpYonedaIso _).inv.app (op X)).hom
    (((spinToOrthNatQ b q).app (op X)).hom (((spinYonedaIso _).hom.app (op X)).hom
      (((spinYonedaIso _).inv.app (op X)).hom
        (((spinFunctorIso b q _ (describingMatrix_spec b q)).hom.app
          (Scheme.Γ.obj (op X))).hom x))))) = _
  rw [iso_inv_hom_apply, iso_inv_hom_apply]
  change (family b q).spinToOrth _ (((spinFunctorIso b q _ (describingMatrix_spec b q)).inv.app
    (Scheme.Γ.obj (op X))).hom (((spinFunctorIso b q _ (describingMatrix_spec b q)).hom.app
      (Scheme.Γ.obj (op X))).hom x)) = _
  exact congrArg ((family b q).spinToOrth _)
    (iso_hom_inv_apply (spinFunctorIso b q _ (describingMatrix_spec b q)) _ x)

/-- **B2, the manuscript's formula on points.** For `u ∈ Spin_q(X) = Spin(q_R)`
(`R = Γ(X)`), `π(u)` acts on `W_R = R ⊗[ℤ] W` by `ι(π_u(v)) = u ι(v) u*`. -/
theorem spinToOrthGrp_points_spec (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (X : Scheme) (u : (family b q).spinSub (Scheme.Γ.obj (op X)))
    (v : (family b q).V (Scheme.Γ.obj (op X))) :
    CliffordAlgebra.ι ((family b q).Q _) ((family b q).orthToLinearEquiv _
      (((orthGrpYonedaIso (family b q)).hom.app (op X)).hom
        ((((yonedaGrp (C := Scheme)).map (spinToOrthGrp b q)).app (op X)).hom
          (((finiteFreeSpinGroupYonedaIso b q _ (describingMatrix_spec b q)).inv.app
            (op X)).hom u))) v) =
      (u : (family b q).C _) * CliffordAlgebra.ι ((family b q).Q _) v *
        reverse (u : (family b q).C _) := by
  rw [spinToOrthGrp_points]
  exact (family b q).spinToOrth_spec _ u v

theorem spinFunctorIso_inv_muTwo (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (R : CommRingCat.{0}) (ζ : rootsOfUnity 2 R) :
    ((spinFunctorIso b q _ (describingMatrix_spec b q)).inv.app R).hom
        ((CFq.{0} (describingMatrix b q)).muTwo R ζ) = (family b q).muTwo R ζ := by
  have h : ((spinFunctorIso b q _ (describingMatrix_spec b q)).hom.app R).hom
      ((family b q).muTwo R ζ) = (CFq.{0} (describingMatrix b q)).muTwo R ζ :=
    spinFunctorIso_muTwo b q _ _ R ζ
  rw [← h]
  exact iso_hom_inv_apply _ _ _

/-- **B2, `π` is trivial on `μ₂`.** As morphisms of group schemes,
`μ₂ → Spin_q → O_q` is the trivial morphism. -/
theorem scalarGrpHomQ_comp_spinToOrthGrp (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    scalarGrpHomQ (describingMatrix b q) ≫ spinToOrthGrp b q = 0 := by
  apply grp_eq_zero
  intro X x
  rw [Functor.map_comp, yonedaGrp_map_spinToOrthGrp]
  unfold scalarGrpHomQ
  rw [Functor.FullyFaithful.map_preimage]
  change ((orthGrpYonedaIso _).inv.app X).hom (((spinToOrthNatQ b q).app X).hom
      (((spinYonedaIso _).hom.app X).hom (((spinYonedaIso _).inv.app X).hom
        ((CFq.{0} (describingMatrix b q)).muTwo _ _)))) = 1
  erw [iso_inv_hom_apply]
  change ((orthGrpYonedaIso _).inv.app X).hom ((family b q).spinToOrth _
    (((spinFunctorIso b q _ (describingMatrix_spec b q)).inv.app _).hom
      ((CFq.{0} (describingMatrix b q)).muTwo _ _))) = 1
  erw [spinFunctorIso_inv_muTwo, CliffFamily.spinToOrth_muTwo, map_one]

/-! ### B3: descent through `PSpin_q` -/

private noncomputable instance : bigFppfYonedaGroup.Full := by
  unfold bigFppfYonedaGroup
  infer_instance

private noncomputable instance : bigFppfYonedaGroup.Faithful := by
  unfold bigFppfYonedaGroup
  infer_instance

/-- `O_q` as a big-fppf group sheaf. -/
abbrev orthSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Grp (Sheaf Scheme.fppfTopology (Type 1)) :=
  bigFppfYonedaGroup.obj (orthGrpQ b q)

/-- `π : Spin_q → O_q` on the big fppf site. -/
def piSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    spinSheaf b q ⟶ orthSheaf b q :=
  (spinSheafIso b q).hom ≫ bigFppfYonedaGroup.map (spinToOrthGrp b q)

theorem scalarIncl_comp_piSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    scalarIncl b q ≫ piSheaf b q = 0 := by
  have h1 : scalarMap b q = chosenScalarBigFppfMap (describingMatrix b q) ≫
      (bigFppfYonedaGroup.mapIso (chosenHopfToSpinGrpQIso _)).hom := rfl
  have h2 := scalarBigFppfSquare (describingMatrix b q)
  calc scalarIncl b q ≫ piSheaf b q =
        scalarMap b q ≫ bigFppfYonedaGroup.map (spinToOrthGrp b q) := by
          simp only [scalarIncl, piSheaf, Category.assoc]
          erw [Iso.inv_hom_id_assoc]
    _ = 0 := by
          have key : bigFppfYonedaGroup.map (scalarGrpHomQ (describingMatrix b q)) ≫
              bigFppfYonedaGroup.map (spinToOrthGrp b q) = 0 := by
            rw [← Functor.map_comp, scalarGrpHomQ_comp_spinToOrthGrp, Functor.map_zero]
          rw [h1, h2]
          erw [Category.assoc, key, comp_zero]

/-- `π̄ : PSpin_q → O_q` on the big fppf site, from the cokernel property of clause (A). -/
def piBarSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    pspinSheaf b q ⟶ orthSheaf b q :=
  (proj_isCokernel b q).desc (CokernelCofork.ofπ (piSheaf b q) (scalarIncl_comp_piSheaf b q))

theorem proj_comp_piBarSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    proj b q ≫ piBarSheaf b q = piSheaf b q :=
  (proj_isCokernel b q).fac _ WalkingParallelPair.one

/-- **B3.** `π̄ : PSpin_q → O_q` as a morphism of affine `ℤ`-group schemes. -/
def piBar (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    candidateAbsoluteGroup (describingMatrix b q) ⟶ orthGrpQ b q :=
  bigFppfYonedaGroup.preimage (X := candidateAbsoluteGroup (describingMatrix b q))
    (Y := orthGrpQ b q) (piBarSheaf b q)

theorem map_piBar (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    bigFppfYonedaGroup.map (piBar b q) = piBarSheaf b q :=
  bigFppfYonedaGroup.map_preimage _

/-- The factorization at the level of group schemes. -/
theorem piBar_factor (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    candidateAbsoluteProjection (describingMatrix b q) ≫ piBar b q =
      (chosenHopfToSpinGrpQIso (describingMatrix b q)).hom ≫ spinToOrthGrp b q := by
  apply bigFppfYonedaGroup.map_injective
  have h := proj_comp_piBarSheaf b q
  have h2 : (spinSheafIso b q).hom ≫
      (((finiteFreeSpinChosenHopfBigFppfIso b q _ (describingMatrix_spec b q)).hom ≫
        candidateBigFppfProjection _) ≫ piBarSheaf b q) =
      (spinSheafIso b q).hom ≫ bigFppfYonedaGroup.map (spinToOrthGrp b q) := by
    erw [← Category.assoc]
    exact h
  have h3 := (cancel_epi _).1 h2
  have h4 : (bigFppfYonedaGroup.map (chosenHopfToSpinGrpQIso (describingMatrix b q)).inv ≫
      bigFppfYonedaGroup.map (candidateAbsoluteProjection (describingMatrix b q))) ≫
        piBarSheaf b q = bigFppfYonedaGroup.map (spinToOrthGrp b q) := h3
  rw [Functor.map_comp, map_piBar]
  erw [Functor.map_comp]
  rw [← h4]
  erw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

/-- **`thm:short-exact-sequence`, clause (B)** (auto-tex L3600–L3601). Here
`M := describingMatrix b q`, `Spin_q = spinGrpQ M`, `PSpin_q = candidateAbsoluteGroup M`
(clause (A)), and `O_q = orthGrpQ b q`.

1. `O_q` is an affine group scheme over `ℤ` representing `X ↦ O(q_{Γ(X)})`.
2. `π = spinToOrthGrp b q : Spin_q → O_q` is a morphism of group schemes whose value on
   an `X`-point `u ∈ Spin(q_R)` (`R = Γ(X)`) is `π_u`, with `ι(π_u(v)) = u ι(v) u*`.
3. `π` is trivial on `μ₂`.
4. `π` factors through a morphism of `ℤ`-group schemes `π̄ = piBar b q : PSpin_q → O_q`:
   `p ≫ π̄ = π` for the quotient map `p : Spin_q → PSpin_q` (in the chosen Hopf model of
   `Spin_q`, identified with `spinGrpQ M` by `chosenHopfToSpinGrpQIso`).
5. On the big fppf site, `proj ≫ π̄ = π`, and `π̄` is the unique morphism of group schemes
   with this property. -/
theorem thm_short_exact_sequence_B (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    -- (1) O_q is an affine group scheme of isometries
    (IsAffine (orthGrpQ b q).X ∧
      Nonempty ((yonedaGrp (C := Scheme)).obj (orthGrpQ b q) ≅
        Scheme.Γ ⋙ (family b q).orthFunctor)) ∧
    -- (2) π on points: u ↦ (x ↦ u x u*)
    (∀ (X : Scheme) (u : (family b q).spinSub (Scheme.Γ.obj (op X)))
        (v : (family b q).V (Scheme.Γ.obj (op X))),
      CliffordAlgebra.ι ((family b q).Q _) ((family b q).orthToLinearEquiv _
        (((orthGrpYonedaIso (family b q)).hom.app (op X)).hom
          ((((yonedaGrp (C := Scheme)).map (spinToOrthGrp b q)).app (op X)).hom
            (((finiteFreeSpinGroupYonedaIso b q _ (describingMatrix_spec b q)).inv.app
              (op X)).hom u))) v) =
        (u : (family b q).C _) * CliffordAlgebra.ι ((family b q).Q _) v *
          reverse (u : (family b q).C _)) ∧
    -- (3) π is trivial on μ₂
    scalarGrpHomQ (describingMatrix b q) ≫ spinToOrthGrp b q = 0 ∧
    -- (4) π factors through PSpin_q as a morphism of ℤ-group schemes
    candidateAbsoluteProjection (describingMatrix b q) ≫ piBar b q =
      (chosenHopfToSpinGrpQIso (describingMatrix b q)).hom ≫ spinToOrthGrp b q ∧
    -- (5) the same on the big fppf site, with uniqueness
    (proj b q ≫ bigFppfYonedaGroup.map (piBar b q) = piSheaf b q ∧
      ∀ g : candidateAbsoluteGroup (describingMatrix b q) ⟶ orthGrpQ b q,
        proj b q ≫ bigFppfYonedaGroup.map g = piSheaf b q → g = piBar b q) := by
  refine ⟨⟨orthGrp_isAffine _, ⟨orthGrpYonedaIso _⟩⟩, spinToOrthGrp_points_spec b q,
    scalarGrpHomQ_comp_spinToOrthGrp b q, piBar_factor b q, ?_, ?_⟩
  · rw [map_piBar]
    exact proj_comp_piBarSheaf b q
  · intro g hg
    have : Epi (proj b q) := proj_epi b q
    apply bigFppfYonedaGroup.map_injective
    rw [map_piBar]
    apply (cancel_epi (proj b q)).1
    rw [hg, proj_comp_piBarSheaf]

end ShortExactSequenceB

end CliffAuto.Representability
