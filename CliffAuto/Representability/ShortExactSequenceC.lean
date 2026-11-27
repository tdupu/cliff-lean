import CliffAuto.Representability.ShortExactSequenceA
import CliffAuto.Representability.SpinSequence
import CliffAuto.Representability.SpinMuTwoFiniteFreeGroupMapYoneda
import CliffAuto.BlackBox.FppfGmTorsors

/-!
# `thm:short-exact-sequence`, clause (C): `PSpin_q ≅ GSpin_q/𝔾_m` and points for `Pic R = 0`

Target: `cliff-revised-revision-01/auto/cliff-revised-revision-01-auto.tex`, Theorem
`thm:short-exact-sequence` (L3594–L3614), last two sentences:

> Moreover, the inclusion $\Spin_q\subset\GSpin_q$ induces an isomorphism
> $\PSpin_q\cong\GSpin_q/\GG_m$, and $\PSpin_q(R)=\GSpin_q(R)/R^{\times}$ for every
> commutative ring $R$ with $\Pic(R)=0$. In particular
> $\PSpin_q(\ZZ)=\GSpin_q(\ZZ)/\lbrace\pm1\rbrace$.

The proof follows the manuscript's (L3610–L3613): injectivity from `r ∈ Spin ⇔ r² = 1`,
surjectivity over `R[t]/(t²-c)`, and the `𝔾_m`-torsor of lifts with Stacks Tags 03AJ, 03P8.

NIGHT-QUEUE item 98, following `ITEM35-PLAN.md` steps C1–C6. Main declarations:
`ShortExactSequenceC.thm_short_exact_sequence_C` and
`ShortExactSequenceC.thm_short_exact_sequence_points`.

## How each phrase is formalized

* `PSpin_q`, `Spin_q`, `Spin_q → PSpin_q`: as in clause (A)
  (`ShortExactSequenceA.pspinSheaf`, `spinSheaf`, `proj`), on the big fppf site of all schemes
  (= schemes over `Spec ℤ`), values in `Type 1`.
* `GSpin_q/𝔾_m` (C1): `pgspinSheaf b q`, the big-fppf sheafification of the presheaf of groups
  `X ↦ GSpin(Γ X)/Γ(X)^×` (`CliffFamily.pgspinFunctor`; `GSpin` is `glgGSpin` of the
  manuscript, `SpinSequence.gspinSub`). This is the meaning of the fppf quotient of a group
  sheaf by a central subgroup; representability of `GSpin_q` is not needed.
* "the inclusion `Spin_q ⊂ GSpin_q` induces" (C2): `phi b q : Spin_q → GSpin_q/𝔾_m` sends a
  point `u ∈ Spin_q(T) = Spin(Γ T)` to the sheafified class of `u ∈ GSpin(Γ T)`
  (`phiY_app`); it kills `μ₂` (`scalarIncl_comp_phi`), so it descends through the cokernel
  `proj` to `psi b q : PSpin_q → GSpin_q/𝔾_m` with `proj ≫ psi = phi`.
* "isomorphism" (C3, C4): `psi` is locally injective (`psi_isLocallyInjective`; it uses that
  `R ↦ GSpin(R)/R^×` is fppf separated, `toSheafify_pg_injective`, and
  `ker(Spin → GSpin/𝔾_m) = μ₂`) and locally surjective (`psi_isLocallySurjective`; a class of
  `g ∈ GSpin(R)` with `g g^* = c` lifts to `Spin` over the fppf cover `R → R[t]/(t²-c)`,
  `SpinSequence.exists_spin_lift`), hence an isomorphism of group sheaves (`psi_isIso`).
* "`PSpin_q(R) = GSpin_q(R)/R^×` when `Pic R = 0`" (C5): the canonical map
  `pointMap b q R : GSpin(R)/R^× → (GSpin_q/𝔾_m)(Spec R)`, followed by `ψ⁻¹`, is bijective.
  Injectivity holds for every `R`. Surjectivity uses the black box
  `CliffAuto.BlackBox.FppfGmTorsors.FppfGmTorsorsTrivial` (Stacks 03P8 with 03AJ:
  fppf `𝔾_m`-torsors over `Spec R` are trivial when `Pic R = 0`), applied to the torsor
  `liftTorsor` of local lifts to `GSpin` of a section of `GSpin_q/𝔾_m`. It is a hypothesis,
  never an `axiom`.
* "In particular `PSpin_q(ℤ) = GSpin_q(ℤ)/{±1}`" (C6): the case `R = ℤ`
  (`Pic ℤ = 0` is a Mathlib instance), together with `ℤ^× = {±1}` for the scalars of
  `GSpin(ℤ)` (`SpinSequence.mem_scalars_int_iff`).

## Divergences

* As in clause (A), a basis `b` of `W` is chosen (the source has "free of finite rank"), and a
  describing integer matrix is chosen internally; the clause-(A) model of `Spin_q` and
  `PSpin_q` is used unchanged.
* `phi` is defined on the represented model of `Spin_q` (`phiY`, via Codex's point
  identification `finiteFreeSpinGroupYonedaIso`), transported to `spinSheaf b q` by Codex's
  `spinSheafIso`. Its value on every point is the class of the point in `GSpin/𝔾_m`
  (`phiY_app`), which is what "induced by the inclusion" means. The literal sheafification of
  the presheaf map `Spin(Γ -) → GSpin(Γ -)/Γ(-)^×` is not separately compared with it.
* The `Pic(R) = 0` clause is conditional on the black box `FppfGmTorsorsTrivial`.
* `PSpin_q(R)` is the set of sections of `PSpin_q` over `Spec R`; `GSpin_q(R)` is
  `glgGSpin` of `q_R` in `CliffordAlgebra (-(q_R))` (paper sign convention).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code, lean-auto child for
NIGHT-QUEUE item 98) on 2026-11-17 for Taylor Dupuy, building on AI-written (Codex and Claude)
modules. Kernel-checked; fidelity not reviewed by a human.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CliffAuto.Clifford Module
  Opposite CliffordAlgebra
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

noncomputable section

namespace CliffAuto.Representability

namespace CliffFamily

variable (CF : CliffFamily.{0})

instance gspinGroup' (R : Type) [CommRing R] : Group (CF.gspinSub R) := gspinSub.group CF

instance spinGroup' (R : Type) [CommRing R] : Group (CF.spinSub R) := spinSub.group CF

theorem gspinMap_scalars {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    CF.scalars R ≤ (CF.scalars S).comap (CF.gspinMap f) := by
  rintro _ ⟨c, rfl⟩
  exact ⟨Units.map f.toMonoidHom c, Subtype.ext (CF.Fm_algebraMap f _).symm⟩

/-- `GSpin(R)/R^× → GSpin(S)/S^×`. -/
def pgspinMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    CF.PGSpin R →* CF.PGSpin S :=
  QuotientGroup.map _ _ (CF.gspinMap f) (CF.gspinMap_scalars f)

/-- The presheaf quotient `R ↦ GSpin(R)/R^×` as a group functor. -/
def pgspinFunctor : CommRingCat.{0} ⥤ GrpCat.{0} where
  obj R := GrpCat.of (CF.PGSpin R)
  map f := GrpCat.ofHom (CF.pgspinMap f.hom)
  map_id R := by
    apply GrpCat.hom_ext; refine MonoidHom.ext fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (Subtype.ext (CF.Fm_id _))
  map_comp f g := by
    apply GrpCat.hom_ext; refine MonoidHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (Subtype.ext (CF.Fm_comp f.hom g.hom _))

/-- `Spin → GSpin/𝔾_m` on presheaves. -/
def spinToPGSpinNat : CF.spinFunctor ⟶ CF.pgspinFunctor where
  app R := GrpCat.ofHom (CF.spinToPGSpin R)
  naturality R S f := by
    apply GrpCat.hom_ext; refine MonoidHom.ext fun x => ?_
    rfl

end CliffFamily

namespace ShortExactSequenceC

open ShortExactSequenceA SpinMuTwoFiniteFreeBigFppfNoMatrix SpinMuTwoFiniteFreeFamily
open SpinMuTwoFiniteFreeBigFppfSheafCompare TauCeti

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module ℤ W]

private abbrev J : GrothendieckTopology Scheme.{0} := Scheme.fppfTopology
private abbrev S := presheafToSheaf J (Type 1)

/-- The Clifford family of `q` (chosen basis `b`, describing matrix chosen internally). -/
def CFb (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) : CliffFamily.{0} :=
  finiteFreeFamily b q (describingMatrix b q) (describingMatrix_spec b q)

/-- The presheaf `X ↦ GSpin(Γ X)/Γ(X)^×` as a group object of big presheaves. -/
def pgspinPresheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Grp (Scheme.{0}ᵒᵖ ⥤ Type 1) :=
  CommHopfAlgCat.groupFunctorGrp
    ((Scheme.Γ ⋙ (CFb b q).pgspinFunctor) ⋙ GrpCat.uliftFunctor.{1, 0})

/-- `GSpin_q/𝔾_m`: the big-fppf sheafification of `X ↦ GSpin(Γ X)/Γ(X)^×`. -/
def pgspinSheaf (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W) :
    Grp (Sheaf J (Type 1)) :=
  S.mapGrp.obj (pgspinPresheaf b q)

/-! ### Sections of sheafified presheaves -/

theorem toSheafify_map_app {P Q : Scheme.{0}ᵒᵖ ⥤ Type 1} (α : P ⟶ Q) (T : Scheme.{0}ᵒᵖ)
    (x : P.obj T) :
    (S.map α).hom.app T ((toSheafify J P).app T x) = (toSheafify J Q).app T (α.app T x) :=
  (types_congr_hom (NatTrans.congr_app (toSheafify_naturality J α) T) x).symm

/-- Sections of the sheafification of the terminal presheaf form a subsingleton. -/
theorem sheafify_unit_subsingleton (T : Scheme.{0}ᵒᵖ) (a b : (sheafify J (𝟙_ (Scheme.{0}ᵒᵖ ⥤ Type 1))).obj T) :
    a = b := by
  have h1 : IsTerminal (𝟙_ (Scheme.{0}ᵒᵖ ⥤ Type 1)) :=
    CartesianMonoidalCategory.isTerminalTensorUnit
  have h2 : IsTerminal ((S ⋙ sheafToPresheaf J (Type 1) ⋙ (evaluation _ _).obj T).obj
      (𝟙_ (Scheme.{0}ᵒᵖ ⥤ Type 1))) := h1.isTerminalObj _
  have := h2.hom_ext (↾fun (_ : PUnit.{2}) => a) (↾fun _ => b)
  exact types_congr_hom this PUnit.unit

/-- A morphism into a sheafified group presheaf whose sections are all the sheafified unit is
the zero morphism. -/
theorem eq_zero_of_app {A : Grp (Sheaf J (Type 1))} {P : Grp (Scheme.{0}ᵒᵖ ⥤ Type 1)}
    (f : A ⟶ S.mapGrp.obj P)
    (h : ∀ T x, f.hom.hom.hom.app T x = (toSheafify J P.X).app T
      ((η[P.X] : 𝟙_ _ ⟶ P.X).app T ((toUnit A.X.obj).app T x))) : f = 0 := by
  apply (Grp.forget _).map_injective
  apply Sheaf.hom_ext
  ext T x
  refine (h T x).trans ?_
  change _ = (S.map η[P.X]).hom.app T (_)
  exact (toSheafify_map_app η[P.X] T _).symm.trans
    (congrArg _ (sheafify_unit_subsingleton T _ _))

/-! ### The map `Spin_q → GSpin_q/𝔾_m` on scheme points -/

/-! ### The structure sheaf on the big fppf site -/

/-- `Spec ℤ[n]`. -/
abbrev AZ (n : Type) : Scheme.{0} := Spec (CommRingCat.of (MvPolynomial n (ULift.{0} ℤ)))

theorem yoneda_isSheaf (Y : Scheme.{0}) : Presieve.IsSheaf J (yoneda.obj Y) :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- `Γ(-, 𝒪)^n` is separated for the big fppf topology. -/
theorem gamma_sep (n : Type) {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ J T)
    {r r' : n → Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → ∀ i, f.appTop (r i) = f.appTop (r' i)) :
    r = r' := by
  have := ((yoneda_isSheaf (AZ n)) S hS).isSeparatedFor.ext
    (t₁ := (AffineSpace.toSpecMvPolyIntEquiv n).symm r)
    (t₂ := (AffineSpace.toSpecMvPolyIntEquiv n).symm r') (by
      intro V f hf
      apply (AffineSpace.toSpecMvPolyIntEquiv n).injective
      funext i
      change AffineSpace.toSpecMvPolyIntEquiv n (f ≫ _) i =
        AffineSpace.toSpecMvPolyIntEquiv n (f ≫ _) i
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h f hf i)
  have h2 := congrArg (AffineSpace.toSpecMvPolyIntEquiv n) this
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2

/-- Compatible local sections of `Γ(-, 𝒪)^n` glue. -/
theorem gamma_glue (n : Type) {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ J T)
    (r : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → n → Γ(V, ⊤))
    (hr : ∀ ⦃V V' : Scheme.{0}⦄ (f : V ⟶ T) (hf : S f) (g : V' ⟶ V) (i : n),
      r (g ≫ f) (S.downward_closed hf g) i = g.appTop (r f hf i)) :
    ∃ r₀ : n → Γ(T, ⊤), ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T) (hf : S f) (i : n),
      f.appTop (r₀ i) = r f hf i := by
  let x : Presieve.FamilyOfElements (yoneda.obj (AZ n)) S.arrows :=
    fun V f hf => (AffineSpace.toSpecMvPolyIntEquiv n).symm (r f hf)
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V V' f g hf
    apply (AffineSpace.toSpecMvPolyIntEquiv n).injective
    funext i
    change _ = AffineSpace.toSpecMvPolyIntEquiv n (g ≫ x f hf) i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp]
    simp only [x, Equiv.apply_symm_apply]
    exact hr f hf g i
  obtain ⟨t, ht, -⟩ := (yoneda_isSheaf (AZ n)) S hS x hx
  refine ⟨AffineSpace.toSpecMvPolyIntEquiv n t, fun V f hf i => ?_⟩
  have := congrArg (fun a => AffineSpace.toSpecMvPolyIntEquiv n a i) (ht f hf)
  simp only [x, Equiv.apply_symm_apply] at this
  rw [← this]
  rfl

theorem gamma_zero {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ J T) {r : Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → f.appTop r = 0) : r = 0 := by
  have := gamma_sep Unit hS (r := fun _ => r) (r' := fun _ => 0)
    (fun V f hf _ => by rw [h f hf, map_zero])
  exact congrFun this ()

theorem mul_eq_one_uniq {R : Type} [CommRing R] {a b c : R} (ha : a * c = 1) (hb : b * c = 1) :
    a = b :=
  calc a = a * (c * b) := by rw [mul_comm c b, hb, mul_one]
    _ = b := by rw [← mul_assoc, ha, one_mul]

/-- A function on `T` which is locally a unit is a unit. -/
theorem gamma_isUnit {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ J T) {r : Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → IsUnit (f.appTop r)) : IsUnit r := by
  obtain ⟨r₀, hr₀⟩ := gamma_glue Unit hS (fun V f hf _ => (((h f hf).unit⁻¹ : Γ(V, ⊤)ˣ) : Γ(V, ⊤)))
    (by
      intro V V' f hf g _
      apply mul_eq_one_uniq (c := (g ≫ f).appTop r)
      · exact (h (g ≫ f) (S.downward_closed hf g)).val_inv_mul
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← map_mul,
          (h f hf).val_inv_mul, map_one])
  have h1 := gamma_sep Unit hS (r := fun _ => r * r₀ ()) (r' := fun _ => 1) (fun V f hf _ => by
    rw [map_mul, hr₀ f hf (), mul_comm, (h f hf).val_inv_mul, map_one])
  exact IsUnit.of_mul_eq_one _ (congrFun h1 ())

/-! ### Locality of `GSpin` in the coordinates -/

section Local

variable {CF : CliffFamily.{0}} {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ J T)
include hS

theorem coord_zero_local {x : CF.C Γ(T, ⊤)} {s : Finset (Fin CF.n)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → CF.coord _ (CF.Fm f.appTop.hom x) s = 0) :
    CF.coord _ x s = 0 :=
  gamma_zero hS (fun V f hf => by rw [← h f hf, CF.coord_Fm]; rfl)

theorem C_sep {x y : CF.C Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → CF.Fm f.appTop.hom x = CF.Fm f.appTop.hom y) :
    x = y :=
  CF.coord_injective _ (gamma_sep _ hS (fun V f hf i => by
    have := congrArg (fun z => CF.coord _ z i) (h f hf)
    simp only [CF.coord_Fm, Function.comp_apply] at this
    exact this))

theorem mem_span_local (P : Set (Finset (Fin CF.n))) {x : CF.C Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f →
      CF.Fm f.appTop.hom x ∈ Submodule.span Γ(V, ⊤) (CF.γ Γ(V, ⊤) '' P)) :
    x ∈ Submodule.span Γ(T, ⊤) (CF.γ Γ(T, ⊤) '' P) := by
  rw [CF.mem_span_γ_iff]
  intro s hs
  refine coord_zero_local hS (fun V f hf => ?_)
  have := h f hf
  rw [CF.mem_span_γ_iff] at this
  exact this s hs

theorem scalar_local {y : CF.C Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f →
      ∃ c : Γ(V, ⊤), CF.Fm f.appTop.hom y = algebraMap _ _ c) :
    y = algebraMap _ _ (CF.coord _ y ∅) := by
  apply CF.coord_injective
  funext s
  rw [CF.coord_algebraMap]
  split_ifs with hs
  · subst hs; rfl
  · apply coord_zero_local hS
    intro V f hf
    obtain ⟨c, hc⟩ := h f hf
    rw [hc, CF.coord_algebraMap, if_neg hs]

omit hS in
theorem coord_smul (R : Type) [CommRing R] (r : R) (z : CF.C R) (s : Finset (Fin CF.n)) :
    CF.coord R (r • z) s = r * CF.coord R z s := by
  change (CF.γB R).repr (r • z) s = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- Membership in `GSpin` is fppf-local. -/
theorem mem_gspin_local {x : CF.C Γ(T, ⊤)}
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → CF.Fm f.appTop.hom x ∈ glgGSpin (CF.Q _)) :
    x ∈ glgGSpin (CF.Q _) := by
  rw [CF.mem_glgGSpin_iff']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [CF.even_eq]
    apply mem_span_local hS
    intro V f hf
    rw [← CF.even_eq]
    exact ((CF.mem_glgGSpin_iff' _).1 (h f hf)).1
  · rw [CF.mem_glgMon_iff_coord]
    intro k
    apply gamma_zero hS
    intro V f hf
    have := (CF.mem_glgMon_iff_coord _).1 ((CF.mem_glgGSpin_iff' _).1 (h f hf)).2.1 k
    rw [CF.coord_Fm] at this
    change f.appTop.hom _ = 0
    rw [(CF.monPolys CF.idElem k).natural]
    exact this
  · have hyl : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → ∃ c : Γ(V, ⊤)ˣ,
        CF.Fm f.appTop.hom (x * reverse x) = algebraMap _ _ (c : Γ(V, ⊤)) := by
      intro V f hf
      obtain ⟨-, -, ⟨c, hc⟩, -⟩ := (CF.mem_glgGSpin_iff' _).1 (h f hf)
      exact ⟨c, by rw [map_mul, CF.Fm_reverse]; exact hc⟩
    have hy := scalar_local hS (fun V f hf => by
      obtain ⟨c, hc⟩ := hyl f hf
      exact ⟨c, hc⟩)
    have hu : IsUnit (CF.coord _ (x * reverse x) ∅) := by
      apply gamma_isUnit hS
      intro V f hf
      obtain ⟨c, hc⟩ := hyl f hf
      have := congrArg (fun z => CF.coord _ z ∅) hc
      simp only [CF.coord_Fm, CF.coord_algebraMap, Function.comp_apply, if_true] at this
      change IsUnit (f.appTop.hom _)
      rw [this]
      exact c.isUnit
    exact ⟨hu.unit, hy⟩
  · rw [CF.bigW_eq, CF.conj_forall_iff]
    rintro ⟨s, hs⟩
    apply mem_span_local hS
    intro V f hf
    have := ((CF.mem_glgGSpin_iff' _).1 (h f hf)).2.2.2 (CF.γ _ s)
      (by rw [CF.bigW_eq]; exact Submodule.subset_span ⟨s, hs, rfl⟩)
    rw [CF.bigW_eq] at this
    rwa [map_mul, map_mul, CF.Fm_reverse, CF.Fm_γ]

/-- An element of `GSpin(Γ T)` which is locally scalar is scalar. -/
theorem mem_scalars_local (y : CF.gspinSub Γ(T, ⊤))
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f → CF.gspinMap f.appTop.hom y ∈ CF.scalars _) :
    y ∈ CF.scalars _ := by
  have hy : y.1 = algebraMap Γ(T, ⊤) (CF.C Γ(T, ⊤)) (CF.coord Γ(T, ⊤) y.1 ∅) := by
    apply scalar_local hS
    intro V f hf
    obtain ⟨c, hc⟩ := h f hf
    exact ⟨(c : Γ(V, ⊤)), (congrArg Subtype.val hc).symm⟩
  have hu : IsUnit (CF.coord Γ(T, ⊤) y.1 ∅) := by
    have h1 : y.1 * (y⁻¹ : CF.gspinSub Γ(T, ⊤)).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel y)
    rw [hy, ← Algebra.smul_def] at h1
    have h2 : CF.coord Γ(T, ⊤) (CF.coord Γ(T, ⊤) y.1 ∅ • (y⁻¹ : CF.gspinSub Γ(T, ⊤)).1) ∅ =
        CF.coord Γ(T, ⊤) 1 ∅ := congrArg (fun z => CF.coord Γ(T, ⊤) z ∅) h1
    rw [coord_smul, ← map_one (algebraMap Γ(T, ⊤) (CF.C Γ(T, ⊤))), CF.coord_algebraMap,
      if_pos rfl] at h2
    exact IsUnit.of_mul_eq_one _ h2
  exact ⟨hu.unit, Subtype.ext hy.symm⟩

end Local

section Points

open SpinMuTwoGeneralFunctor BigFppfGroupYonedaSheafCompare SpinMuTwoFiniteFreeGroupYoneda
open SpinMuTwoGeneralCandidateBigFppfGroup

private abbrev U := sheafToPresheaf J (Type 1)

/-- `sheafToPresheaf` on group objects, with the monoidal structure `ObjectProperty.monoidalι`
used by the Codex comparison `groupPresheaf_eq`. -/
abbrev UG : Grp (Sheaf J (Type 1)) ⥤ Grp (Scheme.{0}ᵒᵖ ⥤ Type 1) :=
  @Functor.mapGrp _ _ _ _ _ _ (sheafToPresheaf J (Type 1))
    (ObjectProperty.monoidalι (Presheaf.IsSheaf J))

theorem grpPsh_comp_app {A B C : Grp (Scheme.{0}ᵒᵖ ⥤ Type 1)} (f : A ⟶ B) (g : B ⟶ C)
    (T : Scheme.{0}ᵒᵖ) (x : A.X.obj T) :
    (f ≫ g).hom.hom.app T x = g.hom.hom.app T (f.hom.hom.app T x) := rfl

theorem grp_iso_inv_hom_app {A B : Grp (Sheaf J (Type 1))} (i : A ≅ B) (T : Scheme.{0}ᵒᵖ)
    (z : A.X.obj.obj T) : i.inv.hom.hom.hom.app T (i.hom.hom.hom.hom.app T z) = z := by
  have h := types_congr_hom (NatTrans.congr_app
    (congrArg (fun f : A ⟶ A => f.hom.hom.hom) i.hom_inv_id) T) z
  exact h

theorem grp_iso_hom_inv_app {A B : Grp (Sheaf J (Type 1))} (i : A ≅ B) (T : Scheme.{0}ᵒᵖ)
    (z : B.X.obj.obj T) : i.hom.hom.hom.hom.app T (i.inv.hom.hom.hom.app T z) = z :=
  grp_iso_inv_hom_app i.symm T z

theorem eqToHom_grp_app {A B : Grp (Scheme.{0}ᵒᵖ ⥤ Type 1)} (h : A = B) (T : Scheme.{0}ᵒᵖ)
    (x : A.X.obj T) : (eqToHom h).hom.hom.app T x = cast (by subst h; rfl) x := by
  subst h; rfl

theorem unit_app_app (P : Grp (Scheme.{0}ᵒᵖ ⥤ Type 1)) (T : Scheme.{0}ᵒᵖ) (y : P.X.obj T) :
    ((@Adjunction.mapGrp _ _ _ _ _ _ _ _ (sheafificationAdjunction J (Type 1)) _
      (ObjectProperty.monoidalι (Presheaf.IsSheaf J))).unit.app P).hom.hom.app T y =
      (toSheafify J P.X).app T y := by
  simp [Adjunction.mapGrp_unit] <;> rfl

variable (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)

/-- The points identification `e : Hom(-, Spin_q) ≅ Spin(Γ(-))` (Codex). -/
abbrev eSpin := finiteFreeSpinGroupYonedaIso b q _ (describingMatrix_spec b q)

section Generic

variable {Y : Grp (Sheaf J (Type 1))} {A P : Grp (Scheme.{0}ᵒᵖ ⥤ Type 1)}

/-- A morphism of group presheaves `A ⟶ P`, with `A` the underlying group presheaf of the group
sheaf `Y`, induces `Y ⟶ a(P)`. -/
def phiG (h : A = UG.obj Y) (κ : A ⟶ P) : Y ⟶ S.mapGrp.obj P :=
  (@Functor.FullyFaithful.mapGrp _ _ _ _ _ _ (sheafToPresheaf J (Type 1))
    (ObjectProperty.monoidalι (Presheaf.IsSheaf J))
    (fullyFaithfulSheafToPresheaf J (Type 1))).preimage
    (eqToHom h.symm ≫ κ ≫ (@Adjunction.mapGrp _ _ _ _ _ _ _ _ (sheafificationAdjunction J (Type 1)) _
      (ObjectProperty.monoidalι (Presheaf.IsSheaf J))).unit.app P)

theorem phiG_app (h : A = UG.obj Y) (κ : A ⟶ P) (T : Scheme.{0}ᵒᵖ) (x : Y.X.obj.obj T) :
    (phiG h κ).hom.hom.hom.app T x =
      (toSheafify J P.X).app T (κ.hom.hom.app T (cast (by subst h; rfl) x)) := by
  subst h
  have h1 := (@Functor.FullyFaithful.mapGrp _ _ _ _ _ _ (sheafToPresheaf J (Type 1))
    (ObjectProperty.monoidalι (Presheaf.IsSheaf J))
    (fullyFaithfulSheafToPresheaf J (Type 1))).map_preimage
    (eqToHom rfl ≫ κ ≫ (@Adjunction.mapGrp _ _ _ _ _ _ _ _ (sheafificationAdjunction J (Type 1)) _
      (ObjectProperty.monoidalι (Presheaf.IsSheaf J))).unit.app P)
  refine (types_congr_hom (NatTrans.congr_app (congrArg
    (fun f : UG.obj Y ⟶ UG.obj (S.mapGrp.obj P) => f.hom.hom) h1) T) x).trans ?_
  exact unit_app_app P T _

end Generic

/-- `Spin_q → GSpin_q/𝔾_m` on presheaves of points: `u ↦ [e(u)]`. -/
def kappa : CommHopfAlgCat.groupFunctorGrp
      ((yonedaGrp (C := Scheme.{0})).obj (spinGrpQ (describingMatrix b q)) ⋙
        GrpCat.uliftFunctor.{1, 0}) ⟶ pgspinPresheaf b q :=
  CommHopfAlgCat.groupFunctorGrpMap (Functor.whiskerRight ((eSpin b q).hom ≫
    Functor.whiskerLeft Scheme.Γ (CFb b q).spinToPGSpinNat) GrpCat.uliftFunctor.{1, 0})

set_option maxHeartbeats 1600000 in
theorem groupPresheaf_eq' : CommHopfAlgCat.groupFunctorGrp
      ((yonedaGrp (C := Scheme.{0})).obj (spinGrpQ (describingMatrix b q)) ⋙
        GrpCat.uliftFunctor.{1, 0}) =
    UG.obj (SpinMuTwoFiniteFreeBigFppfNoMatrix.spinBigFppfGroup b q) :=
  groupPresheaf_eq (describingMatrix b q)

/-- `Spin_q → GSpin_q/𝔾_m`, on the represented model of `Spin_q`: a point `u` goes to the
sheafified class of `u ∈ Spin(Γ T) ⊂ GSpin(Γ T)` modulo `Γ(T)^×`. -/
def phiY : SpinMuTwoFiniteFreeBigFppfNoMatrix.spinBigFppfGroup b q ⟶ pgspinSheaf b q :=
  phiG (groupPresheaf_eq' b q) (kappa b q)

set_option maxHeartbeats 1600000 in
theorem phiY_app (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ (spinGrpQ (describingMatrix b q)).X) :
    (phiY b q).hom.hom.hom.app T (ULift.up u) =
      (toSheafify J (pgspinPresheaf b q).X).app T
        (ULift.up ((CFb b q).spinToPGSpin _ ((eSpin b q).hom.app T u))) := by
  refine (phiG_app (groupPresheaf_eq' b q) (kappa b q) T (ULift.up u)).trans ?_
  exact congrArg (fun z => (toSheafify J (pgspinPresheaf b q).X).app T ((kappa b q).hom.hom.app T z))
    (cast_eq _ _)


/-- `Spin_q → GSpin_q/𝔾_m` on `Spin_q = spinSheaf b q`. -/
def phi : spinSheaf b q ⟶ pgspinSheaf b q := (spinSheafIso b q).hom ≫ phiY b q

/-- The represented scalar map `μ₂ → Spin_q`, original matrix model. -/
def sMap : SpinMuTwoGeneralBigFppfScalar.originalMuTwoBigFppfGroup ⟶
    SpinMuTwoFiniteFreeBigFppfNoMatrix.spinBigFppfGroup b q :=
  bigFppfYonedaGroup.map (scalarGrpHomQ (describingMatrix b q))

theorem scalarMap_eq : scalarMap b q =
    (bigFppfYonedaGroup.mapIso SpinMuTwoGeneralChosenScalarSquare.chosenHopfMuTwoToMuTwoGrpIso).hom ≫
      sMap b q :=
  SpinMuTwoGeneralBigFppfScalar.scalarBigFppfSquare (describingMatrix b q)

/-- `e` on scalar points (Codex `scalarGrpHomQ_point_finiteFree`). -/
theorem e_scalar (X : Scheme.{0}) (ζ : X ⟶ Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord)) :
    (eSpin b q).hom.app (op X) (ζ ≫ (scalarGrpHomQ (describingMatrix b q)).hom.hom) =
      (CFb b q).muTwo _ ((specRepresentableBy _ _ SpinMuTwoGroupScheme.rootPointIso).homEquiv ζ) :=
  SpinMuTwoFiniteFreeGroupMapPoints.scalarGrpHomQ_point_finiteFree b q _ _ X ζ

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalars `μ₂ ⊂ Spin_q` die in `GSpin_q/𝔾_m`. -/
theorem sMap_app (T : Scheme.{0}ᵒᵖ) (ζ : T.unop ⟶ Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord)) :
    (sMap b q).hom.hom.hom.app T (ULift.up ζ) =
      ULift.up (ζ ≫ (scalarGrpHomQ (describingMatrix b q)).hom.hom) := rfl

theorem grpSh_comp_app {A B C : Grp (Sheaf J (Type 1))} (f : A ⟶ B) (g : B ⟶ C)
    (T : Scheme.{0}ᵒᵖ) (x : A.X.obj.obj T) :
    (f ≫ g).hom.hom.hom.app T x = g.hom.hom.hom.app T (f.hom.hom.hom.app T x) := rfl

theorem pgspin_one_app (T : Scheme.{0}ᵒᵖ) (z : (𝟙_ (Scheme.{0}ᵒᵖ ⥤ Type 1)).obj T) :
    (η[(pgspinPresheaf b q).X] : 𝟙_ _ ⟶ (pgspinPresheaf b q).X).app T z = ULift.up 1 := rfl

theorem sMap_comp_phiY : sMap b q ≫ phiY b q = 0 := by
  apply eq_zero_of_app
  rintro T ⟨ζ⟩
  have hk : (CFb b q).muTwo (Scheme.Γ.obj T)
      ((specRepresentableBy _ _ SpinMuTwoGroupScheme.rootPointIso).homEquiv ζ) ∈
      ((CFb b q).spinToPGSpin _).ker := by
    rw [CliffFamily.ker_spinToPGSpin]; exact ⟨_, rfl⟩
  refine (grpSh_comp_app (sMap b q) (phiY b q) T _).trans ?_
  refine (congrArg ((phiY b q).hom.hom.hom.app T) (sMap_app b q T ζ)).trans ?_
  refine (phiY_app b q T (ζ ≫ (scalarGrpHomQ (describingMatrix b q)).hom.hom)).trans ?_
  refine (congrArg (fun z => (toSheafify J (pgspinPresheaf b q).X).app T (ULift.up z))
    ((congrArg ((CFb b q).spinToPGSpin (Scheme.Γ.obj T)) (e_scalar b q T.unop ζ)).trans
      (MonoidHom.mem_ker.1 hk))).trans ?_
  exact congrArg ((toSheafify J (pgspinPresheaf b q).X).app T) (pgspin_one_app b q T _).symm

theorem scalarIncl_comp_phi : scalarIncl b q ≫ phi b q = 0 := by
  have h3 : scalarMap b q ≫ phiY b q = 0 := by
    rw [scalarMap_eq]
    exact (Category.assoc _ _ _).trans ((congrArg (fun f =>
      (bigFppfYonedaGroup.mapIso
        SpinMuTwoGeneralChosenScalarSquare.chosenHopfMuTwoToMuTwoGrpIso).hom ≫ f)
      (sMap_comp_phiY b q)).trans comp_zero)
  unfold scalarIncl phi
  rw [Category.assoc, Iso.inv_hom_id_assoc, h3]

/-- The induced map `ψ : PSpin_q → GSpin_q/𝔾_m`. -/
def psi : pspinSheaf b q ⟶ pgspinSheaf b q :=
  (proj_isCokernel b q).desc (CokernelCofork.ofπ (phi b q) (scalarIncl_comp_phi b q))

/-- `ψ` is induced by the inclusion `Spin_q ⊂ GSpin_q`. -/
theorem proj_psi : proj b q ≫ psi b q = phi b q :=
  (proj_isCokernel b q).fac _ WalkingParallelPair.one

theorem projection_psi : projection b q ≫ psi b q = phiY b q := by
  have h := proj_psi b q
  unfold proj phi at h
  rw [Category.assoc] at h
  exact (cancel_epi _).1 h


/-! ### `GSpin/𝔾_m` is separated: `R ↦ GSpin(R)/R^×` injects into its sheafification -/

theorem pg_sep {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ J T) (a a' : (CFb b q).PGSpin Γ(T, ⊤))
    (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T), S f →
      (CFb b q).pgspinMap f.appTop.hom a = (CFb b q).pgspinMap f.appTop.hom a') : a = a' := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective a'
  rw [QuotientGroup.eq]
  apply mem_scalars_local hS
  intro V f hf
  have := h f hf
  change QuotientGroup.mk ((CFb b q).gspinMap _ g) = QuotientGroup.mk ((CFb b q).gspinMap _ g')
    at this
  rw [QuotientGroup.eq] at this
  rwa [map_mul, map_inv]

theorem toSheafify_pg_injective (T : Scheme.{0}) :
    Function.Injective ((toSheafify J (pgspinPresheaf b q).X).app (op T)) := by
  rintro ⟨a⟩ ⟨a'⟩ h
  have hS := Presheaf.equalizerSieve_mem J (toSheafify J (pgspinPresheaf b q).X) _ _ h
  congr 1
  exact pg_sep b q hS a a' (fun V f hf => congrArg ULift.down hf)

/-! ### `ψ` is a monomorphism -/

/-- The represented projection `Spin_q → PSpin_q` of group schemes. -/
def piQ (M : Matrix (Fin m) (Fin m) ℤ) : spinGrpQ M ⟶ candidateAbsoluteGroup M :=
  (SpinMuTwoGeneralChosenGroupIso.chosenHopfToSpinGrpQIso M).inv ≫ candidateAbsoluteProjection M

theorem scalar_comp_piQ (M : Matrix (Fin m) (Fin m) ℤ) : scalarGrpHomQ M ≫ piQ M = 0 := by
  have h := SpinMuTwoGeneralChosenScalarSquare.chosenScalarSquare M
  have h2 : SpinMuTwoGeneralChosenScalarSquare.chosenHopfMuTwoToMuTwoGrpIso.hom ≫
      (scalarGrpHomQ M ≫ piQ M) = 0 := by
    rw [← Category.assoc, ← h, piQ]
    have h3 := (SpinMuTwoGeneralChosenGroupIso.chosenHopfToSpinGrpQIso M).hom_inv_id_assoc
      (candidateAbsoluteProjection M)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (fun k => SpinMuTwoGeneralBigFppfScalar.chosenScalarAbsoluteMap M ≫ k)
      h3).trans (SpinMuTwoGeneralBigFppfScalar.chosenScalarAbsoluteMap_comp_projection M)
  exact (cancel_epi _).1 (h2.trans comp_zero.symm)

theorem spinSheafIso_inv_proj : (spinSheafIso b q).inv ≫ proj b q = projection b q := by
  unfold proj; rw [Iso.inv_hom_id_assoc]

theorem projection_app (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ (spinGrpQ (describingMatrix b q)).X) :
    (projection b q).hom.hom.hom.app T (ULift.up u) =
      ULift.up (u ≫ (piQ (describingMatrix b q)).hom.hom) := rfl

theorem psi_projection_app (T : Scheme.{0}ᵒᵖ)
    (u : T.unop ⟶ (spinGrpQ (describingMatrix b q)).X) :
    (psi b q).hom.hom.hom.app T (ULift.up (u ≫ (piQ (describingMatrix b q)).hom.hom)) =
      (toSheafify J (pgspinPresheaf b q).X).app T (ULift.up ((CFb b q).spinToPGSpin _
        ((eSpin b q).hom.app T u))) := by
  rw [← projection_app, ← phiY_app]
  exact types_congr_hom (NatTrans.congr_app (congrArg
    (fun f : SpinMuTwoFiniteFreeBigFppfNoMatrix.spinBigFppfGroup b q ⟶ pgspinSheaf b q =>
      f.hom.hom.hom) (projection_psi b q)) T) (ULift.up u)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two points of `Spin_q` with the same image in `GSpin/𝔾_m` (presheaf level) have the same
image in `PSpin_q`. -/
theorem piQ_eq_of (T : Scheme.{0}ᵒᵖ) (a c : T.unop ⟶ (spinGrpQ (describingMatrix b q)).X)
    (h : (CFb b q).spinToPGSpin _
        ((finiteFreeSpinGroupYonedaIso b q _ (describingMatrix_spec b q)).hom.app T a) =
      (CFb b q).spinToPGSpin _
        ((finiteFreeSpinGroupYonedaIso b q _ (describingMatrix_spec b q)).hom.app T c)) :
    a ≫ (piQ (describingMatrix b q)).hom.hom = c ≫ (piQ (describingMatrix b q)).hom.hom := by
  obtain ⟨A, hA⟩ : ∃ A : (CFb b q).spinSub (Scheme.Γ.obj T),
      (eSpin b q).hom.app T a = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : (CFb b q).spinSub (Scheme.Γ.obj T),
      (eSpin b q).hom.app T c = C := ⟨_, rfl⟩
  rw [hA, hC] at h
  have hw : A⁻¹ * C ∈ ((CFb b q).spinToPGSpin _).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [CliffFamily.ker_spinToPGSpin] at hw
  obtain ⟨ξ, hξ⟩ := hw
  obtain ⟨ζ, hζ⟩ : ∃ ζ : T.unop ⟶ Spec (CommRingCat.of SpinMuTwoCoord.MuTwoCoord),
      (specRepresentableBy _ _ SpinMuTwoGroupScheme.rootPointIso).homEquiv ζ = ξ :=
    ⟨_, Equiv.apply_symm_apply _ ξ⟩
  have hs : (eSpin b q).hom.app T (ζ ≫ (scalarGrpHomQ (describingMatrix b q)).hom.hom) =
      A⁻¹ * C := by
    rw [e_scalar b q T.unop ζ, hζ, hξ]
  have inj : Function.Injective ((eSpin b q).hom.app T) :=
    (GrpCat.mono_iff_injective _).1 inferInstance
  have hc : c = a * (ζ ≫ (scalarGrpHomQ (describingMatrix b q)).hom.hom) := by
    apply inj
    rw [map_mul, hA, hC, hs, mul_inv_cancel_left]
  have h1 : (ζ ≫ (scalarGrpHomQ (describingMatrix b q)).hom.hom) ≫
      (piQ (describingMatrix b q)).hom.hom = 1 := by
    have h0 : (scalarGrpHomQ (describingMatrix b q) ≫ piQ (describingMatrix b q)).hom.hom =
        toUnit _ ≫ η := by
      rw [scalar_comp_piQ]; rfl
    rw [Category.assoc]
    change ζ ≫ (scalarGrpHomQ (describingMatrix b q) ≫ piQ (describingMatrix b q)).hom.hom = 1
    rw [h0, Hom.one_def]
    exact comp_toUnit_assoc ζ _
  rw [hc, MonObj.mul_comp, h1, mul_one]

theorem projection_isLocallySurjective :
    Presheaf.IsLocallySurjective J (projection b q).hom.hom.hom := by
  have h1 : Epi (candidateBigFppfProjection (describingMatrix b q)).hom.hom := by
    rw [candidateBigFppfProjection_underlying]
    exact SpinMuTwoGeneralCandidateBigFppfLiftedEpi.projection_epi _
  have h2a : Epi ((Grp.forget _).mapIso (bigFppfYonedaGroup.mapIso
      (SpinMuTwoGeneralChosenGroupIso.chosenHopfToSpinGrpQIso (describingMatrix b q)).symm)).hom :=
    inferInstance
  have h2 : Epi (projection b q).hom.hom := epi_comp' h2a h1
  exact (Sheaf.isLocallySurjective_iff_epi _).2 h2

theorem psi_isLocallyInjective : Presheaf.IsLocallyInjective J (psi b q).hom.hom.hom := by
  have hs := projection_isLocallySurjective b q
  constructor
  intro T x y h
  apply J.transitive (J.intersection_covering
    (Presheaf.imageSieve_mem J (projection b q).hom.hom.hom x)
    (Presheaf.imageSieve_mem J (projection b q).hom.hom.hom y))
  rintro V f ⟨⟨⟨u⟩, hu⟩, ⟨⟨v⟩, hv⟩⟩
  have hψ : (psi b q).hom.hom.hom.app (op V)
        ((projection b q).hom.hom.hom.app (op V) (ULift.up u)) =
      (psi b q).hom.hom.hom.app (op V)
        ((projection b q).hom.hom.hom.app (op V) (ULift.up v)) := by
    rw [hu, hv, NatTrans.naturality_apply, NatTrans.naturality_apply, h]
  rw [projection_app, projection_app, psi_projection_app, psi_projection_app] at hψ
  have h3 := piQ_eq_of b q (op V) u v
    (congrArg ULift.down (toSheafify_pg_injective b q V hψ))
  have hmem : Presheaf.equalizerSieve x y f := by
    change (pspinSheaf b q).X.obj.map f.op x = (pspinSheaf b q).X.obj.map f.op y
    rw [← hu, ← hv, projection_app, projection_app, h3]
  exact J.covering_of_eq_top (Sieve.pullback_eq_top_of_mem _ hmem)

theorem psi_mono : Mono (psi b q) := by
  have : Mono (psi b q).hom.hom := by
    haveI := psi_isLocallyInjective b q
    exact Sheaf.mono_of_isLocallyInjective _
  exact (Grp.forget _).mono_of_mono_map this

/-! ### `ψ` is an epimorphism -/

theorem sqrtAlg_faithfullyFlat {R : Type} [CommRing R] (c : R) :
    Module.FaithfullyFlat R (CliffFamily.SqrtAlg c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · haveI : Subsingleton (CliffFamily.SqrtAlg c) := Module.subsingleton R _
    exact Module.FaithfullyFlat.of_linearEquiv R (Fin 1 →₀ R) (LinearEquiv.ofSubsingleton _ _)
  · exact (CliffFamily.sqrtAlg_fppf c).2.2.2.1

theorem sqrtAlg_finitePresentation {R : Type} [CommRing R] (c : R) :
    Algebra.FinitePresentation R (CliffFamily.SqrtAlg c) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)

/-- `Spec R[t]/(t²-c) → Spec R` is flat, surjective and locally of finite presentation. -/
theorem sqrtAlg_spec_fppf {R : CommRingCat.{0}} (c : R) :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R (CliffFamily.SqrtAlg c)))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (CliffFamily.SqrtAlg c)))) ∧
      LocallyOfFinitePresentation
        (Spec.map (CommRingCat.ofHom (algebraMap R (CliffFamily.SqrtAlg c)))) := by
  have h1 := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R (CliffFamily.SqrtAlg c)))).2
    (by haveI := sqrtAlg_faithfullyFlat c
        exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  refine ⟨h1.1, h1.2, ?_⟩
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  haveI := sqrtAlg_finitePresentation c
  exact RingHom.finitePresentation_algebraMap.2 inferInstance

/-- Ring identity for the base change `V ×_{Spec Γ V} Spec S → V`. -/
theorem pullback_appTop (V : Scheme.{0}) {S' : CommRingCat.{0}} (φ : Γ(V, ⊤) ⟶ S') :
    (pullback.fst V.toSpecΓ (Spec.map φ)).appTop =
      φ ≫ (Scheme.ΓSpecIso S').inv ≫ (pullback.snd V.toSpecΓ (Spec.map φ)).appTop := by
  have h := congrArg Scheme.Hom.appTop (pullback.condition (f := V.toSpecΓ) (g := Spec.map φ))
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← h, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 800000 in
theorem psi_proj_app (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ (spinGrpQ (describingMatrix b q)).X) :
    (psi b q).hom.hom.hom.app T ((projection b q).hom.hom.hom.app T (ULift.up u)) =
      (toSheafify J (pgspinPresheaf b q).X).app T
        (ULift.up ((CFb b q).spinToPGSpin _ ((eSpin b q).hom.app T u))) := by
  rw [projection_app]; exact psi_projection_app b q T u

set_option maxHeartbeats 1600000 in
theorem cover_alg (V : Scheme.{0}) (g : (CFb b q).gspinSub Γ(V, ⊤)) (S' : CommRingCat.{0})
    (φ : Γ(V, ⊤) ⟶ S') (x : (CFb b q).spinSub S')
    (hx : (CFb b q).spinToPGSpin S' x =
      (QuotientGroup.mk ((CFb b q).gspinMap φ.hom g) : (CFb b q).PGSpin S')) :
    (CFb b q).spinToPGSpin Γ(pullback V.toSpecΓ (Spec.map φ), ⊤)
        ((CFb b q).spinMap ((Scheme.ΓSpecIso S').inv ≫
          (pullback.snd V.toSpecΓ (Spec.map φ)).appTop).hom x) =
      (CFb b q).pgspinMap (pullback.fst V.toSpecΓ (Spec.map φ)).appTop.hom
        (QuotientGroup.mk g : (CFb b q).PGSpin Γ(V, ⊤)) := by
  change (CFb b q).pgspinMap ((Scheme.ΓSpecIso S').inv ≫
      (pullback.snd V.toSpecΓ (Spec.map φ)).appTop).hom ((CFb b q).spinToPGSpin S' x) = _
  rw [hx]
  change (QuotientGroup.mk ((CFb b q).gspinMap ((Scheme.ΓSpecIso S').inv ≫
      (pullback.snd V.toSpecΓ (Spec.map φ)).appTop).hom ((CFb b q).gspinMap φ.hom g)) :
        (CFb b q).PGSpin Γ(pullback V.toSpecΓ (Spec.map φ), ⊤)) =
    QuotientGroup.mk ((CFb b q).gspinMap (pullback.fst V.toSpecΓ (Spec.map φ)).appTop.hom g)
  congr 1
  apply Subtype.ext
  change (CFb b q).Fm ((Scheme.ΓSpecIso S').inv ≫
      (pullback.snd V.toSpecΓ (Spec.map φ)).appTop).hom ((CFb b q).Fm φ.hom g.1) =
    (CFb b q).Fm (pullback.fst V.toSpecΓ (Spec.map φ)).appTop.hom g.1
  rw [← CliffFamily.Fm_comp, pullback_appTop]
  rfl

set_option maxHeartbeats 1600000 in
theorem psi_cover_lift (V : Scheme.{0}) (g : (CFb b q).gspinSub Γ(V, ⊤)) (S' : CommRingCat.{0})
    (φ : Γ(V, ⊤) ⟶ S') [Flat (Spec.map φ)] [Surjective (Spec.map φ)]
    [LocallyOfFinitePresentation (Spec.map φ)] (x : (CFb b q).spinSub S')
    (hx : (CFb b q).spinToPGSpin S' x =
      (QuotientGroup.mk ((CFb b q).gspinMap φ.hom g) : (CFb b q).PGSpin S')) :
    Presheaf.imageSieve (psi b q).hom.hom.hom
      ((toSheafify J (pgspinPresheaf b q).X).app (op V)
        (ULift.up (QuotientGroup.mk g : (CFb b q).PGSpin Γ(V, ⊤)))) ∈ J V := by
  have hcov : Sieve.generate (Presieve.singleton (pullback.fst V.toSpecΓ (Spec.map φ))) ∈ J V :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _)
  refine J.superset_covering ?_ hcov
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  obtain ⟨x', hx'⟩ : ∃ x' : (CFb b q).spinSub Γ(pullback V.toSpecΓ (Spec.map φ), ⊤),
      x' = (CFb b q).spinMap ((Scheme.ΓSpecIso S').inv ≫
        (pullback.snd V.toSpecΓ (Spec.map φ)).appTop).hom x := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := (GrpCat.epi_iff_surjective
    ((eSpin b q).hom.app (op (pullback V.toSpecΓ (Spec.map φ))))).1 inferInstance x'
  refine ⟨(projection b q).hom.hom.hom.app (op (pullback V.toSpecΓ (Spec.map φ))) (ULift.up u),
    ?_⟩
  refine (psi_proj_app b q _ u).trans ?_
  rw [hu]
  refine Eq.trans ?_ (types_congr_hom ((toSheafify J (pgspinPresheaf b q).X).naturality
    (pullback.fst V.toSpecΓ (Spec.map φ)).op)
    (ULift.up (QuotientGroup.mk g : (CFb b q).PGSpin Γ(V, ⊤))))
  refine congrArg ((toSheafify J (pgspinPresheaf b q).X).app
    (op (pullback V.toSpecΓ (Spec.map φ)))) ?_
  rw [hx']
  exact congrArg ULift.up (cover_alg b q V g S' φ x hx)

set_option maxHeartbeats 800000 in
theorem psi_isLocallySurjective_aux (V : Scheme.{0}) (z : (CFb b q).PGSpin Γ(V, ⊤)) :
    Presheaf.imageSieve (psi b q).hom.hom.hom
      ((toSheafify J (pgspinPresheaf b q).X).app (op V) (ULift.up z)) ∈ J V := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨-, -, ⟨c, hc⟩, -⟩ := ((CFb b q).mem_glgGSpin_iff' (g : (CFb b q).C Γ(V, ⊤))).1 g.2
  obtain ⟨t, x, -, -, hx⟩ := (CFb b q).exists_spin_lift g c hc
  obtain ⟨hf, hs, hl⟩ := sqrtAlg_spec_fppf (R := Γ(V, ⊤)) (c : Γ(V, ⊤))
  haveI := hf; haveI := hs; haveI := hl
  exact psi_cover_lift b q V g (CommRingCat.of (CliffFamily.SqrtAlg (c : Γ(V, ⊤))))
    (CommRingCat.ofHom (algebraMap Γ(V, ⊤) (CliffFamily.SqrtAlg (c : Γ(V, ⊤))))) x hx

theorem psi_isLocallySurjective : Presheaf.IsLocallySurjective J (psi b q).hom.hom.hom := by
  constructor
  intro T t
  apply J.transitive (Presheaf.imageSieve_mem J (toSheafify J (pgspinPresheaf b q).X) t)
  rintro V f ⟨⟨z⟩, hz⟩
  rw [Presheaf.pullback_imageSieve]
  have := psi_isLocallySurjective_aux b q V z
  rw [hz] at this
  exact this

/-- `ψ : PSpin_q → GSpin_q/𝔾_m` is an isomorphism of big-fppf group sheaves. -/
theorem psi_isIso : IsIso (psi b q) := by
  have : IsIso (psi b q).hom.hom := by
    haveI := psi_isLocallySurjective b q
    haveI := psi_isLocallyInjective b q
    exact (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨inferInstance, inferInstance⟩
  haveI : IsIso ((Mon.forget _).map (psi b q).hom) := this
  haveI : IsIso ((Grp.forget₂Mon _).map (psi b q)) := isIso_of_reflects_iso (psi b q).hom (Mon.forget _)
  exact isIso_of_reflects_iso _ (Grp.forget₂Mon _)

/-! ### The `𝔾_m`-torsor of lifts of a section of `GSpin/𝔾_m` -/

section Torsor

/-- The class of `g ∈ GSpin(Γ T)` in the presheaf `GSpin/𝔾_m`. -/
abbrev cls {T : Scheme.{0}} (g : (CFb b q).gspinSub Γ(T, ⊤)) :
    (pgspinPresheaf b q).X.obj (op T) :=
  ULift.up (QuotientGroup.mk g : (CFb b q).PGSpin Γ(T, ⊤))

theorem tS_cls_map {T T' : Scheme.{0}} (h : T' ⟶ T) (g : (CFb b q).gspinSub Γ(T, ⊤)) :
    (toSheafify J (pgspinPresheaf b q).X).app (op T') (cls b q ((CFb b q).gspinMap h.appTop.hom g)) =
      (pgspinSheaf b q).X.obj.map h.op ((toSheafify J (pgspinPresheaf b q).X).app (op T)
        (cls b q g)) :=
  types_congr_hom ((toSheafify J (pgspinPresheaf b q).X).naturality h.op) (cls b q g)

variable {X : Scheme.{0}} (s : (pgspinSheaf b q).X.obj.obj (op X))

/-- Lifts of `s` to `GSpin`: over `f : T → X`, the `g ∈ GSpin(Γ T)` whose class is `f^* s`. -/
def liftSet (T : Scheme.{0}ᵒᵖ) : Type :=
  {p : (T.unop ⟶ X) × (CFb b q).gspinSub Γ(T.unop, ⊤) //
    (toSheafify J (pgspinPresheaf b q).X).app (op T.unop) (cls b q p.2) =
      (pgspinSheaf b q).X.obj.map p.1.op s}

theorem liftSet_map_prop {T T' : Scheme.{0}ᵒᵖ} (g : T ⟶ T') (p : liftSet b q s T) :
    (toSheafify J (pgspinPresheaf b q).X).app (op T'.unop)
        (cls b q ((CFb b q).gspinMap g.unop.appTop.hom p.1.2)) =
      (pgspinSheaf b q).X.obj.map (g.unop ≫ p.1.1).op s := by
  rw [tS_cls_map, p.2]
  exact (CategoryTheory.Functor.map_comp_apply (pgspinSheaf b q).X.obj p.1.1.op g.unop.op s).symm

/-- The presheaf of lifts. -/
def liftPresheaf : Scheme.{0}ᵒᵖ ⥤ Type where
  obj T := liftSet b q s T
  map g := ↾fun p => ⟨(g.unop ≫ p.1.1, (CFb b q).gspinMap g.unop.appTop.hom p.1.2),
    liftSet_map_prop b q s g p⟩
  map_id T := by
    ext p
    apply Subtype.ext
    apply Prod.ext
    · exact Category.id_comp p.1.1
    · exact Subtype.ext ((CFb b q).Fm_id _)
  map_comp f g := by
    ext p
    apply Subtype.ext
    apply Prod.ext
    · exact (Category.assoc g.unop f.unop p.1.1).symm
    · exact Subtype.ext ((CFb b q).Fm_comp _ _ _)

theorem liftPresheaf_isSheaf : Presieve.IsSheaf J (liftPresheaf b q s) := by
  intro T S hS x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  let x1 : Presieve.FamilyOfElements (yoneda.obj X) S.arrows := fun V f hf => (x f hf).1.1
  have hx1 : x1.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V V' f g hf
    exact congrArg (fun p => p.1.1) (hx f g hf)
  obtain ⟨t1, ht1, ht1u⟩ := (yoneda_isSheaf X) S hS x1 hx1
  obtain ⟨r₀, hr₀⟩ := gamma_glue (Finset (Fin (CFb b q).n)) hS
    (fun V f hf => (CFb b q).coord Γ(V, ⊤) (x f hf).1.2.1)
    (by
      intro V V' f hf g i
      have := congrArg (fun p => p.1.2.1) (hx f g hf)
      simp only at this
      rw [this]
      exact congrFun (CliffFamily.coord_Fm (CFb b q) g.appTop.hom _) i)
  have hy : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ T) (hf : S f),
      (CFb b q).Fm f.appTop.hom ((CFb b q).elt Γ(T, ⊤) r₀) = (x f hf).1.2.1 := by
    intro V f hf
    apply (CFb b q).coord_injective
    funext i
    rw [CliffFamily.coord_Fm, Function.comp_apply, CliffFamily.coord_elt]
    exact hr₀ f hf i
  have hyG : (CFb b q).elt Γ(T, ⊤) r₀ ∈ glgGSpin ((CFb b q).Q Γ(T, ⊤)) :=
    mem_gspin_local hS (fun V f hf => by rw [hy f hf]; exact (x f hf).1.2.2)
  let g0 : (CFb b q).gspinSub Γ(T, ⊤) := ⟨(CFb b q).elt Γ(T, ⊤) r₀, hyG⟩
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1 (pgspinSheaf b q).X.2) S hS
  have heq : (toSheafify J (pgspinPresheaf b q).X).app (op T) (cls b q g0) =
      (pgspinSheaf b q).X.obj.map t1.op s := by
    apply hsep.isSeparatedFor.ext
    intro V f hf
    rw [← tS_cls_map]
    refine Eq.trans ?_ (CategoryTheory.Functor.map_comp_apply (pgspinSheaf b q).X.obj
      t1.op f.op s)
    have h2 : f ≫ t1 = (x f hf).1.1 := ht1 f hf
    change _ = (pgspinSheaf b q).X.obj.map (f ≫ t1).op s
    rw [h2, ← (x f hf).2]
    exact congrArg (fun z => (toSheafify J (pgspinPresheaf b q).X).app (op V) (cls b q z))
      (Subtype.ext (hy f hf))
  refine ⟨⟨(t1, g0), heq⟩, ?_, ?_⟩
  · intro V f hf
    apply Subtype.ext
    apply Prod.ext
    · exact ht1 f hf
    · exact Subtype.ext (hy f hf)
  · intro t ht
    apply Subtype.ext
    apply Prod.ext
    · exact ht1u t.1.1 (by intro V f hf; exact congrArg (fun p => p.1.1) (ht f hf))
    · apply Subtype.ext
      apply C_sep hS
      intro V f hf
      rw [hy f hf]
      exact congrArg (fun p => p.1.2.1) (ht f hf)

/-- The `𝔾_m`-torsor of local lifts of `s` to `GSpin`. -/
def liftTorsor : CliffAuto.BlackBox.FppfGmTorsors.FppfGmTorsor X where
  P := liftPresheaf b q s
  isSheaf := liftPresheaf_isSheaf b q s
  π := { app := fun T => ↾fun p => p.1.1, naturality := fun _ _ _ => rfl }
  act T c p := ⟨(p.1.1, (CFb b q).scalarHom Γ(T.unop, ⊤) c * p.1.2), by
    have h1 : (QuotientGroup.mk ((CFb b q).scalarHom Γ(T.unop, ⊤) c * p.1.2) :
        (CFb b q).PGSpin Γ(T.unop, ⊤)) = QuotientGroup.mk p.1.2 := by
      have h0 : (QuotientGroup.mk ((CFb b q).scalarHom Γ(T.unop, ⊤) c) :
          (CFb b q).PGSpin Γ(T.unop, ⊤)) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨c, rfl⟩
      rw [QuotientGroup.mk_mul, h0, one_mul]
    exact (congrArg (fun z => (toSheafify J (pgspinPresheaf b q).X).app (op T.unop)
      (ULift.up z)) h1).trans p.2⟩
  act_one T p := Subtype.ext (Prod.ext rfl (by
    show (CFb b q).scalarHom Γ(T.unop, ⊤) 1 * p.1.2 = p.1.2
    rw [map_one, one_mul]))
  act_mul T c d p := Subtype.ext (Prod.ext rfl (by
    show (CFb b q).scalarHom Γ(T.unop, ⊤) (c * d) * p.1.2 =
      (CFb b q).scalarHom Γ(T.unop, ⊤) c * ((CFb b q).scalarHom Γ(T.unop, ⊤) d * p.1.2)
    rw [map_mul, mul_assoc]))
  π_act T c p := rfl
  act_natural := by
    intro T T' g c p
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    show (CFb b q).Fm g.appTop.hom (algebraMap Γ(T, ⊤) _ (c : Γ(T, ⊤)) * p.1.2.1) =
      algebraMap Γ(T', ⊤) _ (g.appTop.hom c) * (CFb b q).Fm g.appTop.hom p.1.2.1
    rw [map_mul, CliffFamily.Fm_algebraMap]
  simplyTransitive T p p' h := by
    change p.1.1 = p'.1.1 at h
    have e1 := p.2
    have e2 := p'.2
    rw [h, ← e2] at e1
    have hp : (QuotientGroup.mk p.1.2 : (CFb b q).PGSpin Γ(T.unop, ⊤)) = QuotientGroup.mk p'.1.2 :=
      congrArg ULift.down (toSheafify_pg_injective b q T.unop e1)
    rw [QuotientGroup.eq] at hp
    obtain ⟨c, hc⟩ := hp
    have hcomm : ∀ (d : Γ(T.unop, ⊤)ˣ) (g : (CFb b q).gspinSub Γ(T.unop, ⊤)),
        (CFb b q).scalarHom Γ(T.unop, ⊤) d * g = g * (CFb b q).scalarHom Γ(T.unop, ⊤) d :=
      fun d g => Subtype.ext (Algebra.commutes _ _)
    have hcp : (CFb b q).scalarHom Γ(T.unop, ⊤) c * p.1.2 = p'.1.2 := by
      rw [hcomm, hc, mul_inv_cancel_left]
    refine ⟨c, Subtype.ext (Prod.ext h hcp), ?_⟩
    intro d hd
    have h1 : (CFb b q).scalarHom Γ(T.unop, ⊤) d * p.1.2 = p'.1.2 :=
      congrArg (fun p => p.1.2) hd
    have h2 := mul_right_cancel (h1.trans hcp.symm)
    exact Units.ext ((CFb b q).algebraMap_injective' (congrArg Subtype.val h2))
  locallyNonempty T f := by
    refine ⟨Presheaf.imageSieve (toSheafify J (pgspinPresheaf b q).X)
      ((pgspinSheaf b q).X.obj.map f.op s), Presheaf.imageSieve_mem J _ _, ?_⟩
    rintro V g ⟨⟨z⟩, hz⟩
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨⟨(g ≫ f, g0), hz.trans ?_⟩, rfl⟩
    exact (CategoryTheory.Functor.map_comp_apply (pgspinSheaf b q).X.obj f.op g.op s).symm

end Torsor

/-! ### Points over `Spec R` -/

/-- `GSpin(R)/R^× → (GSpin_q/𝔾_m)(Spec R)`. -/
def pointMap (R : Type) [CommRing R] :
    (CFb b q).PGSpin R → (pgspinSheaf b q).X.obj.obj (op (Spec (CommRingCat.of R))) :=
  fun x => (toSheafify J (pgspinPresheaf b q).X).app _
    (ULift.up ((CFb b q).pgspinMap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x))

theorem pgspinMap_bijective_of_iso {R R' : CommRingCat.{0}} (e : R ≅ R') :
    Function.Bijective ((CFb b q).pgspinMap e.hom.hom) := by
  have h1 : ∀ x, (CFb b q).pgspinMap e.inv.hom ((CFb b q).pgspinMap e.hom.hom x) = x := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk ((CFb b q).gspinMap _ ((CFb b q).gspinMap _ g)) = QuotientGroup.mk g
    congr 1
    apply Subtype.ext
    change (CFb b q).Fm _ ((CFb b q).Fm _ _) = _
    rw [← CliffFamily.Fm_comp, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id,
      CliffFamily.Fm_id]
  have h2 : ∀ x, (CFb b q).pgspinMap e.hom.hom ((CFb b q).pgspinMap e.inv.hom x) = x := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk ((CFb b q).gspinMap _ ((CFb b q).gspinMap _ g)) = QuotientGroup.mk g
    congr 1
    apply Subtype.ext
    change (CFb b q).Fm _ ((CFb b q).Fm _ _) = _
    rw [← CliffFamily.Fm_comp, ← CommRingCat.hom_comp, e.inv_hom_id, CommRingCat.hom_id,
      CliffFamily.Fm_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

theorem pointMap_injective (R : Type) [CommRing R] : Function.Injective (pointMap b q R) := by
  intro x y h
  have h' := toSheafify_pg_injective b q (Spec (CommRingCat.of R)) h
  exact (pgspinMap_bijective_of_iso b q (Scheme.ΓSpecIso (CommRingCat.of R)).symm).1
    (congrArg ULift.down h')

set_option maxHeartbeats 1600000 in
theorem pointMap_surjective (hbb : CliffAuto.BlackBox.FppfGmTorsors.FppfGmTorsorsTrivial)
    (R : Type) [CommRing R] [Subsingleton (CommRing.Pic R)] :
    Function.Surjective (pointMap b q R) := by
  intro s
  obtain ⟨p, hp⟩ := hbb R inferInstance (liftTorsor b q s)
  obtain ⟨y, hy⟩ := (pgspinMap_bijective_of_iso b q
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm).2
      (QuotientGroup.mk p.1.2 : (CFb b q).PGSpin Γ(Spec (CommRingCat.of R), ⊤))
  refine ⟨y, ?_⟩
  have h1 := p.2
  change p.1.1 = 𝟙 _ at hp
  rw [hp, op_id, CategoryTheory.Functor.map_id_apply] at h1
  exact (congrArg (fun z => (toSheafify J (pgspinPresheaf b q).X).app
    (op (Spec (CommRingCat.of R))) (ULift.up z)) hy).trans h1

/-- `ψ` as an isomorphism. -/
def psiIso : pspinSheaf b q ≅ pgspinSheaf b q :=
  haveI := psi_isIso b q
  asIso (psi b q)

theorem psiApp_bijective (T : Scheme.{0}ᵒᵖ) :
    Function.Bijective ((psiIso b q).inv.hom.hom.hom.app T) := by
  refine ⟨fun x y h => ?_, fun z => ⟨(psiIso b q).hom.hom.hom.hom.app T z,
    grp_iso_inv_hom_app _ T z⟩⟩
  have := congrArg ((psiIso b q).hom.hom.hom.hom.app T) h
  rwa [grp_iso_hom_inv_app, grp_iso_hom_inv_app] at this

/-! ### Main statements -/

/-- **`thm:short-exact-sequence`, clause (C), sheaf part** (auto-tex L3594–L3614):
"the inclusion `Spin_q ⊂ GSpin_q` induces an isomorphism `PSpin_q ≅ GSpin_q/𝔾_m`".

Here `PSpin_q = pspinSheaf b q` is Codex's represented quotient (clause (A)),
`GSpin_q/𝔾_m = pgspinSheaf b q` is the big-fppf sheafification of the presheaf of groups
`X ↦ GSpin(Γ X)/Γ(X)^×`, and `phi b q : Spin_q → GSpin_q/𝔾_m` is the map induced by
`Spin ⊂ GSpin`: on a point `u ∈ Spin_q(T)` (identified with `Spin(Γ T)` by Codex's
`finiteFreeSpinGroupYonedaIso`) it is the sheafified class of `u ∈ GSpin(Γ T)`.

1. `ψ = psi b q : PSpin_q → GSpin_q/𝔾_m` is an isomorphism of big-fppf group sheaves;
2. `ψ` is induced by the inclusion: `Spin_q → PSpin_q → GSpin_q/𝔾_m` is `phi b q`;
3. on points: for `u ∈ Spin_q(T)`, `ψ(ū) = [u]`. -/
theorem thm_short_exact_sequence_C :
    IsIso (psi b q) ∧ proj b q ≫ psi b q = phi b q ∧
    ∀ (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ (spinGrpQ (describingMatrix b q)).X),
      (psi b q).hom.hom.hom.app T ((projection b q).hom.hom.hom.app T (ULift.up u)) =
        (toSheafify J (pgspinPresheaf b q).X).app T
          (ULift.up ((CFb b q).spinToPGSpin _ ((eSpin b q).hom.app T u))) :=
  ⟨psi_isIso b q, proj_psi b q, fun T u => by
    rw [projection_app]; exact psi_projection_app b q T u⟩

/-- **`thm:short-exact-sequence`, clause (C), points** (auto-tex L3594–L3614):
"`PSpin_q(R) = GSpin_q(R)/R^×` for every commutative ring `R` with `Pic(R) = 0`. In particular
`PSpin_q(ℤ) = GSpin_q(ℤ)/{±1}`."

`pointMap b q R : GSpin(R)/R^× → (GSpin_q/𝔾_m)(Spec R)` is the canonical map (base change along
`R ≅ Γ(Spec R)`, then sheafification), and `ψ⁻¹` identifies the target with
`PSpin_q(Spec R)`.

1. for every `R`, `pointMap b q R` is injective (no hypothesis on `Pic`);
2. assuming the black box `FppfGmTorsorsTrivial` (Stacks 03P8 with 03AJ), for every `R` with
   `Pic(R) = 0`, `pointMap` and `ψ⁻¹ ∘ pointMap : GSpin(R)/R^× → PSpin_q(R)` are bijective;
3. in particular (`Pic ℤ = 0`, Mathlib) `GSpin(ℤ)/ℤ^× → PSpin_q(ℤ)` is bijective, and the
   scalars of `GSpin(ℤ)` are `{±1}`. -/
theorem thm_short_exact_sequence_points :
    (∀ (R : Type) [CommRing R], Function.Injective (pointMap b q R)) ∧
    (CliffAuto.BlackBox.FppfGmTorsors.FppfGmTorsorsTrivial →
      ∀ (R : Type) [CommRing R] [Subsingleton (CommRing.Pic R)],
        Function.Bijective (pointMap b q R) ∧
        Function.Bijective (fun x => (psiIso b q).inv.hom.hom.hom.app _ (pointMap b q R x))) ∧
    (CliffAuto.BlackBox.FppfGmTorsors.FppfGmTorsorsTrivial →
      Function.Bijective (fun x => (psiIso b q).inv.hom.hom.hom.app _ (pointMap b q ℤ x)) ∧
      ∀ g : (CFb b q).gspinSub ℤ, g ∈ (CFb b q).scalars ℤ ↔
        (g : (CFb b q).C ℤ) = 1 ∨ (g : (CFb b q).C ℤ) = -1) := by
  have hbij : CliffAuto.BlackBox.FppfGmTorsors.FppfGmTorsorsTrivial →
      ∀ (R : Type) [CommRing R] [Subsingleton (CommRing.Pic R)],
        Function.Bijective (pointMap b q R) ∧
        Function.Bijective (fun x => (psiIso b q).inv.hom.hom.hom.app _ (pointMap b q R x)) := by
    intro hbb R _ _
    have h1 : Function.Bijective (pointMap b q R) :=
      ⟨pointMap_injective b q R, pointMap_surjective b q hbb R⟩
    exact ⟨h1, (psiApp_bijective b q _).comp h1⟩
  refine ⟨fun R _ => pointMap_injective b q R, hbij, fun hbb => ⟨(hbij hbb ℤ).2,
    (CFb b q).mem_scalars_int_iff⟩⟩

end Points

end ShortExactSequenceC

end CliffAuto.Representability
