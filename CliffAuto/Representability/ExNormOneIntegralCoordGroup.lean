import CliffAuto.Representability.ExNormOneBaseChangeGroup

/-!
# The integral norm-one coordinate group object

For `L8290-example` (auto tex lines 7991–7996), the displayed integral
coordinate algebra is regarded as an algebra over `ℤ`. The functor of
norm-one points is group-valued. This is preparatory to comparing its
categorical pullback along `Spec ℚ → Spec ℤ` with the rational model.
-/

namespace CliffAuto.Representability.ExNormOneIntegralCoordGroup

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CliffAuto.Representability
open CliffAuto.Representability.ExNormOneBaseChangeNatural

noncomputable abbrev integralCoordObj (n : ℤ) : CommAlgCat ℤ :=
  CommAlgCat.of ℤ (IntegralCoord n)

/-- The integral norm-one functor restricted to `ℤ`-algebras. -/
def integralPointFunctor (n : ℤ) : CommAlgCat.{0} ℤ ⥤ GrpCat.{0} :=
  forget₂ (CommAlgCat.{0} ℤ) CommRingCat.{0} ⋙
    ExNormOneFunctor.pointFunctor.{0} n

/-- Algebra maps from the integral coordinate ring are the same as ring maps. -/
noncomputable def integralAlgHomIso (n : ℤ) :
    coyoneda.obj (op (integralCoordObj n)) ≅
      forget₂ (CommAlgCat ℤ) CommRingCat ⋙
        coyoneda.obj (op (coordRing (fun _ : Unit => ExNormOneCoord.relation.{0} n))) :=
  NatIso.ofComponents
    (fun R => Equiv.toIso
      { toFun := fun f => CommRingCat.ofHom f.hom.toRingHom
        invFun := fun f => CommAlgCat.ofHom
          { toRingHom := f.hom
            commutes' := by
              intro z
              rw [RingHom.eq_intCast' (algebraMap ℤ (IntegralCoord n)),
                RingHom.eq_intCast' (algebraMap ℤ R)]
              exact map_intCast f.hom z }
        left_inv := by intro f; apply CommAlgCat.hom_ext; rfl
        right_inv := by intro f; apply CommRingCat.hom_ext; rfl })
    (by intro R S f; ext g; rfl)

/-- The integral coordinate algebra represents the norm-one group functor
after forgetting the group structure. -/
noncomputable def integralPointIso (n : ℤ) :
    coyoneda.obj (op (integralCoordObj n)) ≅
      integralPointFunctor n ⋙ forget GrpCat :=
  integralAlgHomIso n ≪≫
    Functor.isoWhiskerLeft (forget₂ (CommAlgCat ℤ) CommRingCat)
      (ExNormOneFunctor.pointIso.{0} n)

noncomputable def integralDoubleFunctor (n : ℤ) :
    (CommAlgCat ℤ)ᵒᵖᵒᵖ ⥤ GrpCat :=
  unopUnop (CommAlgCat ℤ) ⋙ integralPointFunctor n

noncomputable def integralYonedaIso (n : ℤ) :
    yoneda.obj (op (integralCoordObj n)) ≅
      unopUnop (CommAlgCat ℤ) ⋙ coyoneda.obj (op (integralCoordObj n)) :=
  NatIso.ofComponents
    (fun X => (opEquiv (unop X) (op (integralCoordObj n))).toIso)
    (by intro X Y f; rfl)

noncomputable def integralDoublePointIso (n : ℤ) :
    yoneda.obj (op (integralCoordObj n)) ≅
      integralDoubleFunctor n ⋙ forget GrpCat :=
  integralYonedaIso n ≪≫
    Functor.isoWhiskerLeft (unopUnop (CommAlgCat ℤ)) (integralPointIso n)

noncomputable def integralRepresentableBy (n : ℤ) :
    (integralDoubleFunctor n ⋙ forget GrpCat).RepresentableBy
      (op (integralCoordObj n)) :=
  Functor.representableByEquiv.symm (integralDoublePointIso n)

@[instance_reducible]
noncomputable def integralCoordGrpObj (n : ℤ) :
    GrpObj (op (integralCoordObj n)) :=
  GrpObj.ofRepresentableBy (op (integralCoordObj n))
    (integralDoubleFunctor n) (integralRepresentableBy n)

noncomputable def integralCoordGrp (n : ℤ) : Grp ((CommAlgCat ℤ)ᵒᵖ) :=
  letI := integralCoordGrpObj n
  Grp.mk (op (integralCoordObj n))

noncomputable local instance : (algSpec (CommRingCat.of ℤ)).Monoidal :=
  braidedAlgSpec.toMonoidal

/-- The integral affine group scheme over `Spec ℤ` represented by the
displayed norm-one coordinate algebra. -/
noncomputable def integralGroupScheme (n : ℤ) :
    Grp (Over (Spec (CommRingCat.of ℤ))) :=
  ((algSpec (CommRingCat.of ℤ)).mapGrp).obj (integralCoordGrp n)

/-- The actual categorical pullback of the integral group scheme along
`Spec ℚ ⟶ Spec ℤ`, still regarded as a group object over `Spec ℚ`. -/
noncomputable def integralGroupSchemeBaseChange (n : ℤ) :
    Grp (Over (Spec (CommRingCat.of ℚ))) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))).mapGrp).obj
    (integralGroupScheme n)

/-- After forgetting its group law, the actual pullback is the affine
pullback compared with the rational coordinate scheme in
`ExNormOneBaseChangeTensor.baseChangeSchemeIso`. -/
noncomputable def integralBaseChangeUnderlyingIso (n : ℤ) :
    (integralGroupSchemeBaseChange n).X.left ≅
      Spec (CommRingCat.of (ExNormOneQCoord.Coord (n : ℚ))) := by
  change pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (IntegralCoord n))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) ≅ _
  exact pullbackSymmetry _ _ ≪≫ ExNormOneBaseChangeTensor.baseChangeSchemeIso n

#print axioms integralPointFunctor
#print axioms integralAlgHomIso
#print axioms integralPointIso
#print axioms integralDoubleFunctor
#print axioms integralYonedaIso
#print axioms integralDoublePointIso
#print axioms integralRepresentableBy
#print axioms integralCoordGrpObj
#print axioms integralCoordGrp
#print axioms integralGroupScheme
#print axioms integralGroupSchemeBaseChange
#print axioms integralBaseChangeUnderlyingIso

end CliffAuto.Representability.ExNormOneIntegralCoordGroup
