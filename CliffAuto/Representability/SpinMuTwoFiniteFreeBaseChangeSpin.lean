import CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChange

/-!
# Spin and scalar points under the finite-free matrix model

For `thm:short-exact-sequence` (auto-tex L3594–L3614), the chosen-basis
isometry between the base change of a finite-free integral form and its
matrix model induces a Clifford-algebra isomorphism over every commutative
ring. It preserves intrinsic Spin membership and the scalar algebra map.
Naturality and transport of the group scheme and quotient remain separate.
-/

namespace CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin

open CliffAuto.Clifford CliffordAlgebra Module TensorProduct

variable {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℤ W]

private noncomputable def negBaseChangedIsometry
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R] :
    (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R)).IsometryEquiv
      (-(qR M R)) :=
  let e := SpinMuTwoFiniteFreeBaseChange.baseChangedIsometry b q M hM R
  { e.toLinearEquiv with
    map_app' := fun x => by
      simp only [neg_apply]
      exact congrArg Neg.neg (e.map_app x) }

/-- The paper-convention Clifford algebras of the base-changed form and
its matrix model are isomorphic over every commutative ring. -/
noncomputable def baseChangedCliffordIso
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R] :
    CliffordAlgebra (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R)) ≃ₐ[R]
      CliffordAlgebra (-(qR M R)) :=
  CliffordAlgebra.equivOfIsometry (negBaseChangedIsometry b q M hM R)

/-- On Clifford generators, the model isomorphism uses the chosen
base-changed basis coordinates. -/
theorem baseChangedCliffordIso_ι
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R]
    (v : R ⊗[ℤ] W) :
    baseChangedCliffordIso b q M hM R
      (ι (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R)) v) =
      ι (-(qR M R)) (SpinMuTwoFiniteFreeBaseChange.baseChangedCoords b R v) := by
  simp only [baseChangedCliffordIso, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.map_apply_ι]
  rfl

/-- The arbitrary-ring Clifford model preserves intrinsic Spin membership. -/
theorem baseChangedSpin_mem_iff
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R]
    (a : CliffordAlgebra (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R))) :
    a ∈ glgSpin (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R)) ↔
      baseChangedCliffordIso b q M hM R a ∈ glgSpin (-(qR M R)) := by
  exact (SpinTransport.mem_glgSpin_equiv_iff
    (negBaseChangedIsometry b q M hM R) a).symm

/-- The model isomorphism fixes every scalar of the value ring. -/
theorem baseChangedCliffordIso_scalar
    (b : Basis (Fin m) ℤ W) (q : QuadraticForm ℤ W)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : qR M ℤ = q.comp b.equivFun.symm.toLinearMap)
    (R : Type*) [CommRing R] (r : R) :
    baseChangedCliffordIso b q M hM R
      (algebraMap R (CliffordAlgebra
        (-(SpinMuTwoFiniteFreeBaseChange.baseChangedForm b q R))) r) =
      algebraMap R (CliffordAlgebra (-(qR M R))) r :=
  (baseChangedCliffordIso b q M hM R).commutes r

#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin.baseChangedCliffordIso
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin.baseChangedCliffordIso_ι
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin.baseChangedSpin_mem_iff
#print axioms CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin.baseChangedCliffordIso_scalar

end CliffAuto.Representability.SpinMuTwoFiniteFreeBaseChangeSpin
