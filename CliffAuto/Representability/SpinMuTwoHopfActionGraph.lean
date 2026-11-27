import CliffAuto.Representability.SpinMuTwoOrbitRelation
import CliffAuto.Representability.SpinMuTwoHopfIdealQuotientIso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic

/-!
# The scalar action graph in chosen Hopf coordinates

For the matrix-form part of `thm:short-exact-sequence`
(auto-tex L3594–L3614), the scalar Hopf ideal cuts out a closed
subgroup of the chosen Spin Hopf algebra. On points of every
commutative `ℤ`-algebra, its action graph is injective. This is the
coordinate-model analogue of `SpinMuTwoOrbitRelation.scalarGraph_injective`.
Identifying this graph with the two explicit affine-scheme relation
maps remains a separate step toward the integral quotient.
-/

namespace CliffAuto.Representability.SpinMuTwoHopfActionGraph

open TauCeti SpinMuTwoHopfPresentation SpinMuTwoHopfIdeal

variable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
variable (A : CommAlgCat ℤ)

private noncomputable abbrev SpinPoint :=
  HopfAlgebra.points (R := ℤ) (H := (spinHopfObj M).unop) A

private noncomputable abbrev ScalarPoint :=
  HopfAlgebra.points (R := ℤ)
    (H := TauCeti.CommHopfAlgCat.quotient (spinHopfObj M).unop (scalarIdeal M)) A

/-- The two projections of the scalar action graph on Hopf-algebra points. -/
noncomputable def scalarHopfGraph :
    SpinPoint M A × ScalarPoint M A → SpinPoint M A × SpinPoint M A :=
  fun p => (p.1, p.1 *
    TauCeti.CommHopfAlgCat.quotientPointsHom
      (spinHopfObj M).unop (scalarIdeal M) A p.2)

/-- The scalar action graph is injective on all commutative-algebra points
in the chosen Hopf presentation. -/
theorem scalarHopfGraph_injective : Function.Injective (scalarHopfGraph M A) := by
  intro p q h
  have hfirst : p.1 = q.1 :=
    congrArg (fun z : SpinPoint M A × SpinPoint M A => z.1) h
  cases p with
  | mk g n =>
    cases q with
    | mk g' n' =>
      cases hfirst
      have hsecond : g * TauCeti.CommHopfAlgCat.quotientPointsHom
            (spinHopfObj M).unop (scalarIdeal M) A n =
          g * TauCeti.CommHopfAlgCat.quotientPointsHom
            (spinHopfObj M).unop (scalarIdeal M) A n' :=
        congrArg (fun z : SpinPoint M A × SpinPoint M A => z.2) h
      have hn : n = n' :=
        TauCeti.CommHopfAlgCat.quotientPointsHom_injective
          (spinHopfObj M).unop (scalarIdeal M) A (mul_left_cancel hsecond)
      cases hn
      rfl

/-- The scalar orbit relation on points in the chosen Hopf presentation. -/
def scalarHopfRelated (g h : SpinPoint M A) : Prop :=
  ∃ n : ScalarPoint M A,
    g * TauCeti.CommHopfAlgCat.quotientPointsHom
      (spinHopfObj M).unop (scalarIdeal M) A n = h

/-- The chosen Hopf-coordinate scalar orbit relation is an equivalence relation
on points over every commutative ℤ-algebra. -/
theorem scalarHopfRelated_equivalence : Equivalence (scalarHopfRelated M A) := by
  constructor
  · intro g
    refine ⟨1, ?_⟩
    simp
  · intro g h hgh
    obtain ⟨n, hn⟩ := hgh
    refine ⟨n⁻¹, ?_⟩
    calc
      h * TauCeti.CommHopfAlgCat.quotientPointsHom
          (spinHopfObj M).unop (scalarIdeal M) A n⁻¹ =
          (g * TauCeti.CommHopfAlgCat.quotientPointsHom
            (spinHopfObj M).unop (scalarIdeal M) A n) *
            TauCeti.CommHopfAlgCat.quotientPointsHom
              (spinHopfObj M).unop (scalarIdeal M) A n⁻¹ := by rw [hn]
      _ = g := by simp
  · intro g h k hgh hhk
    obtain ⟨n, hn⟩ := hgh
    obtain ⟨n', hn'⟩ := hhk
    refine ⟨n * n', ?_⟩
    calc
      g * TauCeti.CommHopfAlgCat.quotientPointsHom
          (spinHopfObj M).unop (scalarIdeal M) A (n * n') =
          (g * TauCeti.CommHopfAlgCat.quotientPointsHom
            (spinHopfObj M).unop (scalarIdeal M) A n) *
            TauCeti.CommHopfAlgCat.quotientPointsHom
              (spinHopfObj M).unop (scalarIdeal M) A n' := by simp [mul_assoc]
      _ = h * TauCeti.CommHopfAlgCat.quotientPointsHom
            (spinHopfObj M).unop (scalarIdeal M) A n' := by rw [hn]
      _ = k := hn'

#print axioms CliffAuto.Representability.SpinMuTwoHopfActionGraph.scalarHopfGraph_injective
#print axioms CliffAuto.Representability.SpinMuTwoHopfActionGraph.scalarHopfRelated_equivalence

end CliffAuto.Representability.SpinMuTwoHopfActionGraph
