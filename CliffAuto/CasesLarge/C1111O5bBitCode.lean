import CliffAuto.CasesLarge.C1111O5bActionCode

/-!
# Finite signed-permutation codes

The 1920 Clifford-unit count quoted in the proof of `rem:not-invariant`
(auto tex L7437–7438) reduces to the image of the action code. The
permutation and five signs can be represented by a finite type of size
3840. This ambient size is not the image size, conjecturally 960.
-/

namespace CliffAuto.CasesLarge.C1111O5bBitCode

open CliffCases CliffAuto.CasesO5.NotInvariant

private abbrev U := CU O5b orders.2

/-- A permutation of five basis elements and five sign bits. -/
abbrev SignedCode := Equiv.Perm (Fin 5) × (Fin 5 → Bool)

noncomputable def bitCode (u : U) : SignedCode :=
  (psi u, fun k => decide (sgn u k = 1))

private theorem sign_eq_of_bit_eq (u v : U) (k : Fin 5)
    (h : (decide (sgn u k = 1) : Bool) = decide (sgn v k = 1)) :
    sgn u k = sgn v k := by
  rcases (sgn_spec u k).1 with hu | hu <;>
    rcases (sgn_spec v k).1 with hv | hv <;>
    simp [hu, hv] at h ⊢ <;>
    norm_num at h

/-- Equal finite signed codes have at most the scalar-sign lifts. -/
theorem bitCode_fibers (u v : U) (h : bitCode u = bitCode v) :
    ((v : Aˣ) : A) = ((u : Aˣ) : A) ∨
      ((v : Aˣ) : A) = -((u : Aˣ) : A) := by
  apply CliffAuto.CasesLarge.C1111O5bActionCode.actionCode_fibers u v
  apply Prod.ext
  · simpa only [CliffAuto.CasesLarge.C1111O5bActionCode.actionCode, bitCode] using
      congrArg (fun c : SignedCode => c.1) h
  · funext k
    apply sign_eq_of_bit_eq u v k
    simpa only [bitCode] using congrArg (fun c : SignedCode => c.2 k) h

/-- The ambient signed-permutation code type has 3840 elements. -/
theorem signedCode_card : Fintype.card SignedCode = 3840 := by
  norm_num [SignedCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm]

#print axioms CliffAuto.CasesLarge.C1111O5bBitCode.bitCode_fibers
#print axioms CliffAuto.CasesLarge.C1111O5bBitCode.signedCode_card

end CliffAuto.CasesLarge.C1111O5bBitCode
