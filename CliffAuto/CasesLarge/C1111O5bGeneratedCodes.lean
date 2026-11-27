import CliffAuto.CasesLarge.C1111O5bRawCode

/-!
# Finite closure of the explicit oddball row codes

For the 1920 Clifford-unit count in `rem:not-invariant` (auto tex
L7437–7438), this finite computation multiplies the sixteen checked
row codes. The first layer consists of the identity and all sixteen
row codes. Later layers are prepared for a 960-code certificate.
-/

namespace CliffAuto.CasesLarge.C1111O5bGeneratedCodes

open CliffAuto.CasesLarge.C1111O5bRawCode (RawCode rawMul rawRowCode)

/-- The identity raw code. -/
def rawId : RawCode := (id, fun _ => true)

/-- Add every right product by one of the sixteen explicit row codes. -/
def step (s : Finset RawCode) : Finset RawCode :=
  s ∪ s.biUnion (fun x => (Finset.univ : Finset (Fin 16)).image
    (fun i => rawMul x (rawRowCode i)))

def layer1 : Finset RawCode := step {rawId}
def layer2 : Finset RawCode := step layer1
def layer3 : Finset RawCode := step layer2
def layer4 : Finset RawCode := step layer3

/-- The first right-product layer has sixteen distinct generators. -/
theorem layer1_card : layer1.card = 17 := by decide +kernel

#print axioms CliffAuto.CasesLarge.C1111O5bGeneratedCodes.layer1_card

end CliffAuto.CasesLarge.C1111O5bGeneratedCodes
