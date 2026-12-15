module

public import WS2Full.Hand.PrefixAssemble
public import WS2Full.Hand.Assemble

@[expose] public section

/-!
# U2f: Theorem 4.1 (finite prefix), v0.5 numbering — `g = Φ` on `[0, (2k+2) W)`

The recurrence `phi_mex` is `Assemble.phi_mex` (zero exclusion, one treatment, eight witness theorems).
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-- **Theorem 4.1 (finite prefix).** -/
theorem prefix_theorem (H : ParH k h d) :
    ∀ n, n < (2 * k + 2) * Wof neg k h d →
      grundy (S (aOf k h d) (pOf neg k h d)) n = Phi neg k h d n :=
  prefix_of_recurrence H (fun c hc hi => phi_mex H c hc hi)

end WS2Full.Hand
