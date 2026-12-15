module

public import WS2Full.Hand.NearDefs
public import WS2Full.Hand.CellAuto

@[expose] public section

/-!
# U4b: Lemma 4.2 (two-row comparison), v0.5 eq. `eq:compare`

`F_m`, `G_m` are the profile values `Φ_{2k-2}`, `Φ_{2k-1}` at component `m` (pair `j = k-1`).  With
`θ = k mod 2` the manuscript's identities are, in `ℕ` (no subtraction):

```
F_1 - C_0 = (1-2θ) ξ_0     F_2 - Y = 2(1-θ) ξ_0     F_3 = Z                 (F_4 = 0)
G_0 - C_0 = 2(1-θ) ξ_0     G_1 - Y = 2(1-θ) ξ_0 + 2 ξ_1   G_2 - Z = 2 ξ_1   G_3 = G   (G_4 = 1)
```
and on `ξ_0 = 1`: `(F_1, C_0) = (1, 2θ)`.  Every statement is a linear-arithmetic fact about the
`if`-conditions of `phi` and the letters; the proofs split those conditions and close each branch
by `omega`.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

set_option hygiene false in
macro "cellcasesN" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hrow hm hr hq hqk hm' hneg ⊢
    subst hrow
    subst hm
    cases neg <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm' hneg) <;>
    (try simp only [lB, lY, lZ, lG, lC0, xi0, xi1, JC, EP, phi, phiEven, phiOdd, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Nat.reduceEqDiff, true_and, false_and, and_false,
      and_true, not_true_eq_false, not_false_eq_true, if_false, ne_eq, false_or, or_false]) <;>
    repeat' (first | omega | hsplit_goal)))

section
variable (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c)
include H hc

theorem cmp_F1 (hrow : c.i = 2 * k - 2) (hm : c.m = 1) :
    (k % 2 = 0 → phi neg k h d c = lC0 k h c.q c.r + xi0 k h c.q c.r) ∧
    (k % 2 = 1 → phi neg k h d c + xi0 k h c.q c.r = lC0 k h c.q c.r) ∧
    (xi0 k h c.q c.r = 1 → phi neg k h d c = 1 ∧ lC0 k h c.q c.r = 2 * (k % 2)) := by
  cellcasesN

theorem cmp_F2 (hrow : c.i = 2 * k - 2) (hm : c.m = 2) :
    (k % 2 = 0 → phi neg k h d c = lY k h c.q c.r + 2 * xi0 k h c.q c.r) ∧
    (k % 2 = 1 → phi neg k h d c = lY k h c.q c.r) := by
  cellcasesN

theorem cmp_F3 (hrow : c.i = 2 * k - 2) (hm : c.m = 3) :
    phi neg k h d c = lZ k c.q := by
  cellcasesN

theorem cmp_F4 (hrow : c.i = 2 * k - 2) (hm : c.m = 4) : phi neg k h d c = 0 := by
  cellcasesN

theorem cmp_G0 (hrow : c.i = 2 * k - 1) (hm : c.m = 0) :
    (k % 2 = 0 → phi neg k h d c = lC0 k h c.q c.r + 2 * xi0 k h c.q c.r) ∧
    (k % 2 = 1 → phi neg k h d c = lC0 k h c.q c.r) := by
  cellcasesN

theorem cmp_G1 (hrow : c.i = 2 * k - 1) (hm : c.m = 1) :
    (k % 2 = 0 → phi neg k h d c = lY k h c.q c.r + 2 * xi0 k h c.q c.r + 2 * xi1 k c.q) ∧
    (k % 2 = 1 → phi neg k h d c = lY k h c.q c.r + 2 * xi1 k c.q) := by
  cellcasesN

theorem cmp_G2 (hrow : c.i = 2 * k - 1) (hm : c.m = 2) :
    phi neg k h d c = lZ k c.q + 2 * xi1 k c.q := by
  cellcasesN

theorem cmp_G3 (hrow : c.i = 2 * k - 1) (hm : c.m = 3) :
    phi neg k h d c = lG k c.q := by
  cellcasesN

theorem cmp_G4 (hrow : c.i = 2 * k - 1) (hm : c.m = 4) : phi neg k h d c = 1 := by
  cellcasesN

end

end WS2Full.Hand
