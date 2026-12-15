module

public import WS2Full.Hand.Bits
public import WS2Full.Hand.Sources

@[expose] public section

/-!
# U2h: the profile in manuscript form, the zero indicator `Z`, and `[Φ = 1] = [n ≥ a] Z(n - a)`
(v0.5 §4, eqs. `eq:profile`, `eq:masks`, `eq:leftone`)
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem phi_eq_phiMs_true_0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = true) (hp : c.i % 2 = 0) :
    phi neg k h d c = phiMs neg k h d c := by
  cellcasesB2

theorem phi_eq_phiMs_true_1 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = true) (hp : c.i % 2 = 1) :
    phi neg k h d c = phiMs neg k h d c := by
  cellcasesB2

theorem phi_eq_phiMs_false_0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = false) (hp : c.i % 2 = 0) :
    phi neg k h d c = phiMs neg k h d c := by
  cellcasesB2

theorem phi_eq_phiMs_false_1 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = false) (hp : c.i % 2 = 1) :
    phi neg k h d c = phiMs neg k h d c := by
  cellcasesB2

/-- The two defining forms of the profile agree. -/
theorem phi_eq_phiMs (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1) :
    phi neg k h d c = phiMs neg k h d c := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact phi_eq_phiMs_true_0 H c hc hi hn hp
  · exact phi_eq_phiMs_true_1 H c hc hi hn hp
  · exact phi_eq_phiMs_false_0 H c hc hi hn hp
  · exact phi_eq_phiMs_false_1 H c hc hi hn hp

theorem Zind_eq_Zmask_true_0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = true) (hp : c.i % 2 = 0) :
    Zind neg k h d c = Zmask neg k h d c := by
  unfold Zind
  cellcasesB2

theorem Zind_eq_Zmask_true_1 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = true) (hp : c.i % 2 = 1) :
    Zind neg k h d c = Zmask neg k h d c := by
  unfold Zind
  cellcasesB2

theorem Zind_eq_Zmask_false_0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = false) (hp : c.i % 2 = 0) :
    Zind neg k h d c = Zmask neg k h d c := by
  unfold Zind
  cellcasesB2

theorem Zind_eq_Zmask_false_1 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = false) (hp : c.i % 2 = 1) :
    Zind neg k h d c = Zmask neg k h d c := by
  unfold Zind
  cellcasesB2

/-- Eq. `eq:masks`: `[Φ = 0] = Z`. -/
theorem Zind_eq_Zmask (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1) :
    Zind neg k h d c = Zmask neg k h d c := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact Zind_eq_Zmask_true_0 H c hc hi hn hp
  · exact Zind_eq_Zmask_true_1 H c hc hi hn hp
  · exact Zind_eq_Zmask_false_0 H c hc hi hn hp
  · exact Zind_eq_Zmask_false_1 H c hc hi hn hp

theorem leftone_cell_true_0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = true) (hp : c.i % 2 = 0) :
    (if phi neg k h d c = 1 then 1 else 0) =
      (match srcL neg k h d c with
       | none => 0
       | some s => Zind neg k h d s) := by
  unfold Zind
  cellcasesB2

theorem leftone_cell_true_1 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = true) (hp : c.i % 2 = 1) :
    (if phi neg k h d c = 1 then 1 else 0) =
      (match srcL neg k h d c with
       | none => 0
       | some s => Zind neg k h d s) := by
  unfold Zind
  cellcasesB2

theorem leftone_cell_false_0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = false) (hp : c.i % 2 = 0) :
    (if phi neg k h d c = 1 then 1 else 0) =
      (match srcL neg k h d c with
       | none => 0
       | some s => Zind neg k h d s) := by
  unfold Zind
  cellcasesB2

theorem leftone_cell_false_1 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (hn : neg = false) (hp : c.i % 2 = 1) :
    (if phi neg k h d c = 1 then 1 else 0) =
      (match srcL neg k h d c with
       | none => 0
       | some s => Zind neg k h d s) := by
  unfold Zind
  cellcasesB2

/-- Eq. `eq:leftone`, at the cell level: `[Φ(c) = 1] = [L legal] Z(L(c))`. -/
theorem leftone_cell (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1) :
    (if phi neg k h d c = 1 then 1 else 0) =
      (match srcL neg k h d c with
       | none => 0
       | some s => Zind neg k h d s) := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact leftone_cell_true_0 H c hc hi hn hp
  · exact leftone_cell_true_1 H c hc hi hn hp
  · exact leftone_cell_false_0 H c hc hi hn hp
  · exact leftone_cell_false_1 H c hc hi hn hp

end WS2Full.Hand
