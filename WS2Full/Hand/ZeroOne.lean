module

public import WS2Full.Hand.Sources
public import WS2Full.Hand.CellAuto

@[expose] public section

/-!
# U2d: the cell recurrence, in four statements (manuscript Thm 4.1 proof)

* `phi_le_three` — every value of the profile is in `{0,1,2,3}` (eqs. `eq:partitions`, `eq:returns`);
* `phi_ne_L/U/C` — no legal source has the value of the cell: this contains "excluding zero options
  at a proposed zero" (`eq:leftone`, `eq:shift`, `eq:head` and the product tables) and the clause
  "1 ∉" of a proposed one, and the clauses "2 ∉", "3 ∉" of the witnesses;
* `phi_has_below` — every smaller value occurs among the legal sources: the zero left of a one
  (`eq:leftone`), and the triples `(L,U,C)` of the witness paragraphs ("Witnesses for the larger
  values", "The two returns").

Each statement is a finite case analysis in the atomic linear conditions of `phi` (parity of `q`,
comparisons of `q` with `j`, `k - 1`, `k`, of `r` with `h`, `d - h`), proved by `cellcases`
(`CellAuto.lean`): sign, component and row parity are split first, then every `if` is split and
the branch closed by `omega`.  The hand proof's partition identities enter only as the same linear
conditions.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem mem_optList (c : Cell) (x : Nat) :
    x ∈ optList neg k h d c ↔ (srcL neg k h d c).map (phi neg k h d) = some x ∨
      (srcU c).map (phi neg k h d) = some x ∨ (srcC neg k h d c).map (phi neg k h d) = some x := by
  unfold optList
  generalize srcL neg k h d c = a
  generalize srcU c = b
  generalize srcC neg k h d c = e
  cases a <;> cases b <;> cases e <;> simp [eq_comm]

theorem phi_le_three_true_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 0) : v ≤ 3 := by
  cellcases2

theorem phi_le_three_true_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 1) : v ≤ 3 := by
  cellcases2

theorem phi_le_three_false_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 0) : v ≤ 3 := by
  cellcases2

theorem phi_le_three_false_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 1) : v ≤ 3 := by
  cellcases2

theorem phi_le_three (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v) :
    v ≤ 3 := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact phi_le_three_true_0 H c hc hi _ h0 hn hp
  · exact phi_le_three_true_1 H c hc hi _ h0 hn hp
  · exact phi_le_three_false_0 H c hc hi _ h0 hn hp
  · exact phi_le_three_false_1 H c hc hi _ h0 hn hp

theorem phi_ne_L_true_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 0) : (srcL neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_L_true_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 1) : (srcL neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_L_false_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 0) : (srcL neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_L_false_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 1) : (srcL neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_L (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v) :
    (srcL neg k h d c).map (phi neg k h d) ≠ some v := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact phi_ne_L_true_0 H c hc hi _ h0 hn hp
  · exact phi_ne_L_true_1 H c hc hi _ h0 hn hp
  · exact phi_ne_L_false_0 H c hc hi _ h0 hn hp
  · exact phi_ne_L_false_1 H c hc hi _ h0 hn hp

theorem phi_ne_U_true_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 0) : (srcU c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_U_true_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 1) : (srcU c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_U_false_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 0) : (srcU c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_U_false_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 1) : (srcU c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_U (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v) :
    (srcU c).map (phi neg k h d) ≠ some v := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact phi_ne_U_true_0 H c hc hi _ h0 hn hp
  · exact phi_ne_U_true_1 H c hc hi _ h0 hn hp
  · exact phi_ne_U_false_0 H c hc hi _ h0 hn hp
  · exact phi_ne_U_false_1 H c hc hi _ h0 hn hp

theorem phi_ne_C_true_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 0) : (srcC neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_C_true_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = true) (hp : c.i % 2 = 1) : (srcC neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_C_false_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 0) : (srcC neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_C_false_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v)
    (hn : neg = false) (hp : c.i % 2 = 1) : (srcC neg k h d c).map (phi neg k h d) ≠ some v := by
  cellcases2

theorem phi_ne_C (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (v : Nat) (h0 : phi neg k h d c = v) :
    (srcC neg k h d c).map (phi neg k h d) ≠ some v := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact phi_ne_C_true_0 H c hc hi _ h0 hn hp
  · exact phi_ne_C_true_1 H c hc hi _ h0 hn hp
  · exact phi_ne_C_false_0 H c hc hi _ h0 hn hp
  · exact phi_ne_C_false_1 H c hc hi _ h0 hn hp

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_0_m0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 0) (hmM : c.m = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_0_m1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 0) (hmM : c.m = 1) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_0_m2 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 0) (hmM : c.m = 2) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_0_m3 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 0) (hmM : c.m = 3) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_0_m4 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 0) (hmM : c.m = 4) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

theorem phi_has_below_true_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  have hmm : c.m = 0 ∨ c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by
    have := hc.2.2.2.1; omega
  rcases hmm with hmM | hmM | hmM | hmM | hmM
  · exact phi_has_below_true_0_m0 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_0_m1 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_0_m2 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_0_m3 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_0_m4 H c hc hi _ h0 hn hp hmM

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 1) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m2_q0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 2) (hqq : c.q = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases4

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m2_q1lt (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 2) (hqq : 1 ≤ c.q ∧ c.q < c.i / 2) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases4

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m2_q1eq (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 2) (hqq : 1 ≤ c.q ∧ c.q = c.i / 2) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases4

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m2_q1gt (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 2) (hqq : 1 ≤ c.q ∧ c.i / 2 < c.q) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases4

theorem phi_has_below_true_1_m2_q1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 2) (hqq : 1 ≤ c.q) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  have hc3 : (1 ≤ c.q ∧ c.q < c.i / 2) ∨ (1 ≤ c.q ∧ c.q = c.i / 2) ∨ (1 ≤ c.q ∧ c.i / 2 < c.q) := by
    omega
  rcases hc3 with hqq | hqq | hqq
  · exact phi_has_below_true_1_m2_q1lt H c hc hi _ h0 hn hp hmM hqq
  · exact phi_has_below_true_1_m2_q1eq H c hc hi _ h0 hn hp hmM hqq
  · exact phi_has_below_true_1_m2_q1gt H c hc hi _ h0 hn hp hmM hqq

theorem phi_has_below_true_1_m2 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 2) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  rcases Nat.eq_zero_or_pos c.q with hqq | hqq
  · exact phi_has_below_true_1_m2_q0 H c hc hi _ h0 hn hp hmM hqq
  · exact phi_has_below_true_1_m2_q1 H c hc hi _ h0 hn hp hmM hqq

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m3 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 3) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_true_1_m4 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) (hmM : c.m = 4) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

theorem phi_has_below_true_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = true) (hp : c.i % 2 = 1) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  have hmm : c.m = 0 ∨ c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by
    have := hc.2.2.2.1; omega
  rcases hmm with hmM | hmM | hmM | hmM | hmM
  · exact phi_has_below_true_1_m0 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_1_m1 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_1_m2 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_1_m3 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_true_1_m4 H c hc hi _ h0 hn hp hmM

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_0_m0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 0) (hmM : c.m = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_0_m1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 0) (hmM : c.m = 1) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_0_m2 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 0) (hmM : c.m = 2) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_0_m3 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 0) (hmM : c.m = 3) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_0_m4 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 0) (hmM : c.m = 4) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

theorem phi_has_below_false_0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  have hmm : c.m = 0 ∨ c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by
    have := hc.2.2.2.1; omega
  rcases hmm with hmM | hmM | hmM | hmM | hmM
  · exact phi_has_below_false_0_m0 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_0_m1 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_0_m2 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_0_m3 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_0_m4 H c hc hi _ h0 hn hp hmM

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_1_m0 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 1) (hmM : c.m = 0) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_1_m1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 1) (hmM : c.m = 1) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_1_m2 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 1) (hmM : c.m = 2) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_1_m3 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 1) (hmM : c.m = 3) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

set_option maxHeartbeats 400000 in
theorem phi_has_below_false_1_m4 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 1) (hmM : c.m = 4) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  cellcases3

theorem phi_has_below_false_1 (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c)
    (hn : neg = false) (hp : c.i % 2 = 1) : (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  have hmm : c.m = 0 ∨ c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by
    have := hc.2.2.2.1; omega
  rcases hmm with hmM | hmM | hmM | hmM | hmM
  · exact phi_has_below_false_1_m0 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_1_m1 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_1_m2 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_1_m3 H c hc hi _ h0 hn hp hmM
  · exact phi_has_below_false_1_m4 H c hc hi _ h0 hn hp hmM

theorem phi_has_below (H : 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d) (c : Cell) (hc : Phys neg k h d c)
    (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (h0 : x < phi neg k h d c) :
    (srcL neg k h d c).map (phi neg k h d) = some x ∨ (srcU c).map (phi neg k h d) = some x ∨
      (srcC neg k h d c).map (phi neg k h d) = some x := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact phi_has_below_true_0 H c hc hi _ h0 hn hp
  · exact phi_has_below_true_1 H c hc hi _ h0 hn hp
  · exact phi_has_below_false_0 H c hc hi _ h0 hn hp
  · exact phi_has_below_false_1 H c hc hi _ h0 hn hp

/-- No legal source has the value of the cell. -/
theorem phi_not_mem (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1) :
    phi neg k h d c ∉ optList neg k h d c := by
  rw [mem_optList]
  rintro (e | e | e)
  · exact phi_ne_L H c hc hi _ rfl e
  · exact phi_ne_U H c hc hi _ rfl e
  · exact phi_ne_C H c hc hi _ rfl e

theorem below_mem (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (x : Nat) (hx : x < phi neg k h d c) : x ∈ optList neg k h d c := by
  rw [mem_optList]
  exact phi_has_below H c hc hi x hx

/-- A proposed zero has no zero among its legal sources. -/
theorem zero_excl (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (h0 : phi neg k h d c = 0) : 0 ∉ optList neg k h d c := by
  have := phi_not_mem H c hc hi
  rwa [h0] at this

/-- A proposed one has a zero source and no one among its legal sources. -/
theorem one_case (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (h1 : phi neg k h d c = 1) : 0 ∈ optList neg k h d c ∧ 1 ∉ optList neg k h d c := by
  refine ⟨below_mem H c hc hi 0 (by omega), ?_⟩
  have := phi_not_mem H c hc hi
  rwa [h1] at this

end WS2Full.Hand
