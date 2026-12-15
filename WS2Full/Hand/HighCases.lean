module

public import WS2Full.Hand.Structure

@[expose] public section

/-!
# U2j: the high values — the eight cases (v0.5 Thm 4.1 proof, "Witnesses for the larger values" and
"The two returns")

Names follow the manuscript.  Cell `c = (i, m, q, r)`, `j = i / 2`; `(L,U,C)` are the values of the
sources in the order of the manuscript.  The class hypotheses are the manuscript's conditions
(`eq:high` and the return conditions `Jz = 1`, `E = 1`).

1. `witness_even_q2`    even quarter 2, `q = j` odd:   `(L,U,C) = (1, 2+J, 0)`, value `3-J`;
2. `witness_odd_q0`     odd quarter 0, `J = 0, q ≥ j`: `(L,U) = (1,0)`, `C ∈ {absent, 3(1-u)}`, value `2`;
3. `witness_odd_q1`     odd quarter 1, `q + b > j`:    `(2-J, 1, 0)`, value `3-J`;
4. `witness_odd_q2`     odd quarter 2, `q > j`:        `(3-J, 0, 1)`, value `2+J`;
5. `witness_odd_q3`     odd quarter 3, `q + b > j+1`:  `(2+J, 1, 0)`, value `3-J`;
6. `return_Jz`          even quarter 0 with `Jz = 1`:   `(1,1,0)`, value `2`;
7. `return_E_even`      even pulse at `m = 3+ε`, `E=1`: `(1,1,0)`, value `2`;
8. `return_E_odd`       odd pulse at `m = 2+ε`, `E=1`:  `(1,1,0)`, value `2`.
`high_exhaust` says that these exhaust the cells of value at least two ("the cases exhaust
`eq:profile`").
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-- Triple of source values, as options (an absent source is `none`). -/
def srcVals (neg : Bool) (k h d : Nat) (c : Cell) : Option Nat × Option Nat × Option Nat :=
  ((srcL neg k h d c).map (phi neg k h d), (srcU c).map (phi neg k h d),
   (srcC neg k h d c).map (phi neg k h d))

section
variable (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
include H hc hi

theorem witness_even_q2 (hcl : c.i % 2 = 0 ∧ c.m = 2 ∧
      wbit (c.i / 2) c.q - zbit (c.i / 2) c.q = 1) :
    phi neg k h d c = 3 - Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some 1, some (2 + Jbit k h c.q c.r), some 0) := by
  unfold srcVals
  cellcasesK2

theorem witness_odd_q0 (hcl : c.i % 2 = 1 ∧ c.m = 0 ∧ Jbit k h c.q c.r = 0 ∧ c.i / 2 ≤ c.q) :
    phi neg k h d c = 2 ∧ (srcL neg k h d c).map (phi neg k h d) = some 1 ∧
    (srcU c).map (phi neg k h d) = some 0 ∧
    (∀ x, (srcC neg k h d c).map (phi neg k h d) = some x → x = 3 * (1 - ubit (c.i / 2) c.q)) := by
  cellcasesK2 <;> (try (intro x hx; exact hx.elim))

set_option maxHeartbeats 400000 in
theorem witness_odd_q1 (hcl : c.i % 2 = 1 ∧ c.m = 1 ∧
      1 - zbit (c.i / 2) c.q - ubit (c.i / 2) c.q = 1) :
    phi neg k h d c = 3 - Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (2 - Jbit k h c.q c.r), some 1, some 0) := by
  unfold srcVals
  cellcasesK2

set_option maxHeartbeats 400000 in
theorem witness_odd_q2_true (hn : neg = true) (hcl : c.i % 2 = 1 ∧ c.m = 2 ∧
      1 - wbit (c.i / 2) c.q - ubit (c.i / 2) c.q = 1) :
    phi neg k h d c = 2 + Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (3 - Jbit k h c.q c.r), some 0, some 1) := by
  unfold srcVals
  cellcasesK3

set_option maxHeartbeats 400000 in
theorem witness_odd_q2_false (hn : neg = false) (hcl : c.i % 2 = 1 ∧ c.m = 2 ∧
      1 - wbit (c.i / 2) c.q - ubit (c.i / 2) c.q = 1) :
    phi neg k h d c = 2 + Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (3 - Jbit k h c.q c.r), some 0, some 1) := by
  unfold srcVals
  cellcasesK3

theorem witness_odd_q2 (hcl : c.i % 2 = 1 ∧ c.m = 2 ∧
      1 - wbit (c.i / 2) c.q - ubit (c.i / 2) c.q = 1) :
    phi neg k h d c = 2 + Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (3 - Jbit k h c.q c.r), some 0, some 1) := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · exact witness_odd_q2_true H c hc hi hn hcl
  · exact witness_odd_q2_false H c hc hi hn hcl


set_option maxHeartbeats 400000 in
theorem witness_odd_q3_true (hn : neg = true) (hcl : c.i % 2 = 1 ∧ c.m = 3 ∧
      1 - wbit (c.i / 2) c.q - nbit (c.i / 2) c.q = 1) :
    phi neg k h d c = 3 - Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (2 + Jbit k h c.q c.r), some 1, some 0) := by
  unfold srcVals
  cellcasesK3

set_option maxHeartbeats 400000 in
theorem witness_odd_q3_false (hn : neg = false) (hcl : c.i % 2 = 1 ∧ c.m = 3 ∧
      1 - wbit (c.i / 2) c.q - nbit (c.i / 2) c.q = 1) :
    phi neg k h d c = 3 - Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (2 + Jbit k h c.q c.r), some 1, some 0) := by
  unfold srcVals
  cellcasesK3

theorem witness_odd_q3 (hcl : c.i % 2 = 1 ∧ c.m = 3 ∧
      1 - wbit (c.i / 2) c.q - nbit (c.i / 2) c.q = 1) :
    phi neg k h d c = 3 - Jbit k h c.q c.r ∧
    srcVals neg k h d c = (some (2 + Jbit k h c.q c.r), some 1, some 0) := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · exact witness_odd_q3_true H c hc hi hn hcl
  · exact witness_odd_q3_false H c hc hi hn hcl


theorem return_Jz (hcl : c.i % 2 = 0 ∧ c.m = 0 ∧ Jbit k h c.q c.r * zbit (c.i / 2) c.q = 1) :
    phi neg k h d c = 2 ∧ srcVals neg k h d c = (some 1, some 1, some 0) := by
  unfold srcVals
  cellcasesK2

theorem return_E_even (hcl : c.i % 2 = 0 ∧ c.m = pulseEven neg ∧
      Ebit k h d (c.i / 2) c.q c.r = 1) :
    phi neg k h d c = 2 ∧ srcVals neg k h d c = (some 1, some 1, some 0) := by
  unfold srcVals
  cellcasesK2

theorem return_E_odd (hcl : c.i % 2 = 1 ∧ c.m = pulseOdd neg ∧
      Ebit k h d (c.i / 2) c.q c.r = 1) :
    phi neg k h d c = 2 ∧ srcVals neg k h d c = (some 1, some 1, some 0) := by
  unfold srcVals
  cellcasesK2

/-- The eight classes of the manuscript in atomic conditions: `eq:partitions` turns
`w - z = [j odd, q = j]`, `1 - z - u = [q + b > j]`, `1 - w - u = [q > j]`, `1 - w - ν = [q + b > j + 1]`,
and the returns `J z = 1`, `E = 1` into the conditions below (`J = 0` is `JC`). -/
def HighClassA (neg : Bool) (k h d : Nat) (c : Cell) : Prop :=
    (c.i % 2 = 0 ∧ c.m = 2 ∧ c.q % 2 = 1 ∧ c.q = c.i / 2) ∨
    (c.i % 2 = 1 ∧ c.m = 0 ∧ JC k h c.q c.r ∧ c.i / 2 ≤ c.q) ∨
    (c.i % 2 = 1 ∧ c.m = 1 ∧ c.i / 2 < c.q + c.q % 2) ∨
    (c.i % 2 = 1 ∧ c.m = 2 ∧ c.i / 2 < c.q) ∨
    (c.i % 2 = 1 ∧ c.m = 3 ∧ c.i / 2 + 1 < c.q + c.q % 2) ∨
    (c.i % 2 = 0 ∧ c.m = 0 ∧ ¬JC k h c.q c.r ∧ c.q % 2 = 1 ∧ c.q < c.i / 2) ∨
    (c.i % 2 = 0 ∧ c.m = pulseEven neg ∧ EP k h d (c.i / 2) c.q c.r) ∨
    (c.i % 2 = 1 ∧ c.m = pulseOdd neg ∧ EP k h d (c.i / 2) c.q c.r)

/-- The conditions of the eight theorems above (in the bit form of `eq:profile`). -/
def HighClass (neg : Bool) (k h d : Nat) (c : Cell) : Prop :=
    (c.i % 2 = 0 ∧ c.m = 2 ∧ wbit (c.i / 2) c.q - zbit (c.i / 2) c.q = 1) ∨
    (c.i % 2 = 1 ∧ c.m = 0 ∧ Jbit k h c.q c.r = 0 ∧ c.i / 2 ≤ c.q) ∨
    (c.i % 2 = 1 ∧ c.m = 1 ∧ 1 - zbit (c.i / 2) c.q - ubit (c.i / 2) c.q = 1) ∨
    (c.i % 2 = 1 ∧ c.m = 2 ∧ 1 - wbit (c.i / 2) c.q - ubit (c.i / 2) c.q = 1) ∨
    (c.i % 2 = 1 ∧ c.m = 3 ∧ 1 - wbit (c.i / 2) c.q - nbit (c.i / 2) c.q = 1) ∨
    (c.i % 2 = 0 ∧ c.m = 0 ∧ Jbit k h c.q c.r * zbit (c.i / 2) c.q = 1) ∨
    (c.i % 2 = 0 ∧ c.m = pulseEven neg ∧ Ebit k h d (c.i / 2) c.q c.r = 1) ∨
    (c.i % 2 = 1 ∧ c.m = pulseOdd neg ∧ Ebit k h d (c.i / 2) c.q c.r = 1)

set_option maxHeartbeats 400000 in
theorem high_exhaust_true_0 (hn : neg = true) (hp : c.i % 2 = 0) (hcl : 2 ≤ phi neg k h d c) :
    HighClassA neg k h d c := by
  unfold HighClassA
  cellcasesE

set_option maxHeartbeats 400000 in
theorem high_exhaust_true_1 (hn : neg = true) (hp : c.i % 2 = 1) (hcl : 2 ≤ phi neg k h d c) :
    HighClassA neg k h d c := by
  unfold HighClassA
  cellcasesE

set_option maxHeartbeats 400000 in
theorem high_exhaust_false_0 (hn : neg = false) (hp : c.i % 2 = 0) (hcl : 2 ≤ phi neg k h d c) :
    HighClassA neg k h d c := by
  unfold HighClassA
  cellcasesE

set_option maxHeartbeats 400000 in
theorem high_exhaust_false_1 (hn : neg = false) (hp : c.i % 2 = 1) (hcl : 2 ≤ phi neg k h d c) :
    HighClassA neg k h d c := by
  unfold HighClassA
  cellcasesE

/-- The cases exhaust `eq:profile` at values `≥ 2`. -/
theorem high_exhaust_A (hcl : 2 ≤ phi neg k h d c) : HighClassA neg k h d c := by
  rcases Bool.eq_false_or_eq_true neg with hn | hn <;>
  rcases Nat.mod_two_eq_zero_or_one c.i with hp | hp
  · exact high_exhaust_true_0 H c hc hi hn hp hcl
  · exact high_exhaust_true_1 H c hc hi hn hp hcl
  · exact high_exhaust_false_0 H c hc hi hn hp hcl
  · exact high_exhaust_false_1 H c hc hi hn hp hcl

end

end WS2Full.Hand
