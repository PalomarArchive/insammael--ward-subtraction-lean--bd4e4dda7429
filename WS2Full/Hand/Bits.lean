module

public import WS2Full.Hand.CellAuto

@[expose] public section

/-!
# U2g: the four bits and their identities (v0.5 §4, eqs. `eq:bits`, `eq:partitions`, `eq:returns`,
`eq:shift`)

The bits are `Nat` indicators in `{0,1}`; the profile `phiMs` is eq. `eq:profile` verbatim (products
of bits, truncated subtraction where the manuscript's value is a nonnegative integer); the theorem
`phi_eq_phiMs` identifies it with the profile `phi` of `ProfileDefs` (the version used in the
mex checks, in which every product has been written as an `if` on an atomic condition).
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-- `z = b [q < j]`, `b = q mod 2`. -/
def zbit (j q : Nat) : Nat := if q % 2 = 1 ∧ q < j then 1 else 0
/-- `w = b [q ≤ j]`. -/
def wbit (j q : Nat) : Nat := if q % 2 = 1 ∧ q ≤ j then 1 else 0
/-- `u = (1-b) [q ≤ j]`. -/
def ubit (j q : Nat) : Nat := if q % 2 = 0 ∧ q ≤ j then 1 else 0
/-- `ν = (1-b) [q ≤ j+1]`. -/
def nbit (j q : Nat) : Nat := if q % 2 = 0 ∧ q ≤ j + 1 then 1 else 0
/-- `J = [v ≥ T]`. -/
def Jbit (k h q r : Nat) : Nat := if JC k h q r then 0 else 1
/-- `E = [q = 0] z_j(T + r)`. -/
def Ebit (k h d j q r : Nat) : Nat := if EP k h d j q r then 1 else 0
/-- `χ = (1-ε)/2`, `ρ = (1+ε)/2`. -/
def chiN (neg : Bool) : Nat := if neg then 1 else 0
def rhoN (neg : Bool) : Nat := if neg then 0 else 1

/-- Eq. `eq:profile` verbatim: `Φ_{2j+τ}` as the sum of the even and odd vectors and the head
correction `E (0, 2τχ, (2-3τ)χ, 2τρ, 2-3τ)ᵀ`; `Nat` subtraction is applied only where the
manuscript's integer value is nonnegative. -/
def phiMs (neg : Bool) (k h d : Nat) (c : Cell) : Nat :=
  let j := c.i / 2
  let q := c.q
  let r := c.r
  let J := Jbit k h q r
  let z := zbit j q
  let w := wbit j q
  let u := ubit j q
  let nu := nbit j q
  let E := Ebit k h d j q r
  let chi := chiN neg
  let rho := rhoN neg
  if c.i % 2 = 0 then
    (if c.m = 0 then (1 + J) * z
     else if c.m = 1 then 1 - z
     else if c.m = 2 then z + (3 - J) * (w - z) + 2 * chi * E
     else if c.m = 3 then 1 - w
     else if c.m = 4 then 2 * E
     else 0)
  else
    (if c.m = 0 then (1 - z) + (1 - J) * (if j ≤ q then 1 else 0)
     else if c.m = 1 then z + (3 - J) * (1 - z - u) + 2 * chi * E
     else if c.m = 2 then (u + (2 + J) * (1 - w - u)) - chi * E
     else if c.m = 3 then w + (3 - J) * (1 - w - nu) + 2 * rho * E
     else if c.m = 4 then 1 - E
     else 0)

/-- Eq. `eq:masks`: the zero indicator `Z`, row by row (components `0..4`). -/
def Zmask (neg : Bool) (k h d : Nat) (c : Cell) : Nat :=
  let j := c.i / 2
  let z := zbit j c.q
  let w := wbit j c.q
  let u := ubit j c.q
  let nu := nbit j c.q
  let E := Ebit k h d j c.q c.r
  let chi := chiN neg
  let rho := rhoN neg
  if c.i % 2 = 0 then
    (if c.m = 0 then 1 - z
     else if c.m = 1 then z
     else if c.m = 2 then 1 - w - chi * E
     else if c.m = 3 then w
     else if c.m = 4 then 1 - E
     else 0)
  else
    (if c.m = 0 then z
     else if c.m = 1 then u - chi * E
     else if c.m = 2 then w + chi * E
     else if c.m = 3 then nu - rho * E
     else if c.m = 4 then E
     else 0)

/-- The zero indicator of the profile. -/
def Zind (neg : Bool) (k h d : Nat) (c : Cell) : Nat := if phi neg k h d c = 0 then 1 else 0

set_option hygiene false in
macro "bitauto" : tactic =>
  `(tactic| repeat' (first | omega | hsplit_goal | simp only [zbit, wbit, ubit, nbit, Jbit, Ebit, JC, EP,
    chiN, rhoN, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_false,
    and_true, false_or, or_false, not_true_eq_false, not_false_eq_true, ne_eq, Nat.reduceEqDiff]))

set_option hygiene false in
macro "cellsimpB" : tactic => `(tactic| simp only [zbit, wbit, ubit, nbit, Jbit, Ebit, chiN, rhoN, phiMs, Zmask])

set_option hygiene false in
/-- `cellcases0` extended by the bit definitions (for statements in manuscript form). -/
macro "cellcasesB" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi hr hq hqk hm hneg ⊢
    have hmm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases neg <;> rcases hmm with rfl | rfl | rfl | rfl | rfl <;> rcases hpar with hp | hp <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try cellsimpB) <;> (try cellsimp) <;> cellauto0))

set_option hygiene false in
/-- As `cellcasesB` with sign and row parity fixed by `hn`, `hp` (smaller declarations). -/
macro "cellcasesB2" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi hr hq hqk hm hneg hp ⊢
    subst hn
    have hmm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hmm with rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try cellsimpB) <;> (try cellsimp) <;> cellauto0))

/-- The component of the even pulse, `m = 3 + ε`. -/
def pulseEven (neg : Bool) : Nat := if neg then 2 else 4
/-- The component of the odd pulse, `m = 2 + ε`. -/
def pulseOdd (neg : Bool) : Nat := if neg then 1 else 3

set_option hygiene false in
macro "cellautoK" : tactic =>
  `(tactic| repeat' (first | omega | hsplit_at hcl | hsplit_goal | cellsimp | cellsimpB | simp only [JC, EP] at *))

set_option hygiene false in
/-- As `cellcases0` for statements with a class hypothesis `hcl` (bits unfolded in `hcl` too). -/
macro "cellcasesK" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi hr hq hqk hm hneg hcl ⊢
    have hmm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases neg <;> rcases hmm with rfl | rfl | rfl | rfl | rfl <;> rcases hpar with hp | hp <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try simp only [zbit, wbit, ubit, nbit, Jbit, Ebit, chiN, rhoN, JC, EP] at hcl ⊢) <;>
    (try cellsimp) <;> cellautoK))

set_option hygiene false in
/-- As `cellcasesK`, but the class hypothesis `hcl : par ∧ m = _ ∧ rest` fixes the row parity and the
component, so only the sign is split (the component may be `pulseEven/pulseOdd neg`). -/
macro "cellcasesK2" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi hr hq hqk hm hneg hcl ⊢
    obtain ⟨hp, hmM, hcl⟩ := hcl
    cases neg <;>
    (try simp only [pulseEven, pulseOdd, Bool.false_eq_true, ↓reduceIte] at hmM) <;>
    subst hmM <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try simp only [zbit, wbit, ubit, nbit, Jbit, Ebit, chiN, rhoN, JC, EP] at hcl ⊢) <;>
    (try cellsimp) <;> cellautoK))

set_option hygiene false in
/-- `cellcasesK2` with the sign fixed by `hn : neg = _` (one heartbeat budget per sign). -/
macro "cellcasesK3" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi hr hq hqk hm hneg hcl ⊢
    obtain ⟨hp, hmM, hcl⟩ := hcl
    subst hn
    (try simp only [pulseEven, pulseOdd, Bool.false_eq_true, ↓reduceIte] at hmM)
    subst hmM
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg)
    (try simp only [zbit, wbit, ubit, nbit, Jbit, Ebit, chiN, rhoN, JC, EP] at hcl ⊢)
    (try cellsimp)
    cellautoK))

/-- The bits as `omega` atoms: each is `0` or `1`, and equals `1` exactly under its condition. -/
theorem bit_facts (k h d i q r : Nat) :
    (zbit (i / 2) q = 1 ↔ (q % 2 = 1 ∧ q < i / 2)) ∧ zbit (i / 2) q ≤ 1 ∧
    (wbit (i / 2) q = 1 ↔ (q % 2 = 1 ∧ q ≤ i / 2)) ∧ wbit (i / 2) q ≤ 1 ∧
    (ubit (i / 2) q = 1 ↔ (q % 2 = 0 ∧ q ≤ i / 2)) ∧ ubit (i / 2) q ≤ 1 ∧
    (nbit (i / 2) q = 1 ↔ (q % 2 = 0 ∧ q ≤ i / 2 + 1)) ∧ nbit (i / 2) q ≤ 1 ∧
    (Jbit k h q r = 1 ↔ ¬(q + 1 < k ∨ (q + 1 = k ∧ r < h))) ∧ Jbit k h q r ≤ 1 ∧
    (Ebit k h d (i / 2) q r = 1 ↔ (q = 0 ∧ ((h + r < d ∧ (k - 1) % 2 = 1 ∧ k - 1 < i / 2) ∨
        (¬h + r < d ∧ k % 2 = 1 ∧ k < i / 2)))) ∧ Ebit k h d (i / 2) q r ≤ 1 ∧
    (Jbit k h q r * zbit (i / 2) q = 1 ↔ (Jbit k h q r = 1 ∧ zbit (i / 2) q = 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (unfold zbit; repeat' (first | omega | hsplit_goal))
  | (unfold wbit; repeat' (first | omega | hsplit_goal))
  | (unfold ubit; repeat' (first | omega | hsplit_goal))
  | (unfold nbit; repeat' (first | omega | hsplit_goal))
  | (unfold Jbit JC; repeat' (first | omega | hsplit_goal))
  | (unfold Ebit EP; repeat' (first | omega | hsplit_goal))
  | (unfold Jbit zbit JC; repeat' (first | omega | hsplit_goal))

set_option hygiene false in
macro "cellautoE" : tactic =>
  `(tactic| repeat' (first | omega | hsplit_at hcl | simp only [JC, EP] at hcl))

set_option hygiene false in
/-- For `hcl : 2 ≤ phi c`, sign fixed by `hn`, row parity by `hp`; the goal is a statement in atomic
conditions (no bits), `phi` is unfolded and split. -/
macro "cellcasesE" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi hr hq hqk hm hneg hp hcl ⊢
    subst hn
    have hmm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hmm with rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try simp only [pulseEven, pulseOdd, JC, EP, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Nat.reduceEqDiff, true_and, false_and, and_false, and_true, false_or, or_false]) <;>
    (try simp only [phi, phiEven, phiOdd, JC, EP, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Nat.reduceEqDiff, true_and, false_and, and_false, and_true, not_true_eq_false,
      not_false_eq_true, if_false, ne_eq, false_or, or_false] at hcl) <;>
    cellautoE))

/-- `eq:partitions`. -/
theorem partitions (j q : Nat) :
    zbit j q ≤ wbit j q ∧ zbit j q * ubit j q = 0 ∧ wbit j q * ubit j q = 0 ∧
    wbit j q * nbit j q = 0 ∧ wbit j q + ubit j q = (if q ≤ j then 1 else 0) ∧
    wbit j q - zbit j q = (if j % 2 = 1 ∧ q = j then 1 else 0) ∧
    1 - zbit j q - ubit j q = (if j < q + q % 2 then 1 else 0) ∧
    1 - wbit j q - ubit j q = (if j < q then 1 else 0) ∧
    1 - wbit j q - nbit j q = (if j + 1 < q + q % 2 then 1 else 0) := by
  bitauto

/-- `eq:returns`: the two returns `Jz = 1` and `E = 1` occur only in the last pair `j = k`
(`jd < a` is `j ≤ k`), with `k` even. -/
theorem returns (k h d j q r : Nat) (hk : 1 ≤ k) (hjk : j ≤ k) :
    (Jbit k h q r * zbit j q = 1 → j = k ∧ k % 2 = 0 ∧ 2 ≤ k ∧ q + 1 = k ∧ h ≤ r) ∧
    (Ebit k h d j q r = 1 → q = 0 ∧ j = k ∧ k % 2 = 0 ∧ 2 ≤ k ∧ h + r < d) := by
  constructor
  · unfold Jbit zbit JC
    bitauto
  · unfold Ebit EP
    bitauto

/-- `eq:shift` (for `q ≥ 1`): lowering `v` by `d` reverses the block parity. -/
theorem shift_bits (j q : Nat) (hq : 1 ≤ q) :
    zbit j (q - 1) = ubit j q ∧ wbit j (q - 1) = nbit j q ∧
    (1 ≤ j → ubit (j - 1) (q - 1) = wbit j q) := by
  bitauto

end WS2Full.Hand
