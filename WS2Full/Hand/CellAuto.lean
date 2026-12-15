module

public import WS2Full.Hand.ProfileDefs
public import WS2Full.Hand.Tactic

@[expose] public section

/-!
# U2 automation: exhaustive case split on the atomic conditions of `phi`

`cellcases` (used on goals about a cell `⟨i, m, q, r⟩` with the standard hypotheses `H`, `hr`, `hq`,
`hqk`, `hm`, `hneg`, `hi`, `h0` — all names are looked up literally, hence `hygiene false`)
1. splits the sign and the components `m` and the parity of `i`,
2. unfolds `phi`, the source maps and the profile into nested `if`s on atomic linear conditions,
3. splits those `if`s one at a time on their own decidability instance, closing a branch by `omega`
   as soon as its conditions are contradictory (so the product of all branches is never formed).
No arithmetic is `decide`d; every branch is closed by `omega` or by the simp-normal form.
-/

namespace WS2Full.Hand

set_option hygiene false in
macro "cellsimp" : tactic => `(tactic| simp only [srcL, srcU, srcC, srcT, phi, phiEven, phiOdd,
  JC, EP, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Nat.reduceEqDiff, true_and, false_and,
  and_false, and_true, not_true_eq_false, not_false_eq_true, if_false, Option.map_some,
  Option.map_none, Option.some.injEq, reduceCtorEq, ne_eq, false_or, or_false])
set_option hygiene false in
macro "cellsimp_at" : tactic => `(tactic| simp only [srcL, srcU, srcC, srcT, phi, phiEven, phiOdd,
  JC, EP, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Nat.reduceEqDiff, true_and, false_and,
  and_false, and_true, not_true_eq_false, not_false_eq_true, if_false, Option.map_some,
  Option.map_none, Option.some.injEq, reduceCtorEq, ne_eq, false_or, or_false] at h0 ⊢)

set_option hygiene false in
macro "cellauto" : tactic =>
  `(tactic| repeat' (first | omega | hsplit_at h0 | hsplit_goal | cellsimp))

set_option hygiene false in
/-- Destructure the cell, case on sign / component / parity of the row, normalise Bool facts. -/
macro "cellcases" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi h0 hr hq hqk hm hneg ⊢
    have hmm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
    cases neg <;> rcases hmm with rfl | rfl | rfl | rfl | rfl <;> rcases hpar with hp | hp <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try cellsimp_at) <;> cellauto))

set_option hygiene false in
/-- As `cellcases`, but the sign and the row parity are fixed by `hn : neg = _` and `hp : c.i % 2 = _`
(smaller declarations: one `maxHeartbeats` budget per sign/parity). -/
macro "cellcases2" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi h0 hr hq hqk hm hneg hp ⊢
    subst hn
    have hmm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hmm with rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try cellsimp_at) <;> cellauto))

set_option hygiene false in
/-- As `cellcases2`, with the component fixed too: `hmM : c.m = _` (one declaration per component). -/
macro "cellcases3" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi h0 hr hq hqk hm hneg hp hmM ⊢
    subst hn
    subst hmM
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try cellsimp_at) <;> cellauto))

set_option hygiene false in
/-- As `cellcases3`, with a further hypothesis `hqq` about `c.q`. -/
macro "cellcases4" : tactic =>
  `(tactic| (
    obtain ⟨i, m, q, r⟩ := c
    obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
    obtain ⟨hk, h1, hd⟩ := H
    dsimp only at hi h0 hr hq hqk hm hneg hp hmM hqq ⊢
    subst hn
    subst hmM
    (try simp only [true_implies, false_implies, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and, and_false, and_true, false_or, or_false, Nat.reduceEqDiff, Nat.reduceLeDiff,
      Nat.le_refl, true_or, or_true, forall_const, implies_true] at hm hneg) <;>
    (try cellsimp_at) <;> cellauto))

set_option hygiene false in
macro "cellauto0" : tactic =>
  `(tactic| repeat' (first | omega | hsplit_goal | cellsimp))

set_option hygiene false in
/-- As `cellcases`, for statements without a hypothesis `h0` about the value of the cell. -/
macro "cellcases0" : tactic =>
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
    (try cellsimp) <;> cellauto0))

end WS2Full.Hand
