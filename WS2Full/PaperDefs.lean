module

public import WS2Full.Unified

@[expose] public section

namespace WS2Full.Paper
/-- The unified formula uN applies only in the nonpure case. -/
def onset (a p : Nat) : Nat := if uD a p = 0 ∨ uE a p = 0 then 0 else uN a p
def largest (a p : Nat) : Nat := 2*p-a
def Valid (a p : Nat) : Prop := 1 ≤ a ∧ 2*a < p
def Candidate (a p t : Nat) : Prop :=
  t = gcdList ((pairSums a p).filter fun u => decide (t ∣ u))
end WS2Full.Paper
