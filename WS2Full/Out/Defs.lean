module

public import WS2Full.Basic

@[expose] public section

/-!
# M3 definitions: the out-of-band regime (manuscript §3)

Throughout `a ≥ 1`, `p > 2a`, `m = p / (2a)`, `r = p % (2a)` (so `p = 2am + r`, `m ≥ 1`),
`W = a + p`, `c = 2p - a`, `β = p - a`.

Negative integer offsets of the manuscript are written with a multiple of `p` added,
e.g. `h(x - a)` is `hh a p (x + p - a)` and `h(x - 3a)` is `hh a p (x + 2p - 3a)`.
-/

namespace WS2Full
namespace Out

/-- `m = ⌊p / 2a⌋`. -/
def mOf (a p : Nat) : Nat := p / (2 * a)

/-- `r = p mod 2a`. -/
def rOf (a p : Nat) : Nat := p % (2 * a)

/-- The letter `Q_z` of the period word `Q` (eq. (17)) at `0 ≤ z < p = 2am + r`:
`Q = K^m 2^r` if `r < a`, and `Q = K^m J` with `J = 0^s 2^(a-s) 1^s`, `s = r - a`, if
`r ≥ a`. -/
def Qw (a m r z : Nat) : Nat :=
  if z < 2 * a * m then (z / a) % 2
  else if r < a then 2
  else if z - 2 * a * m < r - a then 0
  else if z - 2 * a * m < a then 2
  else 1

/-- The cyclic extension `Q_{z mod p}`. -/
def Qc (a p z : Nat) : Nat := Qw a (mOf a p) (rOf a p) (z % p)

/-- `h(n) = Q_{n - 2a}` (§3.2), written with `+ (p - 2a)` so that it is defined on `ℕ`. -/
def hh (a p n : Nat) : Nat := Qc a p (n + (p - 2 * a))

/-- `ℓ = max(a - r, 0)` (eq. (20)). -/
def ell (a p : Nat) : Nat := a - rOf a p

/-- `e = min(r, 2a - r)` (eq. (20)). -/
def ee (a p : Nat) : Nat := min (rOf a p) (2 * a - rOf a p)

/-- Membership in the initial defect interval `L = [ℓ, ℓ + e)`. -/
def inL (a p y : Nat) : Prop := ell a p ≤ y ∧ y < ell a p + ee a p

instance (a p y : Nat) : Decidable (inL a p y) := by unfold inL; infer_instance

/-- The candidate `F` of eq. (28): `0` on `L`, `1` on `a + L`, `2` on `c + L`,
`3` on `c + a + L = 2p + L`, and `h` elsewhere. -/
def Fout (a p n : Nat) : Nat :=
  if inL a p n then 0
  else if a ≤ n ∧ inL a p (n - a) then 1
  else if 2 * p - a ≤ n ∧ inL a p (n - (2 * p - a)) then 2
  else if 2 * p ≤ n ∧ inL a p (n - 2 * p) then 3
  else hh a p n

/-- `N = 2p + min(a, 2a - r)`. -/
def outN (a p : Nat) : Nat := 2 * p + min a (2 * a - rOf a p)

end Out
end WS2Full
