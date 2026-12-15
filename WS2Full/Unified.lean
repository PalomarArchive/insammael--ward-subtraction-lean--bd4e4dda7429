module

public import WS2Full.Spec

@[expose] public section

/-!
# The unified statement (v0.5 Theorem 1.1 `thm:main`, coprime case)

A new `Spec`-level statement; `Spec.lean` is not changed.  For `a ≥ 1`, `p > 2a`, `gcd(a,p) = 1`:
`p = 2aD + r`, `d = |p - 3a|`, `ℓ = (a-r)₊`, `e = min(r, 2a-r)`, `σ = [p < 3a]`,
`κ = ⌈e/d⌉`, `h = e - (κ-1)d`, `δ = h` (κ odd) or `d - h` (κ even), `N₀ = 2p+ℓ+e`,
`N = N₀ + (κ-1)(2W - σ d)`, `W = a+p`, `c = 2p-a`; least period `p` if `δ>0`, `2q` if `δ = 0`
(`q = gcd(a,p) = 1` here).

The phase `b_* = N + ρ` of the run of twos and the first-hit word (eqs. `eq:phase`, `eq:first-hit`)
are the separate statement `UnifiedTailStatement` (U7, end of this file); the divisor-scaling reduction
for `q > 1` is the existing `ScalingStatement` (Corollary 1.4).
-/

namespace WS2Full

def uD (a p : Nat) : Nat := dist3 a p
def uR (a p : Nat) : Nat := p % (2 * a)
def uEll (a p : Nat) : Nat := a - uR a p
def uE (a p : Nat) : Nat := min (uR a p) (2 * a - uR a p)
def uSigma (a p : Nat) : Nat := if p < 3 * a then 1 else 0
def uKappa (a p : Nat) : Nat := (uE a p + uD a p - 1) / uD a p
def uH (a p : Nat) : Nat := uE a p - (uKappa a p - 1) * uD a p
def uDelta (a p : Nat) : Nat := if uKappa a p % 2 = 1 then uH a p else uD a p - uH a p
def uN0 (a p : Nat) : Nat := 2 * p + uEll a p + uE a p
def uN (a p : Nat) : Nat :=
  uN0 a p + (uKappa a p - 1) * (2 * (a + p) - uSigma a p * uD a p)
def uPer (a p : Nat) : Nat := if 0 < uDelta a p then p else 2 * Nat.gcd a p

/-- The one-period word `0 1 0 1 2 3 2 3` of the additive point, `a`-block expanded. -/
def u8 (k : Nat) : Nat := wordGet [0, 1, 0, 1, 2, 3, 2, 3] k

/-- Conclusion for `d > 0`, `e > 0`: the two minima, the parity sequence, the binary tail
(`δ = 0`), and, when `a ≤ 2d` (one scattering), the explicit prefix word `A B^∞`. -/
def UnifiedMainCop (a p : Nat) : Prop :=
  let g := grundy (S a p)
  IsLeastPreperiod g (uN a p) ∧
  IsLeastEventualPeriod g (uPer a p) ∧
  IsLeastPreperiod (fun n => g n % 2) (uN a p - (2 * p - a)) ∧
  (∀ t, (∃ N', PeriodicFrom g N' t) ↔ (∃ N', PeriodicFrom (fun n => g n % 2) N' t)) ∧
  (uDelta a p = 0 → ∀ n, uN a p ≤ n → g n = (n / Nat.gcd a p) % 2) ∧
  (a ≤ 2 * uD a p →
    (∀ n, g n = prefixPeriodic (outA a (p / (2 * a)) (p % (2 * a)))
        (outB a (p / (2 * a)) (p % (2 * a))) n) ∧
    (outA a (p / (2 * a)) (p % (2 * a))).length = uN a p ∧
    (outB a (p / (2 * a)) (p % (2 * a))).length = p ∧
    (∀ n, uN a p ≤ n → g n = grundy (Tp a p) (n - 2 * a)))

def UnifiedStatementCop : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p → Nat.gcd a p = 1 →
    (0 < uD a p → 0 < uE a p → UnifiedMainCop a p) ∧
    (uE a p = 0 →
      (∀ n, grundy (S a p) n = (n / a) % 2) ∧ IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (2 * a)) ∧
    (uD a p = 0 →
      (∀ n, grundy (S a p) n = u8 ((n / a) % 8)) ∧ IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (8 * a))


/-- The core clauses (no explicit words), for arbitrary `(a,p)`: `q = gcd a p`. -/
def UnifiedCore (a p : Nat) : Prop :=
  IsLeastPreperiod (grundy (S a p)) (uN a p) ∧
  IsLeastEventualPeriod (grundy (S a p)) (uPer a p) ∧
  IsLeastPreperiod (fun n => grundy (S a p) n % 2) (uN a p - (2 * p - a)) ∧
  (∀ t, (∃ N', PeriodicFrom (grundy (S a p)) N' t) ↔
    (∃ N', PeriodicFrom (fun n => grundy (S a p) n % 2) N' t)) ∧
  (uDelta a p = 0 → ∀ n, uN a p ≤ n → grundy (S a p) n = (n / Nat.gcd a p) % 2)

/-- The explicit prefix word of the single-scattering regime (`a ≤ 2d`, coprime case). -/
def UnifiedWords (a p : Nat) : Prop :=
  a ≤ 2 * uD a p →
    (∀ n, grundy (S a p) n = prefixPeriodic (outA a (p / (2 * a)) (p % (2 * a)))
        (outB a (p / (2 * a)) (p % (2 * a))) n) ∧
    (outA a (p / (2 * a)) (p % (2 * a))).length = uN a p ∧
    (outB a (p / (2 * a)) (p % (2 * a))).length = p ∧
    (∀ n, uN a p ≤ n → grundy (S a p) n = grundy (Tp a p) (n - 2 * a))

/-- `UnifiedMain`: for all `(a,p)` with `d, e > 0` the core clauses; the words only for `gcd = 1`. -/
def UnifiedMain (a p : Nat) : Prop :=
  UnifiedCore a p ∧ (Nat.gcd a p = 1 → UnifiedWords a p)

/-- **The unified statement** (v0.5 Theorem 1.1 `thm:main`), all `a ≥ 1`, `p > 2a`. -/
def UnifiedStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p →
    (0 < uD a p → 0 < uE a p → UnifiedMain a p) ∧
    (uE a p = 0 →
      (∀ n, grundy (S a p) n = (n / a) % 2) ∧ IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (2 * a)) ∧
    (uD a p = 0 →
      (∀ n, grundy (S a p) n = u8 ((n / a) % 8)) ∧ IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (8 * a))

/-! ## U7: the tail word (v0.5 Theorem 1.1, eqs. `eq:phase`, `eq:first-hit`) -/

/-- `ρ = a - h` (`κ` odd), `2a - σ d` (`κ` even) (eq. `eq:phase`). -/
def uRho (a p : Nat) : Nat :=
  if uKappa a p % 2 = 1 then a - uH a p else 2 * a - uSigma a p * uD a p

/-- The phase `b_* = N + ρ`. -/
def uPhase (a p : Nat) : Nat := uN a p + uRho a p

/-- Conclusion on the tail for `d, e > 0`: for `δ = 0` the binary word `⌊n/q⌋ mod 2`; for `δ > 0`
the twos from `N` are exactly the residues `[b_*, b_* + δ)` modulo `p`, and the whole tail is given by the
first-hit formula `τ(n) = min{t ∈ ℕ : (n - b_* - t a) mod p < δ}` (least nonnegative residues),
`g(n) = 2` if `τ = 0`, `(τ - 1) mod 2` if `τ > 0`; the minimum exists and `τ ≤ p/q - 1`. -/
def UnifiedTail (a p : Nat) : Prop :=
  (uDelta a p = 0 → ∀ n, uN a p ≤ n → grundy (S a p) n = (n / Nat.gcd a p) % 2) ∧
  (0 < uDelta a p →
    (∀ n, uN a p ≤ n → (grundy (S a p) n = 2 ↔
      ((n : Int) - (uPhase a p : Int)) % (p : Int) < (uDelta a p : Int))) ∧
    (∀ n, uN a p ≤ n → ∃ τ : Nat, τ < p / Nat.gcd a p ∧
      ((n : Int) - (uPhase a p : Int) - (τ : Int) * (a : Int)) % (p : Int) < (uDelta a p : Int) ∧
      (∀ t : Nat, t < τ →
        ¬ (((n : Int) - (uPhase a p : Int) - (t : Int) * (a : Int)) % (p : Int) < (uDelta a p : Int))) ∧
      grundy (S a p) n = (if τ = 0 then 2 else (τ - 1) % 2)))

/-- **The tail-word statement** (v0.5 Theorem 1.1, all `a ≥ 1`, `p > 2a`): `UnifiedTail` for `d, e > 0`;
`g = (0^a 1^a)^∞` for `e = 0`; `g = (0^a 1^a 0^a 1^a 2^a 3^a 2^a 3^a)^∞` for `d = 0`. -/
def UnifiedTailStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p →
    (0 < uD a p → 0 < uE a p → UnifiedTail a p) ∧
    (uE a p = 0 → ∀ n, grundy (S a p) n = (n / a) % 2) ∧
    (uD a p = 0 → ∀ n, grundy (S a p) n = u8 ((n / a) % 8))

end WS2Full
