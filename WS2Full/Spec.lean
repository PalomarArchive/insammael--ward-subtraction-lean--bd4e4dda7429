module

public import Std

@[expose] public section

/-!
# Statement surface: the full classification of `S(a,p) = {a, a+p, 2p-a}`

Manuscript: `WS2R_FULL_CLASSIFICATION_DRAFT_v0.1` (Theorems 1.1, 1.2, Proposition 1.3,
Corollaries 1.4, 1.5, 1.6).  This file contains only definitions and the `Prop`-valued
statements; `Challenge.lean` is this file followed by `sorry` placeholders, and the
proofs live in `WS2Full/Main.lean`.

Conventions: every sequence is indexed from `0` (heap size `n ∈ ℕ`), words are
zero-indexed lists, and `x^k` is `rep x k`.
-/

namespace WS2Full

/-! ## Words -/

abbrev Word := List Nat

/-- `x^k`: `k` copies of the letter `x` (`x^0` is the empty word). -/
def rep (x k : Nat) : Word := List.replicate k x

/-- `w^k`: the concatenation of `k` copies of the word `w`. -/
def wordPow (w : Word) (k : Nat) : Word := (List.replicate k w).flatten

/-- The `n`-th letter of `w` (zero-indexed; `0` past the end, never used below). -/
def wordGet (w : Word) (n : Nat) : Nat := w[n]?.getD 0

/-- The zero-indexed infinite word `A B^∞`. -/
def prefixPeriodic (A B : Word) (n : Nat) : Nat :=
  if n < A.length then wordGet A n else wordGet B ((n - A.length) % B.length)

/-! ## mex -/

def shiftDown (xs : List Nat) : List Nat :=
  (xs.filter fun x => x != 0).map fun x => x - 1

theorem mem_shiftDown_iff (xs : List Nat) (k : Nat) :
    k ∈ shiftDown xs ↔ k + 1 ∈ xs :=
  Iff.intro
    (fun hm => Exists.elim (List.mem_map.mp hm) (fun x hx =>
      let hx' := List.mem_filter.mp hx.1
      let he : x = k + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
        (bne_iff_ne.mp hx'.2))).symm.trans (congrArg (· + 1) hx.2)
      he ▸ hx'.1))
    (fun hk => List.mem_map.mpr ⟨k + 1,
      List.mem_filter.mpr ⟨hk, bne_iff_ne.mpr (Nat.succ_ne_zero k)⟩,
      Nat.add_sub_cancel k 1⟩)

theorem shiftDown_length_lt (xs : List Nat) (h0 : 0 ∈ xs) :
    (shiftDown xs).length < xs.length :=
  (List.length_map (· - 1)).symm ▸
    List.length_filter_lt_length_iff_exists.mpr
      ⟨0, h0, fun h => Bool.false_ne_true ((bne_self_eq_false (0 : Nat)).symm.trans h)⟩

structure MexResult (xs : List Nat) where
  value : Nat
  not_mem : value ∉ xs
  below_mem : ∀ k, k < value → k ∈ xs

def mexResult (xs : List Nat) : MexResult xs :=
  if h0 : 0 ∈ xs then
    let r := mexResult (shiftDown xs)
    { value := r.value + 1
      not_mem := by
        intro hmem
        exact r.not_mem ((mem_shiftDown_iff xs r.value).mpr hmem)
      below_mem := by
        intro k hk
        cases k with
        | zero => exact h0
        | succ k =>
            have hlt : k < r.value := Nat.lt_of_succ_lt_succ hk
            exact (mem_shiftDown_iff xs k).mp (r.below_mem k hlt) }
  else
    { value := 0
      not_mem := h0
      below_mem := fun k hk => (Nat.not_lt_zero k hk).elim }
termination_by xs.length
decreasing_by exact shiftDown_length_lt xs h0

/-- `mex X = min (ℕ \ X)`: the least natural number absent from the list. -/
def mex (xs : List Nat) : Nat := (mexResult xs).value

/-! ## Sprague–Grundy sequences of subtraction games -/

/--
The Sprague–Grundy sequence `g_S` of the one-heap subtraction game with move list `S`
(manuscript eq. (1)): `g_S(n) = mex { g_S(n-s) : s ∈ S, s ≤ n }`.  Moves are positive in
every use below; a zero entry would never be a legal move here.
-/
def grundy (S : List Nat) (n : Nat) : Nat :=
  mex (S.filterMap fun s => if _h : 0 < s ∧ s ≤ n then some (grundy S (n - s)) else none)
termination_by n
decreasing_by exact Nat.sub_lt (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

/-- `S(a,p) = {a, W, c}` with `W = a+p`, `c = 2p-a` (manuscript eq. (2)). -/
def S (a p : Nat) : List Nat := [a, a + p, 2 * p - a]

/-- The two-move game `T_p = {a, p-a}`. -/
def Tp (a p : Nat) : List Nat := [a, p - a]

/-! ## Periods and preperiods (manuscript §1 after Theorem 1.2, and §2.1) -/

/-- `t ≥ 1` is a period of `x` from `N` on: `x(n+t) = x(n)` for all `n ≥ N`. -/
def PeriodicFrom (x : Nat → Nat) (N t : Nat) : Prop :=
  0 < t ∧ ∀ n, N ≤ n → x (n + t) = x n

/-- `N` is the least `M ≥ 0` for which *some* positive `t` is a period from `M` on. -/
def IsLeastPreperiod (x : Nat → Nat) (N : Nat) : Prop :=
  (∃ t, PeriodicFrom x N t) ∧ ∀ M t, PeriodicFrom x M t → N ≤ M

/-- `P` is the least positive `t` that is a period of `x` for all sufficiently large `n`. -/
def IsLeastEventualPeriod (x : Nat → Nat) (P : Nat) : Prop :=
  (∃ N, PeriodicFrom x N P) ∧ ∀ t N, PeriodicFrom x N t → P ≤ t

/-! ## Regimes -/

/-- `|p - 3a|` as a natural number. -/
def dist3 (a p : Nat) : Nat := Int.natAbs ((p : Int) - 3 * (a : Int))

/-- Out-of-band condition (manuscript eq. (4)): `2|p-3a| ≥ a`. -/
def OutBandCond (a p : Nat) : Prop := a ≤ 2 * dist3 a p

/-- Interior band: `0 < 2|p-3a| < a`. -/
def InBandCond (a p : Nat) : Prop := 0 < dist3 a p ∧ 2 * dist3 a p < a

/-! ## Theorem 1.1 (out-of-band classification) -/

/-- `K = 0^a 1^a`. -/
def kWord (a : Nat) : Word := rep 0 a ++ rep 1 a

/-- `J = 0^s 2^(a-s) 1^s`. -/
def jWord (a s : Nat) : Word := rep 0 s ++ rep 2 (a - s) ++ rep 1 s

/-- The prefix `A` (eqs. (5) for `r < a`, (7) for `a ≤ r < 2a` with `s = r - a`). -/
def outA (a m r : Nat) : Word :=
  if r < a then
    wordPow (kWord a) (m + 1) ++ rep 2 r ++ wordPow (kWord a) (m - 1) ++ rep 2 r ++
      rep 0 (a - r) ++ rep 3 r
  else
    wordPow (kWord a) (m + 1) ++ jWord a (r - a) ++ wordPow (kWord a) (m - 1) ++
      jWord a (r - a) ++ rep 3 (a - (r - a))

/-- The period word `B` (eqs. (6) for `r < a`, (8) for `a ≤ r < 2a`). -/
def outB (a m r : Nat) : Word :=
  if r < a then
    rep 1 (a - r) ++ rep 2 r ++ wordPow (kWord a) (m - 1) ++ rep 0 a ++ rep 1 r
  else
    jWord a (r - a) ++ wordPow (kWord a) m

/-- Hypotheses of Theorem 1.1. -/
def OutbandHyp (a p : Nat) : Prop :=
  1 ≤ a ∧ 2 * a < p ∧ Nat.gcd a p = 1 ∧ OutBandCond a p

/-- Conclusions of Theorem 1.1, with `p = 2am + r`, `0 ≤ r < 2a`, `N = 2p + min(a, 2a-r)`. -/
def OutbandConclusion (a p : Nat) : Prop :=
  let m := p / (2 * a)
  let r := p % (2 * a)
  let N := 2 * p + min a (2 * a - r)
  let g := grundy (S a p)
  (∀ n, g n = prefixPeriodic (outA a m r) (outB a m r) n) ∧
  (outA a m r).length = N ∧
  (outB a m r).length = p ∧
  (∀ n, N ≤ n → g n = grundy (Tp a p) (n - 2 * a)) ∧
  (0 < r → IsLeastEventualPeriod g p ∧ IsLeastPreperiod g N) ∧
  (r = 0 → a = 1 ∧ p % 2 = 0 ∧ (∀ n, g n = n % 2) ∧
    IsLeastEventualPeriod g 2 ∧ IsLeastPreperiod g 0)

/-- Theorem 1.1. -/
def OutbandStatement : Prop :=
  ∀ a p, OutbandHyp a p → OutbandConclusion a p

/-! ## Theorem 1.2 (interior-band classification) -/

/-- `k = ⌊(a-1)/d⌋` (eq. (11)). -/
def inK (a d : Nat) : Nat := (a - 1) / d

/-- `h = a - kd`, the positive remainder `1 ≤ h ≤ d` (eq. (11)). -/
def inH (a d : Nat) : Nat := a - inK a d * d

/-- `δ = h` for odd `k`, `δ = d - h` for even `k`. -/
def inDelta (a d : Nat) : Nat := if inK a d % 2 = 1 then inH a d else d - inH a d

/-- `N_- = (2k-1)(4a-d) + 2a + h` (eq. (12), first form). -/
def inNminus (a d : Nat) : Nat := (2 * inK a d - 1) * (4 * a - d) + 2 * a + inH a d

/-- `N_+ = (2k-1)(4a+d) + 3a` (eq. (13), first form). -/
def inNplus (a d : Nat) : Nat := (2 * inK a d - 1) * (4 * a + d) + 3 * a

/-- Hypotheses of Theorem 1.2 (eq. (10)). -/
def InbandHyp (a d : Nat) : Prop := 0 < d ∧ 2 * d < a ∧ Nat.gcd a d = 1

/-- The parameter facts asserted in Theorem 1.2: `k ≥ 2`, `k = ⌈a/d⌉ - 1`, `1 ≤ h ≤ d`,
and the second forms of eqs. (12)–(13). -/
def InbandParameterFacts (a d : Nat) : Prop :=
  2 ≤ inK a d ∧ inK a d = (a + d - 1) / d - 1 ∧ 1 ≤ inH a d ∧ inH a d ≤ d ∧
  a = inK a d * d + inH a d ∧
  inNminus a d = 4 * inK a d * (2 * a - d) + d - inH a d ∧
  inNplus a d = inK a d * (8 * a + d) - d - inH a d

/-- Conclusions of Theorem 1.2 for one sign: `p` is `3a - d` or `3a + d`, `N` is `N_∓`. -/
def InbandConclusion (a d p N : Nat) : Prop :=
  let g := grundy (S a p)
  IsLeastPreperiod g N ∧
  IsLeastEventualPeriod g (if 0 < inDelta a d then p else 2) ∧
  (inDelta a d = 0 →
    d = 1 ∧ inH a d = 1 ∧ a = inK a d + 1 ∧ a % 2 = 1 ∧ ∀ n, N ≤ n → g n = n % 2)

/-- Theorem 1.2: parameter facts, and the conclusions for `ε = -1` and `ε = +1`. -/
def InbandStatement : Prop :=
  ∀ a d, InbandHyp a d →
    InbandParameterFacts a d ∧
    InbandConclusion a d (3 * a - d) (inNminus a d) ∧
    InbandConclusion a d (3 * a + d) (inNplus a d)

/-- The reparametrization stated before Theorem 1.2: for coprime `(a,p)`, the interior band
is exactly `p = 3a ± d` with `0 < 2d < a`, `gcd(a,d) = 1`. -/
def InbandReparamStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p → Nat.gcd a p = 1 →
    (InBandCond a p ↔ ∃ d, InbandHyp a d ∧ (p = 3 * a - d ∨ p = 3 * a + d))

/-! ## Proposition 1.3 (unique primitive additive point) -/

def TrichotomyStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p → Nat.gcd a p = 1 →
    (OutBandCond a p ∨ InBandCond a p ∨ (a = 1 ∧ p = 3)) ∧
    ¬ (OutBandCond a p ∧ InBandCond a p) ∧
    ¬ (OutBandCond a p ∧ (a = 1 ∧ p = 3)) ∧
    ¬ (InBandCond a p ∧ (a = 1 ∧ p = 3))

def AdditivePointStatement : Prop :=
  S 1 3 = [1, 4, 5] ∧
  (∀ n, grundy (S 1 3) n = prefixPeriodic [] [0, 1, 0, 1, 2, 3, 2, 3] n) ∧
  IsLeastEventualPeriod (grundy (S 1 3)) 8 ∧
  IsLeastPreperiod (grundy (S 1 3)) 0

/-! ## Corollary 1.4 (divisor scaling) -/

def ScalingStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p →
    let e := Nat.gcd a p
    let g0 := grundy (S (a / e) (p / e))
    (∀ n, grundy (S a p) n = g0 (n / e)) ∧
    (∀ N0, IsLeastPreperiod g0 N0 → IsLeastPreperiod (grundy (S a p)) (e * N0)) ∧
    (∀ P0, IsLeastEventualPeriod g0 P0 → IsLeastEventualPeriod (grundy (S a p)) (e * P0))

/-! ## Corollary 1.5 (the `d = 1` slices `p = 3a ± 1`; the limit `8/25` is not formalized) -/

def D1SlicesStatement : Prop :=
  ∀ a, 3 ≤ a →
    let gm := grundy (S a (3 * a - 1))
    let gp := grundy (S a (3 * a + 1))
    4 * (a - 1) * (2 * a - 1) = 8 * a * a - 12 * a + 4 ∧
    IsLeastPreperiod gm (4 * (a - 1) * (2 * a - 1)) ∧
    IsLeastPreperiod gp (8 * a * a - 7 * a - 3) ∧
    (a % 2 = 0 → IsLeastEventualPeriod gm (3 * a - 1) ∧ IsLeastEventualPeriod gp (3 * a + 1)) ∧
    (a % 2 = 1 →
      IsLeastEventualPeriod gm 2 ∧ IsLeastEventualPeriod gp 2 ∧
      (∀ n, 8 * a * a - 12 * a + 4 ≤ n → gm n = n % 2) ∧
      (∀ n, 8 * a * a - 7 * a - 3 ≤ n → gp n = n % 2))

/-! ## Corollary 1.6 (Ward's Conjecture 1, Case II) -/

/-- The three pair sums `s_i + s_j` (`i < j`) of `S(a,p)`. -/
def pairSums (a p : Nat) : List Nat := [a + (a + p), a + (2 * p - a), (a + p) + (2 * p - a)]

/-- The gcd of a finite list (`0` for the empty list). -/
def gcdList (xs : List Nat) : Nat := xs.foldr Nat.gcd 0

def WardCaseIIStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p → p ≠ 3 * a →
    (∃ P, IsLeastEventualPeriod (grundy (S a p)) P) ∧
    ∀ P, IsLeastEventualPeriod (grundy (S a p)) P →
      P = gcdList ((pairSums a p).filter fun u => decide (P ∣ u))

end WS2Full
