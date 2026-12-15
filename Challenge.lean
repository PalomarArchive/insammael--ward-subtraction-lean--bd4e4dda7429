module
public import Std

/-!
Exact periods and preperiods for the subtraction games {a, a+p, 2p−a}.

The game starts at the empty heap. Sprague–Grundy values use only legal
subtractions. A least preperiod is minimized over all positive eventual
periods. The classification includes the purely periodic cases, block
scaling and the eventual position of the letters of value two.

The Challenge independently states the main classification and the
number-theoretic and asymptotic conclusions. The other three results
bundled by the Solution concern capture, its parity test, and the
explicit finite prefix.
-/

@[expose] public section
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

/-! ## Periods and preperiods -/

/-- `t ≥ 1` is a period of `x` from `N` on: `x(n+t) = x(n)` for all `n ≥ N`. -/
def PeriodicFrom (x : Nat → Nat) (N t : Nat) : Prop :=
  0 < t ∧ ∀ n, N ≤ n → x (n + t) = x n

/-- `N` is the least `M ≥ 0` for which *some* positive `t` is a period from `M` on. -/
def IsLeastPreperiod (x : Nat → Nat) (N : Nat) : Prop :=
  (∃ t, PeriodicFrom x N t) ∧ ∀ M t, PeriodicFrom x M t → N ≤ M

/-- `P` is the least positive `t` that is a period of `x` for all sufficiently large `n`. -/
def IsLeastEventualPeriod (x : Nat → Nat) (P : Nat) : Prop :=
  (∃ N, PeriodicFrom x N P) ∧ ∀ t N, PeriodicFrom x N t → P ≤ t

/-! ## The word `K = 0^a 1^a` -/

/-- `K = 0^a 1^a`. -/
def kWord (a : Nat) : Word := rep 0 a ++ rep 1 a

-- BEGIN MAIN DEFS
/-! ## Notation of Theorem 1.1 (manuscript, `introduction.tex`, eqs. (1.3)–(1.7))

All quantities are natural numbers.  Every natural-number subtraction in the definitions below is
either exact under the hypotheses of the theorem or is the truncated subtraction that equals the
manuscript's `x₊ = max(x,0)`; the justification is recorded line by line in
`STATEMENT_FIDELITY_KO.md` (section U8). -/

/-- `D = ⌊p/(2a)⌋`, so that `p = 2aD + r` (eq. (1.3)). -/
def mainD (a p : Nat) : Nat := p / (2 * a)

/-- `r = p mod 2a`, `0 ≤ r < 2a` (eq. (1.3)). -/
def mainR (a p : Nat) : Nat := p % (2 * a)

/-- `q = gcd(a,p)` (eq. (1.3)). -/
def mainQ (a p : Nat) : Nat := Nat.gcd a p

/-- `d = |p - 3a|` (eq. (1.3)). -/
def mainDist (a p : Nat) : Nat := Int.natAbs ((p : Int) - 3 * (a : Int))

/-- `ℓ = (a - r)₊` (eq. (1.3)); truncated subtraction is exactly `x₊`. -/
def mainEll (a p : Nat) : Nat := a - mainR a p

/-- `e = min(r, 2a - r)` (eq. (1.3)); `2a - r` is exact since `r < 2a`. -/
def mainE (a p : Nat) : Nat := min (mainR a p) (2 * a - mainR a p)

/-- `σ = [p < 3a]` (eq. (1.3)). -/
def mainSigma (a p : Nat) : Nat := if p < 3 * a then 1 else 0

/-- `κ = ⌈e/d⌉` (eq. (1.4)), for `d > 0`: `⌈e/d⌉ = (e + d - 1) / d`. -/
def mainKappa (a p : Nat) : Nat := (mainE a p + mainDist a p - 1) / mainDist a p

/-- `h = e - (κ - 1) d` (eq. (1.4)), `1 ≤ h ≤ d` when `de > 0`. -/
def mainH (a p : Nat) : Nat := mainE a p - (mainKappa a p - 1) * mainDist a p

/-- `δ = h` for odd `κ`, `d - h` for even `κ` (eq. (1.5)). -/
def mainDelta (a p : Nat) : Nat :=
  if mainKappa a p % 2 = 1 then mainH a p else mainDist a p - mainH a p

/-- `N₀ = 2p + ℓ + e` (eq. (1.6)). -/
def mainN0 (a p : Nat) : Nat := 2 * p + mainEll a p + mainE a p

/-- `W = a + p`. -/
def mainW (a p : Nat) : Nat := a + p

/-- `c = 2p - a`. -/
def mainC (a p : Nat) : Nat := 2 * p - a

/-- `N = N₀ + (κ - 1)(2W - σ d)` (eq. (1.6)). -/
def mainN (a p : Nat) : Nat :=
  mainN0 a p + (mainKappa a p - 1) * (2 * mainW a p - mainSigma a p * mainDist a p)

/-- `P_min = p` if `δ > 0`, `2q` if `δ = 0` (eq. (1.6)). -/
def mainPmin (a p : Nat) : Nat := if 0 < mainDelta a p then p else 2 * mainQ a p

/-- `ρ = a - h` (`κ` odd), `2a - σ d` (`κ` even) (eq. (1.7)). -/
def mainRho (a p : Nat) : Nat :=
  if mainKappa a p % 2 = 1 then a - mainH a p else 2 * a - mainSigma a p * mainDist a p

/-- `b_* = N + ρ` (eq. (1.7)). -/
def mainPhase (a p : Nat) : Nat := mainN a p + mainRho a p

/-- The period word `0^a 1^a 0^a 1^a 2^a 3^a 2^a 3^a` of the case `d = 0`. -/
def mainPureWord (a : Nat) : Word :=
  rep 0 a ++ rep 1 a ++ rep 0 a ++ rep 1 a ++ rep 2 a ++ rep 3 a ++ rep 2 a ++ rep 3 a
-- END MAIN DEFS

-- BEGIN MAIN THEOREM
/-- **Theorem 1.1** (manuscript, `thm:main`): least period and preperiod, and the tail.
Sprague–Grundy sequence `g = g_{S(a,p)}`, `a ≥ 1`, `p > 2a`.
* `de > 0`: the least preperiod of `g` is `N`, its least eventual period is `P_min`; `g mod 2` has
  least preperiod `N - c` and the same positive eventual periods; for `δ = 0`,
  `g(n) = ⌊n/q⌋ mod 2` (`n ≥ N`); for `δ > 0`, the twos from `N` are exactly the residues
  `[b_*, b_* + δ)` modulo `p`, and the first-hit formula (1.8) holds
  (`τ(n) = min{t : (n - b_* - t a) mod p < δ}`, least nonnegative residues).
* `e = 0`: `g = (0^a 1^a)^∞`, least preperiod `0`, least period `2a`.
* `d = 0`: `g = (0^a 1^a 0^a 1^a 2^a 3^a 2^a 3^a)^∞`, least preperiod `0`, least period `8a`. -/
theorem ws2_main_theorem (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) :
    (0 < mainDist a p → 0 < mainE a p →
      IsLeastPreperiod (grundy (S a p)) (mainN a p) ∧
      IsLeastEventualPeriod (grundy (S a p)) (mainPmin a p) ∧
      IsLeastPreperiod (fun n => grundy (S a p) n % 2) (mainN a p - mainC a p) ∧
      (∀ t, (∃ N', PeriodicFrom (grundy (S a p)) N' t) ↔
        (∃ N', PeriodicFrom (fun n => grundy (S a p) n % 2) N' t)) ∧
      (mainDelta a p = 0 → ∀ n, mainN a p ≤ n →
        grundy (S a p) n = (n / mainQ a p) % 2) ∧
      (0 < mainDelta a p →
        (∀ n, mainN a p ≤ n → (grundy (S a p) n = 2 ↔
          ((n : Int) - (mainPhase a p : Int)) % (p : Int) < (mainDelta a p : Int))) ∧
        (∀ n, mainN a p ≤ n → ∃ τ : Nat,
          ((n : Int) - (mainPhase a p : Int) - (τ : Int) * (a : Int)) % (p : Int) <
            (mainDelta a p : Int) ∧
          (∀ t : Nat, t < τ → ¬ (((n : Int) - (mainPhase a p : Int) - (t : Int) * (a : Int)) %
            (p : Int) < (mainDelta a p : Int))) ∧
          grundy (S a p) n = (if τ = 0 then 2 else (τ - 1) % 2)))) ∧
    (mainE a p = 0 →
      (∀ n, grundy (S a p) n = prefixPeriodic [] (kWord a) n) ∧
      IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (2 * a)) ∧
    (mainDist a p = 0 →
      (∀ n, grundy (S a p) n = prefixPeriodic [] (mainPureWord a) n) ∧
      IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (8 * a)) := by
  sorry
-- END MAIN THEOREM

-- BEGIN ZERO DEFS
/-- `Z(n) = [g(n) = 0]`: the indicator of the positions of value zero, which decide the outcome
(manuscript v0.8, Corollary 5.3, `cor:outcome`). -/
def zeroInd (a p : Nat) (n : Nat) : Nat := if grundy (S a p) n = 0 then 1 else 0
-- END ZERO DEFS

-- BEGIN ZERO THEOREM
/-- **Corollary 5.3** (manuscript, `cor:outcome`): positions of value zero.
Sprague–Grundy sequence `g = g_{S(a,p)}`, `a ≥ 1`, `p > 2a`, `Z(n) = [g(n) = 0]`.
* `de > 0`: `Z` has least preperiod `N - a` and least eventual period `P_min`.
* `e = 0`: `Z` is purely periodic with least period `2a`.
* `d = 0`: `Z` is purely periodic with least period `8a`. -/
theorem ws2_zero_positions (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) :
    (0 < mainDist a p → 0 < mainE a p →
      IsLeastPreperiod (zeroInd a p) (mainN a p - a) ∧
      IsLeastEventualPeriod (zeroInd a p) (mainPmin a p)) ∧
    (mainE a p = 0 →
      IsLeastPreperiod (zeroInd a p) 0 ∧
      IsLeastEventualPeriod (zeroInd a p) (2 * a)) ∧
    (mainDist a p = 0 →
      IsLeastPreperiod (zeroInd a p) 0 ∧
      IsLeastEventualPeriod (zeroInd a p) (8 * a)) := by
  sorry
-- END ZERO THEOREM


def dist3 (a p : Nat) : Nat := Int.natAbs ((p : Int) - 3 * (a : Int))

def pairSums (a p : Nat) : List Nat := [a + (a + p), a + (2 * p - a), (a + p) + (2 * p - a)]

def gcdList (xs : List Nat) : Nat := xs.foldr Nat.gcd 0

def WardCaseIIStatement : Prop :=
  ∀ a p, 1 ≤ a → 2 * a < p → p ≠ 3 * a →
    (∃ P, IsLeastEventualPeriod (grundy (S a p)) P) ∧
    ∀ P, IsLeastEventualPeriod (grundy (S a p)) P →
      P = gcdList ((pairSums a p).filter fun u => decide (P ∣ u))

def uD (a p : Nat) : Nat := dist3 a p

def uR (a p : Nat) : Nat := p % (2 * a)

def uEll (a p : Nat) : Nat := a - uR a p

def uE (a p : Nat) : Nat := min (uR a p) (2 * a - uR a p)

def uSigma (a p : Nat) : Nat := if p < 3 * a then 1 else 0

def uKappa (a p : Nat) : Nat := (uE a p + uD a p - 1) / uD a p

def uN0 (a p : Nat) : Nat := 2 * p + uEll a p + uE a p

def uN (a p : Nat) : Nat :=
  uN0 a p + (uKappa a p - 1) * (2 * (a + p) - uSigma a p * uD a p)

namespace Paper

def onset (a p : Nat) : Nat := if uD a p = 0 ∨ uE a p = 0 then 0 else uN a p

def largest (a p : Nat) : Nat := 2*p-a

def Valid (a p : Nat) : Prop := 1 ≤ a ∧ 2*a < p

def Candidate (a p t : Nat) : Prop :=
  t = gcdList ((pairSums a p).filter fun u => decide (t ∣ u))

abbrev Seq := Nat → Rat

def Near (x y : Seq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ n ≥ M, x n < y n + ε ∧ y n < x n + ε

def Cauchy (x : Seq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ n ≥ M, ∀ m ≥ M, x n < x m + ε

def constQ (r : Rat) : Seq := fun _ => r

def Grows (f : Nat → Nat) : Prop := ∀ k, ∃ M, ∀ n ≥ M, k ≤ f n

def EventuallyEq (f : Nat → Nat) (j : Nat) : Prop := ∃ M, ∀ n ≥ M, f n = j

def level (j : Nat) : Rat := if j = 0 then 0 else 8 / (25 * (j : Rat))

def Escapes (d : Nat → Nat) : Prop :=
  ∀ k, ∃ M, ∀ n ≥ M, d n = 0 ∨ k ≤ d n

def ratio (a p : Nat) : Rat :=
  (onset a p : Rat) / ((largest a p : Rat) * largest a p)

def Estimate : Prop := ∀ a p : Nat, Valid a p → 0 < uD a p →
  25 * uD a p * onset a p ≤ 8 * (largest a p * largest a p) + 500 * uD a p * largest a p ∧
  8 * (largest a p * largest a p) ≤ 25 * uD a p * onset a p + 500 * uD a p * largest a p

def Path (a p : Nat → Nat) : Prop :=
  (∀ n, Valid (a n) (p n)) ∧ Grows (fun n => largest (a n) (p n))

def values (a p : Nat → Nat) : Seq := fun n => ratio (a n) (p n)

def distances (a p : Nat → Nat) : Nat → Nat := fun n => uD (a n) (p n)

def Attained (primitivePositive : Bool) (L : Seq) : Prop :=
  ∃ a p, Path a p ∧
    (primitivePositive = true → ∀ n, Nat.gcd (a n) (p n) = 1 ∧ 0 < onset (a n) (p n)) ∧
    Near (values a p) L

def Listed (L : Seq) : Prop :=
  Near L (constQ 0) ∨ ∃ j, 0 < j ∧ Near L (constQ (level j))

def SlicesAll : Prop :=
  ∀ a, 2 ≤ a →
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

def edgeP (plus : Bool) (n : Nat) : Nat :=
  if plus then 3 * (n+2) + 1 else 3 * (n+2) - 1

def NearestEven (e d δ : Nat) : Prop :=
  (∃ z : Int, ((e : Int) - 2*z*d).natAbs = δ) ∧
    ∀ z : Int, δ ≤ ((e : Int) - 2*z*d).natAbs

def Choice12 : Prop :=
  ∀ (p : Nat),
  p % 2 = 0 →
    (∀ (a : Nat),
        3 ≤ a →
          2 * a < p →
            a.gcd p = 1 →
              Candidate a p 2 ∧
                Candidate a p p ∧
                  0 < onset a p ∧
                    IsLeastPreperiod (grundy (S a p)) (onset a p) ∧
                      ∀ (t : Nat), IsLeastEventualPeriod (grundy (S a p)) t ↔ t = if dist3 a p = 1 then 2 else p) ∧
      ∀ (a b : Nat),
        3 ≤ a →
          2 * a < p →
            a.gcd p = 1 →
              3 ≤ b →
                2 * b < p →
                  b.gcd p = 1 →
                    IsLeastEventualPeriod (grundy (S a p)) 2 → IsLeastEventualPeriod (grundy (S b p)) 2 → a = b

def Limits55 : Prop :=
  (∀ a p, Valid a p →
    IsLeastPreperiod (grundy (S a p)) (onset a p) ∧
    25 * onset a p < 8 * (largest a p * largest a p)) ∧
  (∀ b : Rat, b < 8 / 25 → ∀ K : Nat,
    ∃ a p, Valid a p ∧ Nat.gcd a p = 1 ∧ 0 < onset a p ∧
      K ≤ largest a p ∧ b < ratio a p) ∧
  (∀ flag L, Cauchy L → (Attained flag L ↔ Listed L)) ∧
  (∀ a p, Path a p →
    (Near (values a p) (constQ 0) ↔ Escapes (distances a p)) ∧
    (∀ j, 0 < j → (Near (values a p) (constQ (level j)) ↔
      EventuallyEq (distances a p) j)))

def Distance11 : Prop :=
  ∀ a p, 0 < mainDist a p → 0 < mainE a p →
    1 ≤ mainH a p ∧ mainH a p ≤ mainDist a p ∧
    NearestEven (mainE a p) (mainDist a p) (mainDelta a p)

/-- The residual width lies between one and d. The terminal width is the distance from e to the even multiples of d. -/
theorem checked_distance : Distance11 := by sorry

/-- At a fixed even p, the two Ward gcd candidates 2 and p are both admissible for primitive games with a ≥ 3. Exactly the games with distance one have least period two. There is at most one such game at each p. -/
theorem checked_choice : Choice12 := by sorry

/-- For p = 3a ± 1 and a ≥ 2, the exact least preperiods are quadratic in a. The least period is two for odd a and p for even a. -/
theorem checked_slices : SlicesAll := by sorry

/-- Both distance-one slices have normalized preperiod tending to 8/25. -/
theorem checked_edge_limit : ∀ plus, Near (values (fun n => n + 2) (edgeP plus)) (constQ (8/25)) := by sorry

/-- The sharp strict bound is 8c²/25. The set of possible limits is zero and 8/(25j) for positive integers j, with the same set for primitive games of positive preperiod. For any given positive j the limit holds exactly when the distance is eventually j. Arbitrary rational Cauchy sequences represent real limits. -/
theorem checked_limits : Limits55 := by sorry

end Paper

/-- Ward’s pair-sum identity for the non-additive members of this family. -/
theorem checked_ward : WardCaseIIStatement := by sorry

end WS2Full
