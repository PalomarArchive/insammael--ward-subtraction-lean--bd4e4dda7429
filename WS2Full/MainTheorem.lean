module

public import WS2Full.Hand.TailProof

@[expose] public section

/-!
# `ws2_main_theorem`: Theorem 1.1 (v0.6) as ONE theorem

Proof of the statement in `ChallengeMain.lean` (same name, same type; the notation block and the
statement are generated from the same text, `scripts/main_block.lean.txt`).  The proof combines
`WS2Full.Hand.unified_proof_hand` (minima, parity, `δ = 0` tail, `e = 0`, `d = 0`) and
`WS2Full.Hand.unified_tail_proof_hand` (phase and first-hit formula), and rewrites the two literal words
(`K = 0^a 1^a` and `0^a 1^a 0^a 1^a 2^a 3^a 2^a 3^a`) into the closed forms used there.
-/

namespace WS2Full

-- BEGIN MAIN DEFS
/-! ## Notation of Theorem 1.1 (manuscript v0.6, `introduction.tex`, eqs. (1.3)–(1.7))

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

/-! ## Helper lemmas: the literal words versus `⌊n/a⌋ mod 2` and `u8 (⌊n/a⌋ mod 8)` -/

theorem mt_wordGet_rep_append (x a : Nat) (w : Word) (m : Nat) :
    wordGet (rep x a ++ w) m = if m < a then x else wordGet w (m - a) := by
  unfold wordGet rep
  by_cases h : m < a
  · rw [if_pos h, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [if_neg h, List.getElem?_append_right (by simp; omega)]
    simp

theorem mt_wordGet_rep (x a m : Nat) : wordGet (rep x a) m = if m < a then x else 0 := by
  unfold wordGet rep
  by_cases h : m < a
  · simp [h]
  · simp [h]

theorem mt_prefixPeriodic_nil (B : Word) (n : Nat) :
    prefixPeriodic [] B n = wordGet B (n % B.length) := by
  simp [prefixPeriodic]

theorem mt_kWord_length (a : Nat) : (kWord a).length = 2 * a := by
  simp [kWord, rep]; omega

theorem mt_kWord_get (a m : Nat) (_ha : 0 < a) (hm : m < 2 * a) :
    wordGet (kWord a) m = (m / a) % 2 := by
  unfold kWord
  rw [mt_wordGet_rep_append, mt_wordGet_rep]
  by_cases h1 : m < a
  · rw [if_pos h1, Nat.div_eq_of_lt h1]
  · rw [if_neg h1]
    by_cases h2 : m - a < a
    · rw [if_pos h2]
      have : m / a = 1 := by apply Nat.div_eq_of_lt_le <;> omega
      rw [this]
    · omega

theorem mt_prefix_kWord (a n : Nat) (ha : 0 < a) :
    prefixPeriodic [] (kWord a) n = (n / a) % 2 := by
  rw [mt_prefixPeriodic_nil, mt_kWord_length, mt_kWord_get a _ ha (Nat.mod_lt _ (by omega))]
  rw [show 2 * a = a * 2 by omega, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem mt_pure_length (a : Nat) : (mainPureWord a).length = 8 * a := by
  simp [mainPureWord, rep]; omega

theorem mt_pure_block (a k m : Nat) (hk : k < 8) (lo : a * k ≤ m) (hi : m < a * (k + 1)) :
    wordGet (mainPureWord a) m = u8 k := by
  unfold mainPureWord
  simp only [List.append_assoc]
  simp only [mt_wordGet_rep_append, mt_wordGet_rep]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' split) <;> first | omega | rfl | decide

theorem mt_pure_get (a m : Nat) (ha : 0 < a) (hm : m < 8 * a) :
    wordGet (mainPureWord a) m = u8 (m / a) := by
  have k1 : m / a < 8 := (Nat.div_lt_iff_lt_mul ha).2 (by omega)
  have lo : a * (m / a) ≤ m := Nat.mul_div_le m a
  have hi : m < a * (m / a + 1) := by
    have := Nat.lt_mul_div_succ m ha
    exact this
  exact mt_pure_block a (m / a) m k1 lo hi

theorem mt_prefix_pure (a n : Nat) (ha : 0 < a) :
    prefixPeriodic [] (mainPureWord a) n = u8 ((n / a) % 8) := by
  rw [mt_prefixPeriodic_nil, mt_pure_length, mt_pure_get a _ ha (Nat.mod_lt _ (by omega))]
  rw [show 8 * a = a * 8 by omega, Nat.mod_mul_right_div_self]


-- BEGIN MAIN THEOREM
/-- **Theorem 1.1** (manuscript v0.6, `thm:main`): least period and preperiod, and the tail.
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
  have U := Hand.unified_proof_hand a p ha hp
  have T := Hand.unified_tail_proof_hand a p ha hp
  refine ⟨fun hd he => ?_, fun he0 => ?_, fun hd0 => ?_⟩
  · have M := (U.1 hd he).1
    have Tt := T.1 hd he
    refine ⟨M.1, M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2, fun hpos => ?_⟩
    obtain ⟨t1, t2⟩ := Tt.2 hpos
    refine ⟨t1, fun n hn => ?_⟩
    obtain ⟨τ, _, h2, h3, h4⟩ := t2 n hn
    exact ⟨τ, h2, h3, h4⟩
  · obtain ⟨g1, g2, g3⟩ := U.2.1 he0
    exact ⟨fun n => by rw [mt_prefix_kWord a n ha, g1 n], g2, g3⟩
  · obtain ⟨g1, g2, g3⟩ := U.2.2 hd0
    exact ⟨fun n => by rw [mt_prefix_pure a n ha, g1 n], g2, g3⟩
-- END MAIN THEOREM

end WS2Full
