module

public import WS2Full.Hand.TailLemmas
public import WS2Full.Hand.FarCapture

@[expose] public section

/-!
# U7b: outer regime — the run of twos of `H` (v0.5 §5, "In the outer regime ... the twos begin at
offset `a - e` in (eq:AB-small) or (eq:AB-large)")

`hh a p n = Q_{n-2a}` has its twos, for `0 ≤ n < p`, exactly on the non-wrapping run
`[s, s + e)`, `s = 2a - r` (`r < a`) or `s = a` (`r ≥ a`); `s + e ≤ 2a < p`.
Then `b_* = N + a - e = outN + a - e = s + 2p`.
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

/-- Start of the run of twos of one period of `H`. -/
def tsStart (a p : Nat) : Nat := if rOf a p < a then 2 * a - rOf a p else a

theorem hh_two_nat (a p n : Nat) (ha : 0 < a) (hp : 2 * a < p) (hn : n < p) :
    hh a p n = 2 ↔ tsStart a p ≤ n ∧ n < tsStart a p + ee a p := by
  have hu := Nat.div_add_mod p (2 * a)
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hm : 1 ≤ mOf a p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hu' : 2 * a * mOf a p + rOf a p = p := hu
  unfold hh Qc tsStart ee
  generalize hz : (n + (p - 2 * a)) % p = z
  generalize hM : 2 * a * mOf a p = M at hu'
  generalize rOf a p = r at *
  have hzc : (n < 2 * a ∧ z = n + p - 2 * a) ∨ (2 * a ≤ n ∧ z = n - 2 * a) := by
    by_cases h2 : n < 2 * a
    · left
      refine ⟨h2, ?_⟩
      rw [← hz]; exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)
    · right
      refine ⟨by omega, ?_⟩
      have e : n + (p - 2 * a) = (n - 2 * a) + p := by omega
      rw [← hz, e, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  unfold Qw
  rw [hM]
  rcases hzc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases c1 : z < M
    · rw [if_pos c1]
      have := Nat.mod_lt (z / a) (show 0 < 2 by omega)
      constructor
      · intro h; omega
      · intro h
        by_cases c : r < a
        · rw [if_pos c] at h; omega
        · rw [if_neg c] at h; omega
    · rw [if_neg c1]
      by_cases c : r < a
      · rw [if_pos c, if_pos c]; simp only [true_iff]; omega
      · rw [if_neg c, if_neg c]
        by_cases c3 : z - M < r - a
        · rw [if_pos c3]; omega
        · rw [if_neg c3]
          by_cases c4 : z - M < a
          · rw [if_pos c4]; omega
          · rw [if_neg c4]; omega
  · by_cases c1 : z < M
    · rw [if_pos c1]
      have := Nat.mod_lt (z / a) (show 0 < 2 by omega)
      constructor
      · intro h; omega
      · intro h
        by_cases c : r < a
        · rw [if_pos c] at h; omega
        · rw [if_neg c] at h; omega
    · rw [if_neg c1]
      by_cases c : r < a
      · rw [if_pos c, if_pos c]; simp only [true_iff]; omega
      · rw [if_neg c, if_neg c]
        by_cases c3 : z - M < r - a
        · rw [if_pos c3]; omega
        · rw [if_neg c3]
          by_cases c4 : z - M < a
          · rw [if_pos c4]; omega
          · rw [if_neg c4]; omega

theorem ts_end_le (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) : tsStart a p + ee a p ≤ p := by
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  unfold tsStart ee
  generalize rOf a p = r at *
  split <;> omega

/-- The twos of the periodic word `H` form the run `[b, b + e)` modulo `p`, `b = outN + a - e`
(`κ = 1`, `ρ = a - h = a - e`). -/
theorem Hbi_two_run (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (x : Int) :
    Hbi a p x = 2 ↔ InRun p ((outN a p + a - ee a p : Nat) : Int) (ee a p) x := by
  have hp0 : 0 < p := by omega
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hb : ((outN a p + a - ee a p : Nat) : Int) = (tsStart a p : Int) + (p : Int) * 2 := by
    unfold outN tsStart ee
    generalize rOf a p = r at *
    split <;> omega
  rw [hb, InRun_shift]
  obtain ⟨n0, hn0, q, hq⟩ := Hbi_rep a p hp x
  rw [Hbi_of a p hp x n0 q hq, hh_two_nat a p n0 ha hp hn0,
    InRun_nonwrap p _ _ hp0 (ts_end_le a p ha hp)]
  have hx : x % (p : Int) = (n0 : Int) := by
    rw [hq, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn0)
  rw [hx]
  constructor
  · intro h; omega
  · intro h; omega

end WS2Full.Hand
