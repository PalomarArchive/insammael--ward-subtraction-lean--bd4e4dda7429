module

public import WS2Full.Hand.UnifiedFar
public import WS2Full.Hand.UnifiedNear
public import WS2Full.Corollaries

@[expose] public section

/-!
# U5c: `unified_proof_cop : UnifiedStatementCop`

* `d > 0`, `e > 0`, `a ≤ 2d` (one scattering, `κ = 1`): `unified_far` (§3, Proposition 3.4).
* `d > 0`, `e > 0`, `2d < a` (interior band): `unified_near` (§4, Proposition 4.4).
* `e = 0`: `r = 0`, so `a = 1` and `g = (01)^∞` (the `r = 0` clause of `outband_proof_hand`).
* `d = 0`: `p = 3a`, coprime forces `(a,p) = (1,3)`; the additive point `g = (01012323)^∞`
  (`additive_point_proof`, `Corollaries.lean`; same lemma as the manuscript's degeneracy proposition).
-/

namespace WS2Full.Hand

open WS2Full

theorem unified_e0 (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hg : Nat.gcd a p = 1)
    (he : uE a p = 0) :
    (∀ n, grundy (S a p) n = (n / a) % 2) ∧ IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (2 * a) := by
  have hr2 : p % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
  have hr0 : p % (2 * a) = 0 := by unfold uE uR at he; omega
  have hu := Nat.div_add_mod p (2 * a)
  have hm : 1 ≤ p / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hout : OutBandCond a p := by
    unfold OutBandCond dist3
    generalize hD : p / (2 * a) = D at *
    rcases Nat.lt_or_ge D 2 with h | h
    · have : D = 1 := by omega
      subst this; omega
    · have := Nat.mul_le_mul_left (2 * a) h
      omega
  obtain ⟨_, _, _, _, _, c6⟩ := outband_proof_hand a p ⟨ha, hp, hg, hout⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := c6 hr0
  subst h1
  refine ⟨fun n => ?_, h5, ?_⟩
  · rw [h3 n, Nat.div_one]
  · exact h4

theorem unified_d0 (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hg : Nat.gcd a p = 1)
    (hd : uD a p = 0) :
    (∀ n, grundy (S a p) n = u8 ((n / a) % 8)) ∧ IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (8 * a) := by
  have hp3 : p = 3 * a := by unfold uD dist3 at hd; omega
  have ha1 : a = 1 := by
    have := Nat.gcd_eq_left (Nat.dvd_mul_left a 3)
    rw [hp3, this] at hg
    exact hg
  subst ha1
  have hp3' : p = 3 := by omega
  subst hp3'
  obtain ⟨_, c2, c3, c4⟩ := additive_point_proof
  refine ⟨fun n => ?_, c4, c3⟩
  rw [c2 n]
  simp [prefixPeriodic, u8]

theorem unified_proof_cop : UnifiedStatementCop := by
  intro a p ha hp hg
  refine ⟨fun hd he => ?_, fun he0 => unified_e0 a p ha hp hg he0,
    fun hd0 => unified_d0 a p ha hp hg hd0⟩
  by_cases hout : a ≤ 2 * uD a p
  · exact unified_far a p ha hp hg hout hd he
  · exact unified_near a p ha hp hg hd he hout

end WS2Full.Hand
