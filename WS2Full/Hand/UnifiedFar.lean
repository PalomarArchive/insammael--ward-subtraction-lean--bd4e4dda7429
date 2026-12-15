module

public import WS2Full.Hand.FarMain
public import WS2Full.Unified

@[expose] public section

/-!
# U5a: the unified statement for one scattering (`a ≤ 2d`, so `κ = 1`)

`e ≤ d` (manuscript: `e ≤ d ↔ 2d ≥ a`), hence `κ = 1`, `h = δ = e`, `N = N₀ = outN`.  The conclusions are
`outband_proof_hand` (words, lengths, minima) together with Proposition 3.4's parity part
(`outer_preperiods`, `outer_hcap`, Corollary 2.4's equal-eventual-periods).
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

theorem far_e_le_d (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    uE a p ≤ uD a p := by
  have hu := Nat.div_add_mod p (2 * a)
  have hr : p % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
  have hm : 1 ≤ p / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  unfold uE uD uR; unfold OutBandCond dist3 at hout; unfold dist3
  generalize p % (2 * a) = r at *
  generalize hD : p / (2 * a) = D at *
  rcases Nat.lt_or_ge D 2 with h | h
  · have : D = 1 := by omega
    subst this
    omega
  · have := Nat.mul_le_mul_left (2 * a) h
    omega

theorem far_params (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p)
    (he : 0 < uE a p) :
    uKappa a p = 1 ∧ uDelta a p = uE a p ∧ uPer a p = p ∧ uN a p = outN a p := by
  have hd := far_e_le_d a p ha hp hout
  have hk : uKappa a p = 1 := by
    unfold uKappa
    apply Nat.div_eq_of_lt_le <;> omega
  have hH : uH a p = uE a p := by unfold uH; rw [hk]; simp
  have hDe : uDelta a p = uE a p := by unfold uDelta; rw [hk, hH]; simp
  refine ⟨hk, hDe, ?_, ?_⟩
  · unfold uPer; rw [if_pos (by omega)]
  · unfold uN; rw [hk]
    have h1 := far_ell_ee a p ha
    have : uN0 a p = outN a p := by
      unfold uN0 uEll uE uR outN ell ee rOf at *
      generalize p % (2 * a) = r at *
      omega
    simp [this]

theorem unified_far (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hg : Nat.gcd a p = 1)
    (hout : OutBandCond a p) (hd : 0 < uD a p) (he : 0 < uE a p) : UnifiedMainCop a p := by
  have ha0 : 0 < a := ha
  obtain ⟨hk, hDe, hPer, hN⟩ := far_params a p ha0 hp hout he
  have hr : 0 < p % (2 * a) := by unfold uE uR at he; omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := outband_proof_hand a p ⟨ha, hp, hg, hout⟩
  obtain ⟨c5a, c5b⟩ := c5 hr
  have hMN := far_M_N a p ha0 hp
  have hcap := outer_hcap a p ha0 hp hout
  have hHP := outer_hyp a p ha0 hp hout
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show IsLeastPreperiod (grundy (S a p)) (uN a p)
    rw [hN]; exact c5b
  · show IsLeastEventualPeriod (grundy (S a p)) (uPer a p)
    rw [hPer]; exact c5a
  · show IsLeastPreperiod (fun n => grundy (S a p) n % 2) (uN a p - (2 * p - a))
    have := (outer_preperiods a p ha0 hp hout hr).2
    have e : uN a p - (2 * p - a) = a + ell a p + ee a p := by omega
    rw [e]; exact this
  · intro t
    exact same_eventual_periods hHP hcap t
  · intro h0; omega
  · intro _
    refine ⟨c1, ?_, c3, ?_⟩
    · rw [hN]; exact c2
    · rw [hN]; intro n hn; exact c4 n hn

end WS2Full.Hand
