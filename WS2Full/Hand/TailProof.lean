module

public import WS2Full.Hand.TailFar
public import WS2Full.Hand.TailNear
public import WS2Full.Hand.UnifiedGen

@[expose] public section

/-!
# U7d: assembly — `unified_tail_proof_hand : UnifiedTailStatement`

(v0.5 Theorem 1.1, proof "Assembly of the main result", last paragraph, plus `eq:phase`,
`eq:first-hit`.)  `δ = 0`, `e = 0`, `d = 0` are the existing conclusions of `unified_proof_hand`;
`δ > 0` splits by `a ≤ 2d` (outer: `κ = 1`, the periodic word is `H`; `Hbi_two_run`) and
`2d < a` (near: `Pn`; `near_tail_core`).  The captures are `outer_hcap` and `near_capture`.
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

theorem far_q_dvd (a p : Nat) (ha : 0 < a) :
    Nat.gcd a p ∣ ee a p := by
  have h1 : Nat.gcd a p ∣ 2 * a := Nat.dvd_trans (Nat.gcd_dvd_left a p) (Nat.dvd_mul_left a 2)
  have h2 : Nat.gcd a p ∣ rOf a p := by
    unfold rOf; exact (Nat.dvd_mod_iff h1).2 (Nat.gcd_dvd_right a p)
  have h3 : Nat.gcd a p ∣ 2 * a - rOf a p := Nat.dvd_sub h1 h2
  unfold ee
  rcases Nat.le_total (rOf a p) (2 * a - rOf a p) with h | h
  · rw [Nat.min_eq_left h]; exact h2
  · rw [Nat.min_eq_right h]; exact h3

theorem unified_tail_far (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hout : OutBandCond a p)
    (hd : 0 < uD a p) (he : 0 < uE a p)
    (hc1 : uDelta a p = 0 → ∀ n, uN a p ≤ n → grundy (S a p) n = (n / Nat.gcd a p) % 2) :
    UnifiedTail a p := by
  have ha0 : 0 < a := ha
  obtain ⟨hk, hDe, hPer, hN⟩ := far_params a p ha0 hp hout he
  refine ⟨hc1, fun hpos => ?_⟩
  have hMN := far_M_N a p ha0 hp
  have hcap := outer_hcap a p ha0 hp hout
  rw [hMN] at hcap
  have hee : uE a p = ee a p := rfl
  have hph : uPhase a p = outN a p + a - ee a p := by
    unfold uPhase uRho
    have hH : uH a p = uE a p := by unfold uH; rw [hk]; simp
    rw [hk, hH, hN]
    have : uE a p ≤ a := by
      have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
      have : uE a p = ee a p := rfl
      unfold ee at this; omega
    simp only [Nat.one_mod, if_true]
    omega
  have hq := far_q_dvd a p ha0
  have hδ : uDelta a p = ee a p := by rw [hDe]; exact hee
  rw [hδ] at hpos ⊢
  rw [hph, hN]
  have := tail_clause (Hbi_paired a p ha0 hp) (by omega) hpos hq
    ((outN a p + a - ee a p : Nat) : Int) (Hbi_two_run a p ha0 hp) hcap
  exact this

theorem unified_tail_near (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p)
    (hd : 0 < uD a p) (he : 0 < uE a p) (hnot : ¬ a ≤ 2 * uD a p)
    (hc1 : uDelta a p = 0 → ∀ n, uN a p ≤ n → grundy (S a p) n = (n / Nat.gcd a p) % 2) :
    UnifiedTail a p := by
  obtain ⟨d, hdd⟩ : ∃ d, d = uD a p := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  have hd2 : 2 * d < a := by omega
  have hsign : p = 3 * a - d ∨ p = 3 * a + d := by unfold uD dist3 at hdd; omega
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd0 hd2
  have haO : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  rcases hsign with hs | hs
  · subst hs
    obtain ⟨hpa, hD, hE, hK, hH, hDe, hN⟩ := uparams_minus_w a d hd0 hd2
    have hSig : uSigma a (3 * a - d) = 1 := by unfold uSigma; rw [if_pos (by omega)]
    refine ⟨hc1, fun hpos => ?_⟩
    have hρ : uRho a (3 * a - d) = rhoOf true (inK a d) (inH a d) d := by
      unfold uRho rhoOf; rw [hK, hH, hD, hSig, haO]; simp
    have hb : Nof true (inK a d) (inH a d) d + rhoOf true (inK a d) (inH a d) d =
        uPhase a (3 * a - d) := by
      unfold uPhase; rw [hρ, hN, Nof_true_eq_w a d hd0 hd2]
    exact near_tail_core true a d (3 * a - d) (uN a (3 * a - d)) (uPhase a (3 * a - d))
      (uDelta a (3 * a - d)) hd0 hd2 (pOf_true_eq_w a d hd0 hd2)
      (by rw [hN, Nof_true_eq_w a d hd0 hd2]) hb (by rw [hDe]; rfl) hpos
  · subst hs
    obtain ⟨hpa, hD, hE, hK, hH, hDe, hN⟩ := uparams_plus_w a d hd0 hd2
    have hSig : uSigma a (3 * a + d) = 0 := by unfold uSigma; rw [if_neg (by omega)]
    refine ⟨hc1, fun hpos => ?_⟩
    have hρ : uRho a (3 * a + d) = rhoOf false (inK a d) (inH a d) d := by
      unfold uRho rhoOf; rw [hK, hH, hD, hSig, haO]; simp
    have hb : Nof false (inK a d) (inH a d) d + rhoOf false (inK a d) (inH a d) d =
        uPhase a (3 * a + d) := by
      unfold uPhase; rw [hρ, hN, Nof_false_eq_w a d hd0 hd2]
    exact near_tail_core false a d (3 * a + d) (uN a (3 * a + d)) (uPhase a (3 * a + d))
      (uDelta a (3 * a + d)) hd0 hd2 (pOf_false_eq_w a d hd0 hd2)
      (by rw [hN, Nof_false_eq_w a d hd0 hd2]) hb (by rw [hDe]; rfl) hpos

/-- **The tail-word statement** (v0.5 Theorem 1.1: eq. `eq:phase`, eq. `eq:first-hit`, and the two
degenerate words), proved by hand without `In/Cells*`, `In/Tail*`, `In/Inband`, `Out/Support`. -/
theorem unified_tail_proof_hand : UnifiedTailStatement := by
  intro a p ha hp
  have U := unified_proof_hand a p ha hp
  refine ⟨fun hd he => ?_, fun he0 => (U.2.1 he0).1, fun hd0 => (U.2.2 hd0).1⟩
  have hc1 := (U.1 hd he).1.2.2.2.2
  by_cases hfar : a ≤ 2 * uD a p
  · exact unified_tail_far a p ha hp hfar hd he hc1
  · exact unified_tail_near a p ha hp hd he hfar hc1

end WS2Full.Hand
