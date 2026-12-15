module

public import WS2Full.Hand.Inband
public import WS2Full.Unified

@[expose] public section

/-!
# U5b: the unified statement in the interior band `0 < 2d < a`

The common parameters `κ, h, δ, N` of the unified statement (`Unified.lean`) are, for
`p = 3a ∓ d` with `0 < 2d < a`, exactly `inK, inH, inDelta, inNminus/inNplus` (v0.5 Section 5: "In the
near regime `m = 1` and `e = a - d`, `κ = ⌊(a-1)/d⌋ = k`, `u = h`, and the two formulas for `N`").
The minima, the parity sequence and the binary tail are the conclusions of Proposition 4.4
(`near_capture`, `near_period_pos`, `near_delta_zero`, `inband_proof_hand`).
-/

namespace WS2Full.Hand

open WS2Full

theorem uN_minus_eq (j W d a h : Nat) (hW : W + d = 4 * a) (hx : a = (j + 1) * d + h) :
    (7 * a - 2 * d) + j * (2 * W - d) = (2 * (j + 1) - 1) * W + 2 * a + h := by
  have h4 : (j + 1) * d = j * d + d := Nat.succ_mul j d
  have h1 : j * (2 * W - d) + j * d = j * (2 * W) := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 : j * (2 * W) = 2 * (j * W) := Nat.mul_left_comm j 2 W
  have h3 : (2 * (j + 1) - 1) * W = 2 * (j * W) + W := by
    have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [this, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

theorem uN_plus_eq (j W d a : Nat) (hW : W = 4 * a + d) :
    (7 * a + d) + j * (2 * W - 0 * d) = (2 * (j + 1) - 1) * W + 3 * a := by
  have h2 : j * (2 * W - 0 * d) = 2 * (j * W) := by
    rw [Nat.zero_mul, Nat.sub_zero]; exact Nat.mul_left_comm j 2 W
  have h3 : (2 * (j + 1) - 1) * W = 2 * (j * W) + W := by
    have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [this, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

theorem uparams_minus (a d : Nat) (hyp : InbandHyp a d) :
    2 * a < 3 * a - d ∧ uD a (3 * a - d) = d ∧ uE a (3 * a - d) = a - d ∧
    uKappa a (3 * a - d) = inK a d ∧ uH a (3 * a - d) = inH a d ∧
    uDelta a (3 * a - d) = inDelta a d ∧ uN a (3 * a - d) = inNminus a d := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have hda : d < a := by omega
  have hpa : 2 * a < 3 * a - d := by omega
  have hD : uD a (3 * a - d) = d := by unfold uD dist3; omega
  have hR : uR a (3 * a - d) = a - d := by
    unfold uR
    have : 3 * a - d = (a - d) + (2 * a) * 1 := by omega
    rw [this, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  have hEll : uEll a (3 * a - d) = d := by unfold uEll; rw [hR]; omega
  have hE : uE a (3 * a - d) = a - d := by unfold uE; rw [hR]; omega
  have hSig : uSigma a (3 * a - d) = 1 := by unfold uSigma; rw [if_pos (by omega)]
  have hK : uKappa a (3 * a - d) = inK a d := by
    unfold uKappa; rw [hE, hD]; unfold inK; congr 1; omega
  have hH : uH a (3 * a - d) = inH a d := by
    unfold uH; rw [hE, hK, hD]
    obtain ⟨j, hj⟩ : ∃ j, inK a d = j + 1 := ⟨inK a d - 1, by omega⟩
    have e : (inK a d - 1) * d + d = inK a d * d := by
      rw [hj, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  refine ⟨hpa, hD, hE, hK, hH, ?_, ?_⟩
  · unfold uDelta inDelta; rw [hK, hH, hD]
  · unfold uN uN0; rw [hK, hSig, hE, hEll, hD]
    unfold inNminus
    obtain ⟨j, hj⟩ : ∃ j, inK a d = j + 1 := ⟨inK a d - 1, by omega⟩
    have hx : a = (j + 1) * d + inH a d := by rw [← hj]; exact h1
    have hW : a + (3 * a - d) = 4 * a - d := by omega
    have := uN_minus_eq j (4 * a - d) d a (inH a d) (by omega) hx
    rw [hW, Nat.one_mul, hj]
    have e : 2 * (3 * a - d) + d + (a - d) = 7 * a - 2 * d := by omega
    rw [e, Nat.add_sub_cancel]
    exact this

theorem uparams_plus (a d : Nat) (hyp : InbandHyp a d) :
    2 * a < 3 * a + d ∧ uD a (3 * a + d) = d ∧ uE a (3 * a + d) = a - d ∧
    uKappa a (3 * a + d) = inK a d ∧ uH a (3 * a + d) = inH a d ∧
    uDelta a (3 * a + d) = inDelta a d ∧ uN a (3 * a + d) = inNplus a d := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have hda : d < a := by omega
  have hpa : 2 * a < 3 * a + d := by omega
  have hD : uD a (3 * a + d) = d := by unfold uD dist3; omega
  have hR : uR a (3 * a + d) = a + d := by
    unfold uR
    have : 3 * a + d = (a + d) + (2 * a) * 1 := by omega
    rw [this, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  have hEll : uEll a (3 * a + d) = 0 := by unfold uEll; rw [hR]; omega
  have hE : uE a (3 * a + d) = a - d := by unfold uE; rw [hR]; omega
  have hSig : uSigma a (3 * a + d) = 0 := by unfold uSigma; rw [if_neg (by omega)]
  have hK : uKappa a (3 * a + d) = inK a d := by
    unfold uKappa; rw [hE, hD]; unfold inK; congr 1; omega
  have hH : uH a (3 * a + d) = inH a d := by
    unfold uH; rw [hE, hK, hD]
    obtain ⟨j, hj⟩ : ∃ j, inK a d = j + 1 := ⟨inK a d - 1, by omega⟩
    have e : (inK a d - 1) * d + d = inK a d * d := by
      rw [hj, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  refine ⟨hpa, hD, hE, hK, hH, ?_, ?_⟩
  · unfold uDelta inDelta; rw [hK, hH, hD]
  · unfold uN uN0; rw [hK, hSig, hE, hEll, hD]
    unfold inNplus
    obtain ⟨j, hj⟩ : ∃ j, inK a d = j + 1 := ⟨inK a d - 1, by omega⟩
    have hW : a + (3 * a + d) = 4 * a + d := by omega
    have := uN_plus_eq j (4 * a + d) d a rfl
    rw [hW, hj]
    have e : 2 * (3 * a + d) + 0 + (a - d) = 7 * a + d := by omega
    rw [e, Nat.add_sub_cancel]
    exact this


theorem near_parity_parts (a d : Nat) (hyp : InbandHyp a d) (neg : Bool) (p N : Nat)
    (hp : pOf neg (inK a d) (inH a d) d = p) (hN : Nof neg (inK a d) (inH a d) d = N) :
    IsLeastPreperiod (fun n => grundy (S a p) n % 2) (N - (2 * p - a)) ∧
    ∀ t, (∃ N', PeriodicFrom (grundy (S a p)) N' t) ↔
      (∃ N', PeriodicFrom (fun n => grundy (S a p) n % 2) N' t) := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have H : ParH (inK a d) (inH a d) d := ⟨by omega, h2, h3⟩
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  obtain ⟨c1, c2, c3, c4⟩ := cuts (neg := neg) H
  obtain ⟨hcap, hpre, hpar⟩ := near_capture (neg := neg) H
  have HP := parity_hyp (neg := neg) H
  have hcap' : ∀ n, Mof neg (inK a d) (inH a d) d + (2 * pOf neg (inK a d) (inH a d) d - aOf (inK a d) (inH a d) d) ≤ n →
      grundy (S (aOf (inK a d) (inH a d) d) (pOf neg (inK a d) (inH a d) d)) n = Pn neg (inK a d) (inH a d) d (n : Int) :=
    fun n hn => hcap n (by omega)
  have hsame := fun t => same_eventual_periods HP hcap' t
  rw [ha, hp] at hpar hsame
  refine ⟨?_, hsame⟩
  have e : N - (2 * p - a) = Mof neg (inK a d) (inH a d) d := by
    rw [ha, hp, hN] at c1; omega
  rw [e]; exact hpar

theorem pOf_true_eq (a d : Nat) (hyp : InbandHyp a d) :
    pOf true (inK a d) (inH a d) d = 3 * a - d := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold pOf Wof; rw [ha]; simp only [↓reduceIte]; omega

theorem pOf_false_eq (a d : Nat) (hyp : InbandHyp a d) :
    pOf false (inK a d) (inH a d) d = 3 * a + d := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold pOf Wof; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem Nof_true_eq (a d : Nat) (hyp : InbandHyp a d) :
    Nof true (inK a d) (inH a d) d = inNminus a d := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold Nof Rof Wof inNminus; rw [ha]; simp only [↓reduceIte]

theorem Nof_false_eq (a d : Nat) (hyp : InbandHyp a d) :
    Nof false (inK a d) (inH a d) d = inNplus a d := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold Nof Rof Wof inNplus; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem unified_near (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hg : Nat.gcd a p = 1)
    (hd : 0 < uD a p) (he : 0 < uE a p) (hnot : ¬ a ≤ 2 * uD a p) : UnifiedMainCop a p := by
  obtain ⟨d, hdd⟩ : ∃ d, d = uD a p := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  have hd2 : 2 * d < a := by omega
  have hsign : p = 3 * a - d ∨ p = 3 * a + d := by unfold uD dist3 at hdd; omega
  have hgd : Nat.gcd a d = 1 := by
    have hdvd : Nat.gcd a d ∣ p := by
      rcases hsign with hs | hs
      · rw [hs]
        exact Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left a 3))
          (Nat.gcd_dvd_right _ _)
      · rw [hs]
        exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left a 3))
          (Nat.gcd_dvd_right _ _)
    have := Nat.dvd_gcd (Nat.gcd_dvd_left a d) hdvd
    rw [hg] at this
    exact Nat.dvd_one.mp this
  have hyp : InbandHyp a d := ⟨hd0, hd2, hgd⟩
  obtain ⟨_, cm, cp⟩ := inband_proof_hand a d hyp
  rcases hsign with hs | hs
  · subst hs
    obtain ⟨hpa, hD, hE, hK, hH, hDe, hN⟩ := uparams_minus a d hyp
    obtain ⟨pp1, pp2⟩ := near_parity_parts a d hyp true _ _ (pOf_true_eq a d hyp) (Nof_true_eq a d hyp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show IsLeastPreperiod (grundy (S a (3 * a - d))) (uN a (3 * a - d))
      rw [hN]; exact cm.1
    · show IsLeastEventualPeriod (grundy (S a (3 * a - d))) (uPer a (3 * a - d))
      unfold uPer; rw [hDe, hg, Nat.mul_one]; exact cm.2.1
    · show IsLeastPreperiod (fun n => grundy (S a (3 * a - d)) n % 2) (uN a (3 * a - d) - (2 * (3 * a - d) - a))
      rw [hN]; exact pp1
    · exact pp2
    · intro h0 n hn
      rw [hDe] at h0
      rw [hN] at hn
      rw [hg, Nat.div_one]
      exact (cm.2.2 h0).2.2.2.2 n hn
    · intro h; omega
  · subst hs
    obtain ⟨hpa, hD, hE, hK, hH, hDe, hN⟩ := uparams_plus a d hyp
    obtain ⟨pp1, pp2⟩ := near_parity_parts a d hyp false _ _ (pOf_false_eq a d hyp) (Nof_false_eq a d hyp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show IsLeastPreperiod (grundy (S a (3 * a + d))) (uN a (3 * a + d))
      rw [hN]; exact cp.1
    · show IsLeastEventualPeriod (grundy (S a (3 * a + d))) (uPer a (3 * a + d))
      unfold uPer; rw [hDe, hg, Nat.mul_one]; exact cp.2.1
    · show IsLeastPreperiod (fun n => grundy (S a (3 * a + d)) n % 2) (uN a (3 * a + d) - (2 * (3 * a + d) - a))
      rw [hN]; exact pp1
    · exact pp2
    · intro h0 n hn
      rw [hDe] at h0
      rw [hN] at hn
      rw [hg, Nat.div_one]
      exact (cp.2.2 h0).2.2.2.2 n hn
    · intro h; omega

end WS2Full.Hand
