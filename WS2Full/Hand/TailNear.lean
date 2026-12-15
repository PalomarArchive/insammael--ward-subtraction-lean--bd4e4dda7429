module

public import WS2Full.Hand.UnifiedNear
public import WS2Full.Hand.TailLemmas

@[expose] public section

/-!
# U7c: interior band — the run of twos and the tail word (v0.5 Lemma 4.3 "Static word and phase",
eq. `eq:phase`, `eq:run`)

`Pn_two_iff` (U4) gives the twos of the static word `P` as `(x - (A_* + β)) mod p < δ`.  Here
`N + ρ = A_* + β` (`k` odd) or `A_* + β + p` (`k` even), so the phase of Theorem 1.1 is the same run
(`near_phase_eq`).  `q = gcd(a,p)` divides `d` and `h`, hence `δ` (`near_q_dvd`).
The parameter lemmas `uparams_*_w` are the `UnifiedNear` ones without the coprimality hypothesis.
-/

namespace WS2Full.Hand

open WS2Full

variable {neg : Bool} {k h d : Nat}

theorem uparams_minus_w (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    2 * a < 3 * a - d ∧ uD a (3 * a - d) = d ∧ uE a (3 * a - d) = a - d ∧
    uKappa a (3 * a - d) = inK a d ∧ uH a (3 * a - d) = inH a d ∧
    uDelta a (3 * a - d) = inDelta a d ∧ uN a (3 * a - d) = inNminus a d := by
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

theorem uparams_plus_w (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    2 * a < 3 * a + d ∧ uD a (3 * a + d) = d ∧ uE a (3 * a + d) = a - d ∧
    uKappa a (3 * a + d) = inK a d ∧ uH a (3 * a + d) = inH a d ∧
    uDelta a (3 * a + d) = inDelta a d ∧ uN a (3 * a + d) = inNplus a d := by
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


theorem pOf_true_eq_w (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    pOf true (inK a d) (inH a d) d = 3 * a - d := by
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold pOf Wof; rw [ha]; simp only [↓reduceIte]; omega

theorem pOf_false_eq_w (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    pOf false (inK a d) (inH a d) d = 3 * a + d := by
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold pOf Wof; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem Nof_true_eq_w (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    Nof true (inK a d) (inH a d) d = inNminus a d := by
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold Nof Rof Wof inNminus; rw [ha]; simp only [↓reduceIte]

theorem Nof_false_eq_w (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    Nof false (inK a d) (inH a d) d = inNplus a d := by
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  unfold Nof Rof Wof inNplus; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem near_phase_eq (H : ParH k h d) :
    Nof neg k h d + rhoOf neg k h d =
      Astar neg k h d + betaOf neg k h d + (if k % 2 = 1 then 0 else pOf neg k h d) := by
  have hkd := kd_ge H
  have hh1 := H.2.1
  have haO : aOf k h d = k * d + h := rfl
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    unfold Nof Astar rhoOf betaOf
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp only [h0, ↓reduceIte, Nat.zero_ne_one]; omega
    · simp only [h1, ↓reduceIte]; omega
  · have hw := Wp_pos H hn
    subst hn
    unfold Nof Astar rhoOf betaOf
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]; omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega

/-- The twos of the static word `P` are the run `[N + ρ, N + ρ + δ)` modulo `p` (Lemma 4.3 / eq. `eq:run`). -/
theorem near_two_run (H : ParH k h d) (x : Int) :
    Pn neg k h d x = 2 ↔
      InRun (pOf neg k h d) ((Nof neg k h d + rhoOf neg k h d : Nat) : Int) (deltaOf k h d) x := by
  have e : ((Nof neg k h d + rhoOf neg k h d : Nat) : Int) =
      ((Astar neg k h d : Int) + (betaOf neg k h d : Int)) +
        (pOf neg k h d : Int) * (if k % 2 = 1 then (0 : Int) else 1) := by
    rw [near_phase_eq H]
    split <;> simp <;> omega
  rw [e, InRun_shift, Pn_two_iff H x]
  rfl

/-- `q = gcd(a,p)` divides `δ` (`q ∣ d`, `q ∣ h`). -/
theorem near_q_dvd (H : ParH k h d) :
    Nat.gcd (aOf k h d) (pOf neg k h d) ∣ deltaOf k h d := by
  have hq1 := Nat.gcd_dvd_left (aOf k h d) (pOf neg k h d)
  have hq2 := Nat.gcd_dvd_right (aOf k h d) (pOf neg k h d)
  have hq3 : Nat.gcd (aOf k h d) (pOf neg k h d) ∣ 3 * aOf k h d :=
    Nat.dvd_trans hq1 (Nat.dvd_mul_left _ 3)
  have hqd : Nat.gcd (aOf k h d) (pOf neg k h d) ∣ d := by
    rcases Bool.eq_false_or_eq_true neg with hn | hn
    · have hw := (Wp_neg H hn).2
      have e : 3 * aOf k h d - pOf neg k h d = d := by omega
      have := Nat.dvd_sub hq3 hq2
      rwa [e] at this
    · have hw := (Wp_pos H hn).2
      have e : pOf neg k h d - 3 * aOf k h d = d := by omega
      have := Nat.dvd_sub hq2 hq3
      rwa [e] at this
  have haO : aOf k h d = k * d + h := rfl
  have hqh : Nat.gcd (aOf k h d) (pOf neg k h d) ∣ h := by
    have hk : Nat.gcd (aOf k h d) (pOf neg k h d) ∣ k * d := Nat.dvd_trans hqd (Nat.dvd_mul_left d k)
    have e : aOf k h d - k * d = h := by omega
    have := Nat.dvd_sub hq1 hk
    rwa [e] at this
  rcases deltaOf_spec k h d with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e]; exact hqh
  · rw [e]; exact Nat.dvd_sub hqd hqh

/-- Tail clauses for the near regime, in terms of the unified parameters `p, N, b, δ`. -/
theorem near_tail_core (neg : Bool) (a d p N b δ : Nat) (hd : 0 < d) (had : 2 * d < a)
    (hp : pOf neg (inK a d) (inH a d) d = p) (hN : Nof neg (inK a d) (inH a d) d = N)
    (hb : Nof neg (inK a d) (inH a d) d + rhoOf neg (inK a d) (inH a d) d = b)
    (hδ : deltaOf (inK a d) (inH a d) d = δ) (hδpos : 0 < δ) :
    (∀ n, N ≤ n → (grundy (S a p) n = 2 ↔ ((n : Int) - (b : Int)) % (p : Int) < (δ : Int))) ∧
    (∀ n, N ≤ n → ∃ τ : Nat, τ < p / Nat.gcd a p ∧
      ((n : Int) - (b : Int) - (τ : Int) * (a : Int)) % (p : Int) < (δ : Int) ∧
      (∀ t : Nat, t < τ → ¬ (((n : Int) - (b : Int) - (t : Int) * (a : Int)) % (p : Int) < (δ : Int))) ∧
      grundy (S a p) n = (if τ = 0 then 2 else (τ - 1) % 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have H : ParH (inK a d) (inH a d) d := ⟨by omega, h2, h3⟩
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  have hcap := (near_capture (neg := neg) H).1
  rw [ha, hp, hN] at hcap
  have hP := near_paired (neg := neg) H
  rw [ha, hp] at hP
  have hrun := fun x => near_two_run (neg := neg) H x
  rw [hp, hδ, hb] at hrun
  have hq := near_q_dvd (neg := neg) H
  rw [ha, hp, hδ] at hq
  have hp0 : 0 < p := by rw [← hp]; exact pOf_pos (neg := neg) H
  exact tail_clause hP hp0 hδpos hq (b : Int) hrun hcap

end WS2Full.Hand
