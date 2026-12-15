module

public import WS2Full.Hand.NearCapture
public import WS2Full.Hand.PeriodLemma

@[expose] public section

/-!
# U4h: Proposition 4.4 (near regime), conclusion

For `a = k d + h` (`ParH k h d`), sign `ε = ∓1`, `N = Nof`, `M = Mof`:
* `g = P` on `[N, ∞)` (capture);
* `N` is the least preperiod of `g`, `M` that of `g mod 2`;
* `δ > 0` ⇒ the least eventual period is `p` (Lemma 2.3 (3));
* `δ = 0` ⇒ `k` even, `h = d`; with `gcd(a, d) = 1` this forces `d = h = 1`, `a = k + 1` odd, and
  `g n = n mod 2` for `n ≥ N` with least period `2` (Lemma 2.3 (4)).
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem parity_hyp (H : ParH k h d) :
    ParityHyp (aOf k h d) (pOf neg k h d) (Mof neg k h d) (Pn neg k h d) := by
  obtain ⟨c1, c2, c3, c4⟩ := cuts (neg := neg) H
  have hpg := pOf_gt (neg := neg) H
  have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
  refine ⟨ha, hpg, near_paired H, ?_⟩
  intro n hn1 hn2
  exact (window_pos H n hn1 (by omega)).1

theorem near_capture (H : ParH k h d) :
    (∀ n, Nof neg k h d ≤ n →
      grundy (S (aOf k h d) (pOf neg k h d)) n = Pn neg k h d (n : Int)) ∧
    IsLeastPreperiod (grundy (S (aOf k h d) (pOf neg k h d))) (Nof neg k h d) ∧
    IsLeastPreperiod (fun n => grundy (S (aOf k h d) (pOf neg k h d)) n % 2) (Mof neg k h d) := by
  obtain ⟨c1, c2, c3, c4⟩ := cuts (neg := neg) H
  have hpg := pOf_gt (neg := neg) H
  have HP := parity_hyp (neg := neg) H
  have hcap := capture_of_zero_sets HP (fun y hy1 hy2 => (window_pos H y hy1 (by omega)).2 hy2)
  have hN : Mof neg k h d + (2 * pOf neg k h d - aOf k h d) = Nof neg k h d := c1.symm
  rw [hN] at hcap
  obtain ⟨m1, m2⟩ := marker_of H HP hcap
  rw [hN] at m1
  exact ⟨hcap, m1, m2⟩
where
  marker_of (H : ParH k h d) (HP : ParityHyp (aOf k h d) (pOf neg k h d) (Mof neg k h d) (Pn neg k h d))
      (hcap : ∀ n, Nof neg k h d ≤ n → grundy (S (aOf k h d) (pOf neg k h d)) n = Pn neg k h d (n : Int)) :
      IsLeastPreperiod (grundy (S (aOf k h d) (pOf neg k h d))) (Mof neg k h d + (2 * pOf neg k h d - aOf k h d)) ∧
      IsLeastPreperiod (fun n => grundy (S (aOf k h d) (pOf neg k h d)) n % 2) (Mof neg k h d) := by
    obtain ⟨c1, c2, c3, c4⟩ := cuts (neg := neg) H
    have hN : Mof neg k h d + (2 * pOf neg k h d - aOf k h d) = Nof neg k h d := c1.symm
    obtain ⟨g1, g2⟩ := near_marker (neg := neg) H
    exact least_preperiods HP (by rw [hN]; exact hcap) c2 g1 g2

theorem delta_le (H : ParH k h d) : deltaOf k h d ≤ d := by
  have := H.2.2; have := deltaOf_spec k h d; omega

/-- Lemma 2.3 (3) applied: if `δ > 0` the least eventual period of `g` is `p`. -/
theorem near_period_pos (H : ParH k h d) (hδ : 0 < deltaOf k h d) :
    IsLeastEventualPeriod (grundy (S (aOf k h d) (pOf neg k h d))) (pOf neg k h d) := by
  have hp := pOf_pos (neg := neg) H
  have hdl := d_lt_a H
  have hpg := pOf_gt (neg := neg) H
  have hdd := delta_le H
  obtain ⟨hcap, _, _⟩ := near_capture (neg := neg) H
  rw [least_eventual_period_iff _ (Pn neg k h d) _ (Nof neg k h d) _ hp
    (fun x => Pn_period neg k h d x) hcap]
  refine ⟨⟨hp, fun x => Pn_period neg k h d x⟩, ?_⟩
  intro t' ht'
  have hdvd := run_period_dvd (Pn neg k h d) (pOf neg k h d) hp (fun x => Pn_period neg k h d x)
    ((Astar neg k h d : Int) + (betaOf neg k h d : Int)) (deltaOf k h d) hδ (by omega)
    (fun x => Pn_two_iff H x) t' ht'
  exact Nat.le_of_dvd ht'.1 hdvd

theorem delta_zero (H : ParH k h d) (hδ : deltaOf k h d = 0) : k % 2 = 0 ∧ h = d := by
  have := H.1; have := H.2.1; have := H.2.2; have := deltaOf_spec k h d; omega

/-- With `δ = 0` the word is binary. -/
theorem near_binary (H : ParH k h d) (hδ : deltaOf k h d = 0) : ∀ x, Pn neg k h d x ≤ 1 := by
  intro x
  have h2 := (near_paired (neg := neg) H).le_two x
  by_cases hx : Pn neg k h d x = 2
  · exfalso
    have := (Pn_two_iff H x).mp hx
    have h0 := Int.emod_nonneg (x - ((Astar neg k h d : Int) + (betaOf neg k h d : Int)))
      (Int.ne_of_gt (by exact_mod_cast pOf_pos (neg := neg) H : (0 : Int) < (pOf neg k h d : Int)))
    rw [hδ] at this; simp at this; omega
  · omega

/-- `P N = 0` and `N` even when `d = h = 1` and `k` is even (phase of the alternation). -/
theorem near_phase (H : ParH k h d) (hk2 : k % 2 = 0) (hd1 : d = 1) (hh1 : h = 1) :
    Pn neg k h d (Nof neg k h d : Int) = 0 ∧ Nof neg k h d % 2 = 0 := by
  subst hd1 hh1
  have hk := H.1
  have haO : aOf k 1 1 = k + 1 := by unfold aOf; omega
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    have hN := (MN_neg H).2
    have hc : Phys true k 1 1 ⟨2 * k - 1, 2, k - 1, 0⟩ :=
      phys_of (by omega) (by omega) (fun e => by omega) (Or.inl (by decide)) (fun _ h' => absurd h' (by decide))
    have e := enc_odd_row (neg := true) (k := k) (h := 1) (d := 1) ⟨2 * k - 1, 2, k - 1, 0⟩ rfl
    simp only [↓reduceIte] at e
    have hRm : Rof true k 1 1 % 2 = 1 := by
      unfold Rof
      rw [Nat.mul_mod]
      have h1 : (2 * k - 1) % 2 = 1 := by omega
      have h2 : Wof true k 1 1 % 2 = 1 := by omega
      rw [h1, h2]
    have hNe : Nof true k 1 1 = enc true k 1 1 ⟨2 * k - 1, 2, k - 1, 0⟩ := by
      rw [hN]; simp only [Nat.mul_one, Nat.add_zero] at e ⊢; omega
    refine ⟨?_, by omega⟩
    rw [hNe, Pn_enc_odd H _ hc rfl (by show 1 ≤ 2; omega)]
    have s := lB_spec k (k - 1)
    simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, lZ]
    omega
  · have hw := Wp_pos H hn
    subst hn
    have hN := (MN_pos H).2
    have hc : Phys false k 1 1 ⟨2 * k - 1, 3, 0, 0⟩ :=
      phys_of (by omega) (by omega) (fun e => by omega) (Or.inl (by decide)) (fun h' => by simp at h')
    have e := enc_odd_row (neg := false) (k := k) (h := 1) (d := 1) ⟨2 * k - 1, 3, 0, 0⟩ rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    have hRm : Rof false k 1 1 % 2 = 1 := by
      unfold Rof
      rw [Nat.mul_mod]
      have h1 : (2 * k - 1) % 2 = 1 := by omega
      have h2 : Wof false k 1 1 % 2 = 1 := by omega
      rw [h1, h2]
    have hNe : Nof false k 1 1 = enc false k 1 1 ⟨2 * k - 1, 3, 0, 0⟩ := by
      rw [hN]; simp only [Nat.mul_one, Nat.add_zero, Nat.zero_mul] at e ⊢; omega
    refine ⟨?_, by omega⟩
    rw [hNe, Pn_enc_odd H _ hc rfl (by show 1 ≤ 3; omega)]
    have s := lG_spec k 0
    have s1 := lB_spec k 0
    simp only [wordX, Nat.reduceEqDiff, ↓reduceIte]
    omega

theorem near_delta_zero (H : ParH k h d) (hδ : deltaOf k h d = 0) (hg : Nat.gcd (aOf k h d) d = 1) :
    d = 1 ∧ h = 1 ∧ aOf k h d = k + 1 ∧ aOf k h d % 2 = 1 ∧
    IsLeastEventualPeriod (grundy (S (aOf k h d) (pOf neg k h d))) 2 ∧
    ∀ n, Nof neg k h d ≤ n → grundy (S (aOf k h d) (pOf neg k h d)) n = n % 2 := by
  obtain ⟨hk2, hhd⟩ := delta_zero H hδ
  have hk := H.1
  have hh1 := H.2.1
  have haO : aOf k h d = k * d + h := rfl
  have hdd : d ∣ aOf k h d := ⟨k + 1, by rw [haO, hhd, Nat.mul_add, Nat.mul_one, Nat.mul_comm k d]⟩
  have hd1 : d = 1 := by
    have := Nat.dvd_gcd hdd (Nat.dvd_refl d)
    rw [hg] at this
    exact Nat.dvd_one.mp this
  have hh : h = 1 := by omega
  subst hd1
  have ha1 : aOf k h 1 = k + 1 := by rw [haO]; omega
  have hpg := pOf_gt (neg := neg) H
  have hcop : Nat.gcd (aOf k h 1) (pOf neg k h 1) = 1 := by
    have key : ∀ g, g ∣ aOf k h 1 → g ∣ pOf neg k h 1 → g ∣ 1 := by
      intro g hp1 hp2
      have h3 : g ∣ 3 * aOf k h 1 := Nat.dvd_trans hp1 (Nat.dvd_mul_left _ 3)
      rcases Bool.eq_false_or_eq_true neg with hn | hn
      · have hw := Wp_neg H hn
        subst hn
        have e : pOf true k h 1 + 1 = 3 * aOf k h 1 := hw.2
        rw [← e] at h3
        exact (Nat.dvd_add_right hp2).mp h3
      · have hw := Wp_pos H hn
        subst hn
        have e : pOf false k h 1 = 3 * aOf k h 1 + 1 := hw.2
        rw [e] at hp2
        exact (Nat.dvd_add_right h3).mp hp2
    exact Nat.dvd_one.mp (key _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hP := near_paired (neg := neg) H
  have hbin := near_binary (neg := neg) H hδ
  have hp0 := pOf_pos (neg := neg) H
  have halt := binary_paired_alternates _ _ _ hP hbin hcop (by omega) hp0
  obtain ⟨hcap, _, _⟩ := near_capture (neg := neg) H
  obtain ⟨hPN, hNe⟩ := near_phase (neg := neg) H hk2 rfl hh
  have hPeq : ∀ j : Nat, Pn neg k h 1 ((Nof neg k h 1 + j : Nat) : Int) = (Nof neg k h 1 + j) % 2 := by
    intro j
    induction j with
    | zero => simp only [Nat.add_zero]; rw [hPN]; omega
    | succ i ih =>
      have := halt ((Nof neg k h 1 + i : Nat) : Int)
      have e : ((Nof neg k h 1 + (i + 1) : Nat) : Int) = ((Nof neg k h 1 + i : Nat) : Int) + 1 := by push_cast; omega
      rw [e]; omega
  have hgn : ∀ n, Nof neg k h 1 ≤ n → grundy (S (aOf k h 1) (pOf neg k h 1)) n = n % 2 := by
    intro n hn
    rw [hcap n hn]
    have := hPeq (n - Nof neg k h 1)
    have e : Nof neg k h 1 + (n - Nof neg k h 1) = n := by omega
    rw [e] at this; exact this
  refine ⟨rfl, hh, ha1, by omega, ?_, hgn⟩
  rw [least_eventual_period_iff _ (Pn neg k h 1) _ (Nof neg k h 1) _ hp0
    (fun x => Pn_period neg k h 1 x) hcap]
  refine ⟨⟨by omega, fun x => ?_⟩, ?_⟩
  · have h1 := halt x
    have h2 := halt (x + 1)
    have e : x + ((2 : Nat) : Int) = x + 1 + 1 := by push_cast; omega
    rw [e]; omega
  · intro t' ht'
    refine Classical.byContradiction fun hlt => ?_
    have : t' = 1 := by have := ht'.1; omega
    subst this
    have h1 := ht'.2 0
    have h2 := halt 0
    simp at h1 h2
    omega

end WS2Full.Hand
