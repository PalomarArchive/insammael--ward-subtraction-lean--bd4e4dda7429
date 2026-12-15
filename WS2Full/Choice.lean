module

public import WS2Full.PaperDefs
public import WS2Full.Hand.Main

@[expose] public section

namespace WS2Full.Paper

private theorem choice_parameters {a p : Nat} (ha : 3 ≤ a)
    (hg : Nat.gcd a p = 1) (hpEven : p % 2 = 0) :
    a % 2 = 1 ∧ 0 < uD a p ∧ 0 < uE a p := by
  have coprime := Nat.gcd_eq_one_iff.mp hg
  have haOdd : a % 2 = 1 := by
    by_cases h : a % 2 = 0
    · have hTwo := coprime 2 (Nat.dvd_of_mod_eq_zero h)
        (Nat.dvd_of_mod_eq_zero hpEven)
      omega
    · omega
  refine ⟨haOdd, ?_, ?_⟩
  · unfold uD dist3
    omega
  · have hr : p % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
    have hrPos : 0 < p % (2 * a) := by
      by_cases h : p % (2 * a) = 0
      · have hdiv : 2 * a ∣ p := Nat.dvd_of_mod_eq_zero h
        have hOne := coprime a (Nat.dvd_refl a)
          (Nat.dvd_trans (Nat.dvd_mul_left a 2) hdiv)
        omega
      · omega
    unfold uE uR
    omega

private theorem choice_delta_zero {a p : Nat} (ha : 3 ≤ a) (hp : 2 * a < p)
    (hg : Nat.gcd a p = 1) (haOdd : a % 2 = 1)
    (hd : 0 < uD a p) (he : 0 < uE a p) :
    uDelta a p = 0 ↔ uD a p = 1 := by
  by_cases hfar : OutBandCond a p
  · have hDelta := (Hand.far_params a p (by omega) hp hfar he).2.1
    change a ≤ 2 * uD a p at hfar
    rw [hDelta]
    omega
  · change ¬ a ≤ 2 * uD a p at hfar
    have hin : InBandCond a p := ⟨hd, by change 2 * uD a p < a; omega⟩
    obtain ⟨d, hIn, hsign⟩ := (inband_reparam_proof a p (by omega) hp hg).mp hin
    have hAgree : uD a p = d ∧ uDelta a p = inDelta a d := by
      rcases hsign with rfl | rfl
      · obtain ⟨_, hD, _, _, _, hDelta, _⟩ := Hand.uparams_minus a d hIn
        exact ⟨hD, hDelta⟩
      · obtain ⟨_, hD, _, _, _, hDelta, _⟩ := Hand.uparams_plus a d hIn
        exact ⟨hD, hDelta⟩
    rw [hAgree.1, hAgree.2]
    constructor
    · intro h
      exact (In.delta_zero a d hIn h).1
    · rintro rfl
      rw [cor_inDelta1 a (by omega), if_neg (by omega)]

private theorem choice_minima {a p : Nat} (ha : 3 ≤ a) (hp : 2 * a < p)
    (hg : Nat.gcd a p = 1) (hpEven : p % 2 = 0) :
    0 < onset a p ∧ IsLeastPreperiod (grundy (S a p)) (onset a p) ∧
    IsLeastEventualPeriod (grundy (S a p)) (if dist3 a p = 1 then 2 else p) := by
  obtain ⟨haOdd, hd, he⟩ := choice_parameters ha hg hpEven
  have h := ((Hand.unified_proof_hand a p (by omega) hp).1 hd he).1
  have hOnset : onset a p = uN a p := by
    unfold onset
    rw [if_neg (by omega)]
  refine ⟨?_, hOnset ▸ h.1, ?_⟩
  · rw [hOnset]
    unfold uN uN0
    omega
  · have hPer := h.2.1
    have hDelta := choice_delta_zero ha hp hg haOdd hd he
    change uDelta a p = 0 ↔ dist3 a p = 1 at hDelta
    unfold uPer at hPer
    rw [hg, Nat.mul_one] at hPer
    by_cases hOne : dist3 a p = 1
    · have hZero := hDelta.mpr hOne
      simpa only [hZero, Nat.lt_irrefl, if_false, if_pos hOne] using hPer
    · have hPos : 0 < uDelta a p := by
        have hNe := mt hDelta.mp hOne
        omega
      rw [if_neg hOne]
      simpa only [if_pos hPos] using hPer

/-- IJGT Corollary 1.2. Both `2` and `p` satisfy Ward's gcd condition, the least
preperiod is positive, and at most one game at fixed even `p` has least eventual period two. -/
theorem ws2_choice (p : Nat) (hpEven : p % 2 = 0) :
    (∀ a : Nat, 3 ≤ a → 2 * a < p → Nat.gcd a p = 1 →
      Candidate a p 2 ∧ Candidate a p p ∧
      0 < onset a p ∧ IsLeastPreperiod (grundy (S a p)) (onset a p) ∧
      (∀ t : Nat, IsLeastEventualPeriod (grundy (S a p)) t ↔
        t = (if dist3 a p = 1 then 2 else p))) ∧
    (∀ a b : Nat, 3 ≤ a → 2 * a < p → Nat.gcd a p = 1 →
      3 ≤ b → 2 * b < p → Nat.gcd b p = 1 →
      IsLeastEventualPeriod (grundy (S a p)) 2 →
      IsLeastEventualPeriod (grundy (S b p)) 2 → a = b) := by
  constructor
  · intro a ha hp hg
    obtain ⟨hPos, hPre, hPer⟩ := choice_minima ha hp hg hpEven
    refine ⟨?_, cor_gcdA a p (by omega) hp, hPos, hPre, fun t => ?_⟩
    · unfold Candidate
      simpa only [Nat.mul_one, Nat.one_mul] using cor_gcdB 1 a p hg hpEven (by omega)
    · exact ⟨fun ht => leastEventualPeriod_unique ht hPer, fun ht => ht.symm ▸ hPer⟩
  · intro a b ha hap hag hb hbp hbg hPa hPb
    have near_of_period (x : Nat) (hx : 3 ≤ x) (hxp : 2 * x < p)
        (hxg : Nat.gcd x p = 1) (hP : IsLeastEventualPeriod (grundy (S x p)) 2) :
        dist3 x p = 1 := by
      have h := leastEventualPeriod_unique hP (choice_minima hx hxp hxg hpEven).2.2
      split at h <;> omega
    have hda := near_of_period a ha hap hag hPa
    have hdb := near_of_period b hb hbp hbg hPb
    unfold dist3 at hda hdb
    omega

/-- The manuscript's pair at modulus `3 * a - 1`. -/
theorem ws2_choice_pair (a : Nat) (ha : 7 ≤ a) (haOdd : a % 2 = 1)
    (hSeven : ¬ 7 ∣ a + 2) :
    let p := 3 * a - 1
    p % 2 = 0 ∧ 2 * (a + 2) < p ∧ Nat.gcd a p = 1 ∧ Nat.gcd (a + 2) p = 1 ∧
    IsLeastEventualPeriod (grundy (S a p)) 2 ∧
    IsLeastEventualPeriod (grundy (S (a + 2) p)) p := by
  let p := 3 * a - 1
  have hpEven : p % 2 = 0 := by dsimp [p]; omega
  have hp : 2 * (a + 2) < p := by dsimp [p]; omega
  have hg : Nat.gcd a p = 1 := by
    change Nat.gcd a (3 * a - 1) = 1
    rw [Nat.gcd_mul_right_sub_right (by omega : 1 ≤ 3 * a), Nat.gcd_one_right]
  have hg' : Nat.gcd (a + 2) p = 1 := by
    have h : p = 3 * (a + 2) - 7 := by dsimp [p]; omega
    rw [h, Nat.gcd_mul_right_sub_right (by omega : 7 ≤ 3 * (a + 2)),
      Nat.gcd_comm, Nat.gcd_rec 7]
    have hr : (a + 2) % 7 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hSeven
    have hCases : (a + 2) % 7 = 1 ∨ (a + 2) % 7 = 2 ∨ (a + 2) % 7 = 3 ∨
        (a + 2) % 7 = 4 ∨ (a + 2) % 7 = 5 ∨ (a + 2) % 7 = 6 := by omega
    rcases hCases with h | h | h | h | h | h <;> rw [h] <;> decide
  have hd : dist3 a p = 1 := by unfold dist3 p; omega
  have hd' : dist3 (a + 2) p = 7 := by unfold dist3 p; omega
  have hChoice := (ws2_choice p hpEven).1
  refine ⟨hpEven, hp, hg, hg', ?_, ?_⟩
  · exact ((hChoice a (by omega) (by omega) hg).2.2.2.2 2).mpr (by simp [hd])
  · exact ((hChoice (a + 2) (by omega) hp hg').2.2.2.2 p).mpr (by simp [hd'])

/-- An explicit family at the unbounded even moduli `42 * k + 20`. -/
theorem ws2_choice_pairs (k : Nat) :
    let a := 14 * k + 7
    let p := 42 * k + 20
    IsLeastEventualPeriod (grundy (S a p)) 2 ∧
    IsLeastEventualPeriod (grundy (S (a + 2) p)) p := by
  let a := 14 * k + 7
  have hp : 3 * a - 1 = 42 * k + 20 := by dsimp [a]; omega
  have hSeven : ¬ 7 ∣ a + 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [a]
    omega
  have h := (ws2_choice_pair a (by dsimp [a]; omega)
    (by dsimp [a]; omega) hSeven).2.2.2.2
  change IsLeastEventualPeriod (grundy (S a (42 * k + 20))) 2 ∧
    IsLeastEventualPeriod (grundy (S (a + 2) (42 * k + 20))) (42 * k + 20)
  rwa [hp] at h

end WS2Full.Paper
