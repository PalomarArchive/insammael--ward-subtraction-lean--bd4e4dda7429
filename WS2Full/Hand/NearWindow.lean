module

public import WS2Full.Hand.NearWord
public import WS2Full.Hand.NearCompare

@[expose] public section

/-!
# U4d: the window `[M, N+a)` (v0.5 §4.2, proof of Proposition 4.4, steps (i)–(ii))

For every physical cell in rows `2k-2`, `2k-1` whose position lies in `[M, N+a)`:
* the profile `Φ` and the static word `P` have the same parity (the differences of `eq:compare`
  are even there: on row `2k-1` always, on row `2k-2` because the odd differences sit on the
  `ξ_0`-cells of component 1, which are `[M-h, M)`);
* on `[M, M+a)` they have the same zero set.
All steps are `eq:compare` (Lemma 4.2, `NearCompare`) + `Pn_enc_*` (`NearWord`) + linear arithmetic.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-! ### Letter specifications (no `if`s, for `omega`) -/

theorem lB_spec (k q : Nat) :
    (q % 2 = 1 ∧ q < k ∧ lB k q = 1) ∨ (¬ (q % 2 = 1 ∧ q < k) ∧ lB k q = 0) := by
  unfold lB; split <;> simp_all

theorem lY_spec (k h q r : Nat) :
    ((k % 2 = 0 ∧ q + 1 = k ∧ h ≤ r) ∧ lY k h q r = lB k q + 1) ∨
    (¬ (k % 2 = 0 ∧ q + 1 = k ∧ h ≤ r) ∧ lY k h q r = lB k q) := by
  unfold lY; split <;> simp_all

theorem lZ_spec (k q : Nat) : lZ k q = 1 - lB k q := rfl

theorem lG_spec (k q : Nat) :
    ((k % 2 = 1 ∧ q = k) ∧ lG k q = lB k q + 2) ∨ (¬ (k % 2 = 1 ∧ q = k) ∧ lG k q = lB k q) := by
  unfold lG; split <;> simp_all

theorem lC0_spec (k h q r : Nat) :
    ((q + 1 < k ∨ (q + 1 = k ∧ r < h)) ∧ lC0 k h q r = lG k (q + 1)) ∨
    (¬ (q + 1 < k ∨ (q + 1 = k ∧ r < h)) ∧ lC0 k h q r = 1) := by
  by_cases hj : (q + 1 < k ∨ (q + 1 = k ∧ r < h))
  · left; exact ⟨hj, by simp [lC0, JC, hj]⟩
  · right; exact ⟨hj, by simp [lC0, JC, hj]⟩

theorem xi0_spec (k h q r : Nat) :
    ((q + 1 = k ∧ r < h) ∧ xi0 k h q r = 1) ∨ (¬ (q + 1 = k ∧ r < h) ∧ xi0 k h q r = 0) := by
  unfold xi0; split <;> simp_all

theorem xi1_spec (k q : Nat) :
    (q = k ∧ xi1 k q = 1) ∨ (¬ q = k ∧ xi1 k q = 0) := by
  unfold xi1; split <;> simp_all

theorem enc_even_row (H : ParH k h d) (c : Cell) (hi : c.i = 2 * k - 2) :
    enc neg k h d c + Wof neg k h d = Rof neg k h d + c.m * aOf k h d +
      (if neg then aOf k h d - 1 - (c.q * d + c.r) else c.q * d + c.r) := by
  have := row_even_add (neg := neg) H
  unfold enc; rw [hi]; omega

/-- `M + a ≤ R`-type facts and `M`, `N` explicitly. -/
theorem MN_neg (H : ParH k h d) :
    Mof true k h d = Rof true k h d + 2 * aOf k h d + h - (2 * pOf true k h d - aOf k h d) ∧
    Nof true k h d = Rof true k h d + 2 * aOf k h d + h := by
  constructor <;> simp [Mof, Nof, cOf]

theorem MN_pos (H : ParH k h d) :
    Mof false k h d = Rof false k h d + 3 * aOf k h d - (2 * pOf false k h d - aOf k h d) ∧
    Nof false k h d = Rof false k h d + 3 * aOf k h d := by
  constructor <;> simp [Mof, Nof, cOf]

/-- Row `2k-1`: parity always agrees (all differences in `eq:compare` are even), and the row lies
beyond the zero window `[M, M+a)`. -/
theorem window_odd (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 1) :
    phi neg k h d c % 2 = Pn neg k h d (enc neg k h d c : Nat) % 2 ∧
    Mof neg k h d + aOf k h d ≤ enc neg k h d c := by
  have hv := physv H c hc
  have hdl := d_lt_a H
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have e := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) c hi
  have hpg := pOf_gt (neg := neg) H
  have hRW := Wof_eq (neg := neg) H
  have hkd1 := kd_ge H
  have hRn : Wof neg k h d ≤ Rof neg k h d := by
    unfold Rof
    have : Wof neg k h d = 1 * Wof neg k h d := (Nat.one_mul _).symm
    calc Wof neg k h d = 1 * Wof neg k h d := this
      _ ≤ (2 * k - 1) * Wof neg k h d := Nat.mul_le_mul_right _ (by omega)
  have hc' := hc
  obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc'
  have hmc : c.m ≤ 4 := by rcases hm' with h | ⟨_, h, _⟩ <;> omega
  have hMa : Mof neg k h d + aOf k h d ≤ Rof neg k h d := by
    rcases Bool.eq_false_or_eq_true neg with hn | hn
    · have hw := Wp_neg H hn
      subst hn; have := (MN_neg H).1; omega
    · have hw := Wp_pos H hn
      subst hn; have := (MN_pos H).1; omega
  have hP : Pn neg k h d (enc neg k h d c : Nat) = wordX k h c.m c.q c.r := by
    rcases Nat.eq_zero_or_pos c.m with h0 | h0
    · rw [Pn_enc_odd0 H c hc hi h0, h0]; rfl
    · exact Pn_enc_odd H c hc hi h0
  have hmv : c.m = 0 ∨ c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by omega
  have hRle : Rof neg k h d ≤ enc neg k h d c := by omega
  refine ⟨?_, by omega⟩
  rw [hP]
  rcases hmv with hm | hm | hm | hm | hm
  · have hF := cmp_G0 H c hc hi hm
    rw [hm]; simp only [wordX, ↓reduceIte]; omega
  · have hF := cmp_G1 H c hc hi hm
    rw [hm]; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte]; omega
  · have hF := cmp_G2 H c hc hi hm
    rw [hm]; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte]; omega
  · have hF := cmp_G3 H c hc hi hm
    rw [hm]; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte]; omega
  · have hF := cmp_G4 H c hc hi hm
    rw [hm]; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte]; omega

set_option maxHeartbeats 400000 in
/-- Row `2k-2` inside the window: same parity, and the same zero set on `[M, M+a)`. -/
theorem window_even (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 2)
    (h1 : Mof neg k h d ≤ enc neg k h d c) :
    phi neg k h d c % 2 = Pn neg k h d (enc neg k h d c : Nat) % 2 ∧
    (enc neg k h d c < Mof neg k h d + aOf k h d →
      (phi neg k h d c = 0 ↔ Pn neg k h d (enc neg k h d c : Nat) = 0)) := by
  have hv := physv H c hc
  have hdl := d_lt_a H
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have hkd1 := kd_ge H
  have hpg := pOf_gt (neg := neg) H
  have hRW := Wof_eq (neg := neg) H
  have hRn : Wof neg k h d ≤ Rof neg k h d := by
    unfold Rof
    calc Wof neg k h d = 1 * Wof neg k h d := (Nat.one_mul _).symm
      _ ≤ (2 * k - 1) * Wof neg k h d := Nat.mul_le_mul_right _ (by omega)
  have e := enc_even_row (neg := neg) (k := k) (h := h) (d := d) H c hi
  have hc' := hc
  obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc'
  have hqa : c.q + 1 = k → c.q * d + d = k * d := fun e => by rw [← e, Nat.succ_mul]
  have hqb : c.q = k → c.q * d = k * d := fun e => by rw [e]
  have hmc : c.m ≤ 4 := by rcases hm' with h | ⟨_, h, _⟩ <;> omega
  have hm1 : 1 ≤ c.m := by
    rcases Nat.eq_zero_or_pos c.m with h0 | h0
    · exfalso
      rw [h0] at e; simp only [Nat.zero_mul] at e
      rcases Bool.eq_false_or_eq_true neg with hn | hn
      · have hw := Wp_neg H hn
        subst hn; have := (MN_neg H).1; simp only [↓reduceIte] at e; omega
      · have hw := Wp_pos H hn
        subst hn; have := (MN_pos H).1; simp only [Bool.false_eq_true, ↓reduceIte] at e; omega
    · exact h0
  have hP := Pn_enc_even H c hc hi hm1
  have hmv : c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by omega
  have s1 := lB_spec k c.q
  have s3 := lY_spec k h c.q c.r
  have s4 := lG_spec k c.q
  have s7 := xi0_spec k h c.q c.r
  have s9 := lZ_spec k c.q
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    have hMN := (MN_neg H).1
    subst hn
    simp only [↓reduceIte] at e
    have hmm : c.m ≤ 3 := by
      rcases hm' with h | ⟨h, _⟩
      · exact h
      · simp at h
    rcases hmv with hm | hm | hm | hm
    · have hF := cmp_F1 H c hc hi hm
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega
    · have hF := cmp_F2 H c hc hi hm
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega
    · have hF := cmp_F3 H c hc hi hm
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega
    · omega
  · have hw := Wp_pos H hn
    have hMN := (MN_pos H).1
    subst hn
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    rcases hmv with hm | hm | hm | hm
    · have hF := cmp_F1 H c hc hi hm
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega
    · have hF := cmp_F2 H c hc hi hm
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega
    · have hF := cmp_F3 H c hc hi hm
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega
    · have hF := cmp_F4 H c hc hi hm
      have hq0 : c.q = 0 := by rcases hm' with h | ⟨_, _, h⟩ <;> omega
      rw [hm] at hP e; simp only [wordX, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte] at hP
      rw [hP]; refine ⟨?_, ?_⟩ <;> omega

end WS2Full.Hand
