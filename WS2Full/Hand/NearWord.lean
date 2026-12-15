module

public import WS2Full.Hand.NearCompare
public import WS2Full.Hand.Capture

@[expose] public section

/-!
# U4c: the static word `P` on cells (v0.5 §4.2, Lemma 4.3 setup)

`P = Pn` is the `p`-periodic word with `P[A_*, A_*+p) = Word_ε` (eq. `eq:near-word`): the letters of
components `1, 2, 3, (4)` of row `2k-1`.  Here:
* `Pn_enc_odd` : letters at the cells of row `2k-1`, components `1..4`;
* `Pn_enc_odd0`: the cells of component `0` of row `2k-1` read `C_0` (the last `a` letters of the word);
* `Pn_enc_even`: the cells of row `2k-2`, component `m ≥ 1`, read the letter of component `m-1`
  ("adding `p = W - a` advances one row and drops one component").
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem Pn_period (neg : Bool) (k h d : Nat) (x : Int) :
    Pn neg k h d (x + (pOf neg k h d : Int)) = Pn neg k h d x := by
  unfold Pn
  have : x + (pOf neg k h d : Int) - (Astar neg k h d : Int) =
      (x - (Astar neg k h d : Int)) + (pOf neg k h d : Int) := by omega
  rw [this, Int.add_emod_right]

/-- Explicit forms: `W = 4a ∓ d`, `p = 3a ∓ d`. -/
theorem Wp_neg (H : ParH k h d) (hn : neg = true) :
    Wof neg k h d + d = 4 * aOf k h d ∧ pOf neg k h d + d = 3 * aOf k h d := by
  have : d ≤ aOf k h d := by have := kd_ge H; unfold aOf; omega
  subst hn; unfold pOf Wof; simp only [↓reduceIte, true_and]; omega

theorem Wp_pos (H : ParH k h d) (hn : neg = false) :
    Wof neg k h d = 4 * aOf k h d + d ∧ pOf neg k h d = 3 * aOf k h d + d := by
  subst hn; unfold pOf Wof; simp only [Bool.false_eq_true, ↓reduceIte, true_and]; omega

theorem d_lt_a (H : ParH k h d) : d < aOf k h d := by
  have := kd_ge H; have := H.2.1; unfold aOf; omega

theorem Pn_nat (H : ParH k h d) (n : Nat) (h1 : Astar neg k h d ≤ n) (h2 : n < Astar neg k h d + pOf neg k h d) :
    Pn neg k h d (n : Int) = wordX k h (decode neg k h d n).m (decode neg k h d n).q (decode neg k h d n).r := by
  unfold Pn wordAt
  have hp := pOf_pos (neg := neg) H
  have e : ((n : Int) - (Astar neg k h d : Int)) % (pOf neg k h d : Int) = ((n - Astar neg k h d : Nat) : Int) := by
    have : ((n : Int) - (Astar neg k h d : Int)) = ((n - Astar neg k h d : Nat) : Int) := by omega
    rw [this]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [e, Int.toNat_natCast]
  have : Astar neg k h d + (n - Astar neg k h d) = n := by omega
  rw [this]

/-- The `y`-coordinate of a physical cell is below `a`; for `neg`, quarter `3` forces `y + d < a`. -/
theorem enc_odd_window (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 1)
    (hm : 1 ≤ c.m) :
    Astar neg k h d ≤ enc neg k h d c ∧ enc neg k h d c < Astar neg k h d + pOf neg k h d := by
  have hv := physv H c hc
  have hA := Astar_add_p (neg := neg) H
  have hR := Rof_add_W (neg := neg) H
  have e := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) c hi
  have hAs : Astar neg k h d = Rof neg k h d + aOf k h d := rfl
  have hdl := d_lt_a H
  obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
  have hcases : c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by omega
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    simp only [↓reduceIte] at e
    have hrp : Rof true k h d + Wof true k h d = 2 * k * Wof true k h d := hR
    rcases hcases with h1 | h1 | h1 | h1
    · rw [e, h1]; omega
    · rw [e, h1]; omega
    · have hq1 := hneg rfl (by omega)
      have hd1 := qd_ge c.q d hq1
      rw [e, h1]; omega
    · simp only [Bool.true_eq_false, false_and, or_false] at hm'; omega
  · have hw := Wp_pos H hn
    subst hn
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    rcases hcases with h1 | h1 | h1 | h1
    · rw [e, h1]; omega
    · rw [e, h1]; omega
    · rw [e, h1]; omega
    · have hq0 : c.q = 0 := by
        rcases hm' with h3 | ⟨_, _, h5⟩ <;> omega
      rw [hq0] at e
      rw [e, h1]; simp only [Nat.zero_mul] ; omega

/-- Component `m ≥ 1` of row `2k-1` reads the letter `wordX` (`Y`, `Z`, `G`, extra ones). -/
theorem Pn_enc_odd (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 1)
    (hm : 1 ≤ c.m) : Pn neg k h d (enc neg k h d c : Nat) = wordX k h c.m c.q c.r := by
  obtain ⟨h1, h2⟩ := enc_odd_window H c hc hi hm
  rw [Pn_nat H _ h1 h2, decode_enc H c hc]

theorem Pn_shift (H : ParH k h d) (n : Nat) :
    Pn neg k h d (n : Int) = Pn neg k h d ((n + pOf neg k h d : Nat) : Int) := by
  have := Pn_period neg k h d (n : Int)
  rw [← this]; push_cast; rfl

theorem succ_mul_eq (q d : Nat) : (q + 1) * d = q * d + d := Nat.succ_mul q d

theorem phys_of {i m q r : Nat} (hr : r < d) (hq : q ≤ k) (hqk : q = k → r < h)
    (hm : m ≤ 3 ∨ (neg = false ∧ m = 4 ∧ q = 0)) (hn : neg = true → m = 3 → 1 ≤ q) :
    Phys neg k h d ⟨i, m, q, r⟩ := ⟨hr, hq, hqk, hm, hn⟩

/-- Component `0` of row `2k-1` reads `C_0` (the last `a` letters of the word). -/
theorem Pn_enc_odd0 (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 1)
    (hm : c.m = 0) : Pn neg k h d (enc neg k h d c : Nat) = lC0 k h c.q c.r := by
  have hv := physv H c hc
  have hdl := d_lt_a H
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  obtain ⟨c1, hP1, hi1, hm1, he1, hw1⟩ : ∃ c1 : Cell, Phys neg k h d c1 ∧ c1.i = 2 * k - 1 ∧ 1 ≤ c1.m ∧
      enc neg k h d c + pOf neg k h d = enc neg k h d c1 ∧ wordX k h c1.m c1.q c1.r = lC0 k h c.q c.r := by
    obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
    have e0 := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) c hi
    rw [hm] at e0
    by_cases hj : JC k h c.q c.r
    · have hq1 : c.q + 1 ≤ k := by unfold JC at hj; omega
      have hqr1 : c.q + 1 = k → c.r < h := by unfold JC at hj; omega
      have hvv := vlt H (c.q + 1) c.r hr hq1 hqr1
      have hsm := succ_mul_eq c.q d
      refine ⟨⟨2 * k - 1, 3, c.q + 1, c.r⟩, phys_of hr hq1 hqr1 (Or.inl (by omega)) (fun _ _ => by omega),
        rfl, by dsimp only; omega, ?_, ?_⟩
      · have e1 := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) ⟨2 * k - 1, 3, c.q + 1, c.r⟩ rfl
        rcases Bool.eq_false_or_eq_true neg with hn | hn
        · have hw := Wp_neg H hn
          subst hn
          simp only [↓reduceIte] at e0 e1
          omega
        · have hw := Wp_pos H hn
          subst hn
          simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1
          omega
      · simp only [wordX, lC0, hj, if_true]; simp
    · have hj' : c.q = k ∨ (c.q + 1 = k ∧ h ≤ c.r) := by unfold JC at hj; omega
      have hsm : c.q + 1 = k → c.q * d + d = k * d := by
        intro e; rw [← e, succ_mul_eq]
      have hsm2 : c.q = k → c.q * d = k * d := by intro e; rw [e]
      obtain ⟨r', hr'd, hr'e⟩ : ∃ r', r' < d ∧ ((r' + h = c.r + d ∧ c.q = k) ∨ (r' + h = c.r ∧ c.q + 1 = k)) := by
        rcases hj' with e | ⟨e1, e2⟩
        · exact ⟨c.r + d - h, by have := hqk e; omega, Or.inl ⟨by have := hqk e; omega, e⟩⟩
        · exact ⟨c.r - h, by omega, Or.inr ⟨by omega, e1⟩⟩
      have hphys : Phys neg k h d ⟨2 * k - 1, (if neg then 2 else 4), 0, r'⟩ := by
        refine phys_of hr'd (by omega) (fun e => by omega) ?_ ?_
        · cases neg
          · exact Or.inr ⟨rfl, rfl, rfl⟩
          · exact Or.inl (by decide)
        · intro hn; cases neg
          · simp at hn
          · intro e; simp at e
      refine ⟨⟨2 * k - 1, (if neg then 2 else 4), 0, r'⟩, hphys, rfl, by dsimp only; split <;> omega, ?_, ?_⟩
      · have e1 := enc_odd_row (neg := neg) (k := k) (h := h) (d := d)
          ⟨2 * k - 1, (if neg then 2 else 4), 0, r'⟩ rfl
        rcases Bool.eq_false_or_eq_true neg with hn | hn
        · have hw := Wp_neg H hn
          subst hn
          simp only [↓reduceIte] at e0 e1 ⊢
          rcases hr'e with ⟨x1, x2⟩ | ⟨x1, x2⟩
          · have := hqk x2; have := hsm2 x2; omega
          · have := hsm x2; omega
        · have hw := Wp_pos H hn
          subst hn
          simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1 ⊢
          rcases hr'e with ⟨x1, x2⟩ | ⟨x1, x2⟩
          · have := hqk x2; have := hsm2 x2; omega
          · have := hsm x2; omega
      · cases neg
        · simp [wordX, lC0, hj]
        · simp [wordX, lC0, hj, lZ, lB]
  rw [Pn_shift H, he1, Pn_enc_odd H c1 hP1 hi1 hm1, hw1]

theorem row_even_add (H : ParH k h d) :
    (2 * k - 2) * Wof neg k h d + Wof neg k h d = Rof neg k h d := by
  unfold Rof
  have hk := H.1
  have : (2 * k - 2) * Wof neg k h d + Wof neg k h d = (2 * k - 2 + 1) * Wof neg k h d := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [this]; congr 1; omega

/-- Row `2k-2`, component `m ≥ 1` reads the letter of component `m-1` of the word. -/
theorem Pn_enc_even (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 2)
    (hm : 1 ≤ c.m) : Pn neg k h d (enc neg k h d c : Nat) = wordX k h (c.m - 1) c.q c.r := by
  have hk := H.1
  have hrow := row_even_add (neg := neg) H
  have hW := Wof_eq (neg := neg) H
  have hpO : pOf neg k h d = Wof neg k h d - aOf k h d := rfl
  have hpg := pOf_gt (neg := neg) H
  have hP1 : Phys neg k h d ⟨2 * k - 1, c.m - 1, c.q, c.r⟩ := by
    obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
    refine phys_of hr hq hqk ?_ ?_
    · rcases hm' with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · intro hn h3
      rcases hm' with h1 | ⟨h1, h2, h3'⟩
      · omega
      · rw [hn] at h1; simp at h1
  have he : enc neg k h d c + pOf neg k h d = enc neg k h d ⟨2 * k - 1, c.m - 1, c.q, c.r⟩ := by
    unfold enc
    dsimp only
    rw [hi]
    have hcm : (c.m - 1) * aOf k h d + aOf k h d = c.m * aOf k h d := by
      have : (c.m - 1) * aOf k h d + aOf k h d = (c.m - 1 + 1) * aOf k h d := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [this]; congr 1; omega
    unfold Rof at hrow
    omega
  rw [Pn_shift H, he]
  by_cases h0 : c.m - 1 = 0
  · rw [Pn_enc_odd0 H _ hP1 rfl h0, h0]; rfl
  · rw [Pn_enc_odd H _ hP1 rfl (by show 1 ≤ c.m - 1; omega)]

/-- Letter after the carry `v ↦ v + d - a` of the wrap `v' = T + r` (a cell of component `1`). -/
def lYc (k h d r : Nat) : Nat :=
  if h + r < d then lY k h (k - 1) (h + r) else lY k h k (h + r - d)

/-- The letter `a` places to the right of the letter `wordX m q r`, `1 ≤ m`
(wrapping around the period `p = W - a`). -/
def nextLetter (neg : Bool) (k h d m q r : Nat) : Nat :=
  if neg then
    (if m = 1 then wordX k h 2 q r
     else if m = 2 then (if q = 0 then lYc k h d r else wordX k h 3 q r)
     else lY k h (q - 1) r)
  else
    (if m ≤ 2 then wordX k h (m + 1) q r
     else if m = 3 then (if q = 0 then 1 else lY k h (q - 1) r)
     else lYc k h d r)

/-- Left neighbour: component `m - 1` of the same row. -/
theorem Pn_left (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 1)
    (hm : 1 ≤ c.m) :
    Pn neg k h d ((enc neg k h d c : Nat) - (aOf k h d : Int)) = wordX k h (c.m - 1) c.q c.r := by
  have hP1 : Phys neg k h d ⟨2 * k - 1, c.m - 1, c.q, c.r⟩ := by
    obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
    refine phys_of hr hq hqk ?_ ?_
    · rcases hm' with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · intro hn h3
      rcases hm' with h1 | ⟨h1, h2, h3'⟩
      · omega
      · rw [hn] at h1; simp at h1
  have he : enc neg k h d ⟨2 * k - 1, c.m - 1, c.q, c.r⟩ + aOf k h d = enc neg k h d c := by
    unfold enc
    dsimp only
    rw [hi]
    have hcm : (c.m - 1) * aOf k h d + aOf k h d = c.m * aOf k h d := by
      have : (c.m - 1) * aOf k h d + aOf k h d = (c.m - 1 + 1) * aOf k h d := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [this]; congr 1; omega
    omega
  have : ((enc neg k h d c : Nat) : Int) - (aOf k h d : Int) =
      ((enc neg k h d ⟨2 * k - 1, c.m - 1, c.q, c.r⟩ : Nat) : Int) := by omega
  rw [this]
  by_cases h0 : c.m - 1 = 0
  · rw [Pn_enc_odd0 H _ hP1 rfl h0, h0]; rfl
  · rw [Pn_enc_odd H _ hP1 rfl (by show 1 ≤ c.m - 1; omega)]

theorem Pn_wrap (H : ParH k h d) (n : Nat) (c1 : Cell) (hP1 : Phys neg k h d c1) (hi1 : c1.i = 2 * k - 1)
    (hm1 : 1 ≤ c1.m) (he : enc neg k h d c1 + pOf neg k h d = n) :
    Pn neg k h d (n : Int) = wordX k h c1.m c1.q c1.r := by
  rw [← he, ← Pn_shift H, Pn_enc_odd H c1 hP1 hi1 hm1]

/-- Right neighbour. -/
theorem Pn_right (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 1)
    (hm : 1 ≤ c.m) :
    Pn neg k h d ((enc neg k h d c : Nat) + (aOf k h d : Int)) = nextLetter neg k h d c.m c.q c.r := by
  have hv := physv H c hc
  have hdl := d_lt_a H
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have hA : (enc neg k h d c : Int) + (aOf k h d : Int) = ((enc neg k h d c + aOf k h d : Nat) : Int) := by
    push_cast; rfl
  rw [hA]
  have e0 := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) c hi
  obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
  have hkd : (k - 1) * d + d = k * d := by
    have : (k - 1 + 1) * d = (k - 1) * d + d := Nat.succ_mul _ _
    rw [← this]; congr 1; omega
  have hqd : 1 ≤ c.q → (c.q - 1) * d + d = c.q * d := by
    intro h1
    have : (c.q - 1 + 1) * d = (c.q - 1) * d + d := Nat.succ_mul _ _
    rw [← this]; congr 1; omega
  have valid : ∀ m' : Nat, m' = c.m + 1 → Phys neg k h d ⟨2 * k - 1, m', c.q, c.r⟩ →
      Pn neg k h d ((enc neg k h d c + aOf k h d : Nat) : Int) = wordX k h m' c.q c.r := by
    intro m' hm'e hP
    have := Pn_enc_odd H ⟨2 * k - 1, m', c.q, c.r⟩ hP rfl (by show 1 ≤ m'; omega)
    have e : enc neg k h d c + aOf k h d = enc neg k h d ⟨2 * k - 1, m', c.q, c.r⟩ := by
      unfold enc; dsimp only; rw [hi, hm'e]
      have : (c.m + 1) * aOf k h d = c.m * aOf k h d + aOf k h d := Nat.succ_mul _ _
      omega
    rw [e]; exact this
  have wrap : ∀ c1 : Cell, Phys neg k h d c1 → c1.i = 2 * k - 1 → 1 ≤ c1.m →
      enc neg k h d c1 + pOf neg k h d = enc neg k h d c + aOf k h d →
      Pn neg k h d ((enc neg k h d c + aOf k h d : Nat) : Int) = wordX k h c1.m c1.q c1.r :=
    fun c1 hP hi1 hm1 he => Pn_wrap H _ c1 hP hi1 hm1 he
  -- the wrap `v ↦ T + r` landing in component 1
  have wrapY : (∀ c1 : Cell, Phys neg k h d c1 → c1.i = 2 * k - 1 → 1 ≤ c1.m →
      enc neg k h d c1 + pOf neg k h d = enc neg k h d c + aOf k h d →
      Pn neg k h d ((enc neg k h d c + aOf k h d : Nat) : Int) = wordX k h c1.m c1.q c1.r) := wrap
  unfold nextLetter
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    simp only [↓reduceIte]
    simp only [↓reduceIte] at e0
    have hm3 : c.m = 1 ∨ c.m = 2 ∨ c.m = 3 := by
      simp only [Bool.true_eq_false, false_and, or_false] at hm'; omega
    rcases hm3 with h1 | h1 | h1
    · rw [if_pos h1]
      have := valid 2 (by omega) (phys_of hr hq hqk (Or.inl (by decide)) (fun _ h' => absurd h' (by decide)))
      rw [this]
    · rw [if_neg (by omega), if_pos h1]
      by_cases hq0 : c.q = 0
      · rw [if_pos hq0]
        unfold lYc
        by_cases hhr : h + c.r < d
        · rw [if_pos hhr]
          have := wrap ⟨2 * k - 1, 1, k - 1, h + c.r⟩
            (phys_of hhr (by omega) (fun e => by omega) (Or.inl (by decide)) (fun _ h' => absurd h' (by decide)))
            rfl (Nat.le_refl 1) (by
              have e1 := enc_odd_row (neg := true) (k := k) (h := h) (d := d) ⟨2 * k - 1, 1, k - 1, h + c.r⟩ rfl
              simp only [↓reduceIte] at e1
              simp only [hq0, h1, Nat.zero_mul] at e0 e1
              omega)
          rw [this]; rfl
        · rw [if_neg hhr]
          have := wrap ⟨2 * k - 1, 1, k, h + c.r - d⟩
            (phys_of (by omega) (by omega) (fun e => by omega) (Or.inl (by decide)) (fun _ h' => absurd h' (by decide)))
            rfl (Nat.le_refl 1) (by
              have e1 := enc_odd_row (neg := true) (k := k) (h := h) (d := d) ⟨2 * k - 1, 1, k, h + c.r - d⟩ rfl
              simp only [↓reduceIte] at e1
              simp only [hq0, h1, Nat.zero_mul] at e0 e1
              omega)
          rw [this]; rfl
      · rw [if_neg hq0]
        have := valid 3 (by omega) (phys_of hr hq hqk (Or.inl (by decide)) (fun _ _ => by omega))
        rw [this]
    · rw [if_neg (by omega), if_neg (by omega)]
      have hq1 := hneg rfl h1
      have hqd' := hqd hq1
      have := wrap ⟨2 * k - 1, 1, c.q - 1, c.r⟩
        (phys_of hr (by omega) (fun e => by omega) (Or.inl (by decide)) (fun _ h' => absurd h' (by decide)))
        rfl (Nat.le_refl 1) (by
          have e1 := enc_odd_row (neg := true) (k := k) (h := h) (d := d) ⟨2 * k - 1, 1, c.q - 1, c.r⟩ rfl
          simp only [↓reduceIte] at e1
          simp only [h1] at e0
          omega)
      rw [this]; rfl
  · have hw := Wp_pos H hn
    subst hn
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte] at e0
    have hm4 : c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by
      rcases hm' with h1 | ⟨_, h1, _⟩ <;> omega
    rcases hm4 with h1 | h1 | h1 | h1
    · rw [if_pos (by omega)]
      have := valid 2 (by omega) (phys_of hr hq hqk (Or.inl (by decide)) (fun h' => by simp at h'))
      rw [this, h1]
    · rw [if_pos (by omega)]
      have := valid 3 (by omega) (phys_of hr hq hqk (Or.inl (by decide)) (fun h' => by simp at h'))
      rw [this, h1]
    · rw [if_neg (by omega), if_pos h1]
      by_cases hq0 : c.q = 0
      · rw [if_pos hq0]
        have := valid 4 (by omega) (phys_of hr hq hqk (Or.inr ⟨rfl, rfl, hq0⟩) (fun h' => by simp at h'))
        rw [this]; rfl
      · rw [if_neg hq0]
        have hq1 : 1 ≤ c.q := by omega
        have hqd' := hqd hq1
        have := wrap ⟨2 * k - 1, 1, c.q - 1, c.r⟩
          (phys_of hr (by omega) (fun e => by omega) (Or.inl (by decide)) (fun h' => by simp at h'))
          rfl (Nat.le_refl 1) (by
            have e1 := enc_odd_row (neg := false) (k := k) (h := h) (d := d) ⟨2 * k - 1, 1, c.q - 1, c.r⟩ rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at e1
            simp only [h1] at e0
            omega)
        rw [this]; rfl
    · rw [if_neg (by omega), if_neg (by omega)]
      have hq0 : c.q = 0 := by rcases hm' with h2 | ⟨_, _, h2⟩ <;> omega
      unfold lYc
      by_cases hhr : h + c.r < d
      · rw [if_pos hhr]
        have := wrap ⟨2 * k - 1, 1, k - 1, h + c.r⟩
          (phys_of hhr (by omega) (fun e => by omega) (Or.inl (by decide)) (fun h' => by simp at h'))
          rfl (Nat.le_refl 1) (by
            have e1 := enc_odd_row (neg := false) (k := k) (h := h) (d := d) ⟨2 * k - 1, 1, k - 1, h + c.r⟩ rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at e1
            simp only [hq0, h1, Nat.zero_mul] at e0 e1
            omega)
        rw [this]; rfl
      · rw [if_neg hhr]
        have := wrap ⟨2 * k - 1, 1, k, h + c.r - d⟩
          (phys_of (by omega) (by omega) (fun e => by omega) (Or.inl (by decide)) (fun h' => by simp at h'))
          rfl (Nat.le_refl 1) (by
            have e1 := enc_odd_row (neg := false) (k := k) (h := h) (d := d) ⟨2 * k - 1, 1, k, h + c.r - d⟩ rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at e1
            simp only [hq0, h1, Nat.zero_mul] at e0 e1
            omega)
        rw [this]; rfl

end WS2Full.Hand
