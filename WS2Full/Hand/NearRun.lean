module

public import WS2Full.Hand.NearPaired

@[expose] public section

/-!
# U4f: the run of twos (v0.5 Lemma 4.3, second part)

On the base window `[A_*, A_*+p)` the letters equal `2` exactly on one run of `δ` consecutive
positions `[A_*+β, A_*+β+δ)` (`δ = h` for odd `k`, `d-h` for even `k`).
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-- Start of the run, relative to `A_*`. -/
def betaOf (neg : Bool) (k h d : Nat) : Nat :=
  if k % 2 = 1 then (if neg then 2 * aOf k h d else 3 * aOf k h d - h)
  else (if neg then h else aOf k h d - d)

theorem betaN_spec (k h d : Nat) :
    (k % 2 = 1 ∧ betaOf true k h d = 2 * aOf k h d) ∨ (k % 2 = 0 ∧ betaOf true k h d = h) := by
  unfold betaOf
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · right; simp [h0]
  · left; simp [h1]

theorem betaP_spec (k h d : Nat) :
    (k % 2 = 1 ∧ betaOf false k h d = 3 * aOf k h d - h) ∨ (k % 2 = 0 ∧ betaOf false k h d = aOf k h d - d) := by
  unfold betaOf
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · right; simp [h0]
  · left; simp [h1]

theorem deltaOf_spec (k h d : Nat) :
    (k % 2 = 1 ∧ deltaOf k h d = h) ∨ (k % 2 = 0 ∧ deltaOf k h d = d - h) := by
  unfold deltaOf
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · right; simp [h0]
  · left; simp [h1]

theorem wordAt_two (H : ParH k h d) (t : Nat) (ht : t < pOf neg k h d) :
    wordAt neg k h d t = 2 ↔ (betaOf neg k h d ≤ t ∧ t < betaOf neg k h d + deltaOf k h d) := by
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have hdl := d_lt_a H
  have hkd1 := kd_ge H
  have hpg := pOf_gt (neg := neg) H
  have hAs : Astar neg k h d = Rof neg k h d + aOf k h d := rfl
  have hRW := Wof_eq (neg := neg) H
  let n := Astar neg k h d + t
  have hn1 : Rof neg k h d ≤ n := by omega
  have hn2 : n < Rof neg k h d + Wof neg k h d := by omega
  have hrow := decode_row_odd (neg := neg) H n hn1 hn2
  have hph := phys_decode (neg := neg) H n
  have hen := enc_decode (neg := neg) H n
  have hwa : wordAt neg k h d t = wordX k h (decode neg k h d n).m (decode neg k h d n).q (decode neg k h d n).r := rfl
  have hen' : enc neg k h d (decode neg k h d n) = Astar neg k h d + t := hen
  generalize decode neg k h d n = c at hph hrow hen' hwa
  rw [hwa]
  have e := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) c hrow
  have hv := physv H c hph
  obtain ⟨hr, hq, hqk, hm', hneg⟩ := hph
  have hqa : c.q + 1 = k → c.q * d + d = k * d := fun e => by rw [← e, Nat.succ_mul]
  have hqb : c.q = k → c.q * d = k * d := fun e => by rw [e]
  have hqm1 : c.q + 1 ≤ k → c.q * d + d ≤ k * d := fun e => by
    have := Nat.mul_le_mul_right d e; rw [Nat.succ_mul] at this; exact this
  have hqm2 : c.q + 2 ≤ k → c.q * d + 2 * d ≤ k * d := fun e => by
    have := Nat.mul_le_mul_right d e; rw [Nat.add_mul] at this; omega
  have s1 := lB_spec k c.q
  have s3 := lY_spec k h c.q c.r
  have s4 := lG_spec k c.q
  have z1 := lZ_le1 k c.q
  have hmc : c.m ≤ 4 := by rcases hm' with h | ⟨_, h, _⟩ <;> omega
  have hm1 : 1 ≤ c.m := by
    rcases Nat.eq_zero_or_pos c.m with h0 | h0
    · exfalso
      rw [h0] at e; simp only [Nat.zero_mul] at e
      rcases Bool.eq_false_or_eq_true neg with hn | hn
      · subst hn; simp only [↓reduceIte] at e; omega
      · subst hn; simp only [Bool.false_eq_true, ↓reduceIte] at e; omega
    · exact h0
  have dsp := deltaOf_spec k h d
  have hmv : c.m = 1 ∨ c.m = 2 ∨ c.m = 3 ∨ c.m = 4 := by omega
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    have bsp := betaN_spec k h d
    simp only [↓reduceIte] at e
    have hmm : c.m ≤ 3 := by
      rcases hm' with h | ⟨h, _⟩
      · exact h
      · simp at h
    have hq3 := hneg rfl
    rcases hmv with hm | hm | hm | hm
    · rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, false_iff]; omega
    · rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, lZ, false_iff]; omega
    · have := hq3 hm
      rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, false_iff]; omega
    · omega
  · have hw := Wp_pos H hn
    subst hn
    have bsp := betaP_spec k h d
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    rcases hmv with hm | hm | hm | hm
    · rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, false_iff]; omega
    · rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, lZ, false_iff]; omega
    · rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, false_iff]; omega
    · rw [hm] at e ⊢; simp only [wordX, Nat.reduceEqDiff, ↓reduceIte, false_iff]; omega

theorem betaDelta_le (H : ParH k h d) : betaOf neg k h d + deltaOf k h d ≤ pOf neg k h d := by
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have hkd1 := kd_ge H
  have dsp := deltaOf_spec k h d
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    have bsp := betaN_spec k h d
    omega
  · have hw := Wp_pos H hn
    subst hn
    have bsp := betaP_spec k h d
    omega

/-- Lemma 4.3 (second part): `P x = 2` exactly on one run `[b, b+δ) mod p`, `b = A_* + β`. -/
theorem Pn_two_iff (H : ParH k h d) (x : Int) :
    Pn neg k h d x = 2 ↔
      (x - ((Astar neg k h d : Int) + (betaOf neg k h d : Int))) % (pOf neg k h d : Int) <
        (deltaOf k h d : Int) := by
  have hp := pOf_pos (neg := neg) H
  have hpI : (0 : Int) < (pOf neg k h d : Int) := by exact_mod_cast hp
  have hbd := betaDelta_le (neg := neg) H
  have hd := Int.mul_ediv_add_emod (x - (Astar neg k h d : Int)) (pOf neg k h d : Int)
  have ht0 := Int.emod_nonneg (x - (Astar neg k h d : Int)) (Int.ne_of_gt hpI)
  have htp := Int.emod_lt_of_pos (x - (Astar neg k h d : Int)) hpI
  have hPn : Pn neg k h d x = wordAt neg k h d ((x - (Astar neg k h d : Int)) % (pOf neg k h d : Int)).toNat := rfl
  generalize (x - (Astar neg k h d : Int)) / (pOf neg k h d : Int) = j at hd
  generalize hT : (x - (Astar neg k h d : Int)) % (pOf neg k h d : Int) = t at hd ht0 htp hPn
  obtain ⟨t', rfl⟩ : ∃ t' : Nat, t = (t' : Int) := ⟨t.toNat, by omega⟩
  rw [hPn, Int.toNat_natCast, wordAt_two H t' (by omega)]
  have hx : x - ((Astar neg k h d : Int) + (betaOf neg k h d : Int)) =
      ((t' : Int) - (betaOf neg k h d : Int)) + (pOf neg k h d : Int) * j := by omega
  rw [hx, Int.add_mul_emod_self_left]
  by_cases hb : betaOf neg k h d ≤ t'
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have e2 := Int.add_mul_emod_self_left ((t' : Int) - (betaOf neg k h d : Int)) (pOf neg k h d : Int) 1
    rw [← e2, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

end WS2Full.Hand
