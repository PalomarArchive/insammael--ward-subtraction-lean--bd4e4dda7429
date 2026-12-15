module

public import WS2Full.Hand.NearWindow

@[expose] public section

/-!
# U4e: the static word is paired (v0.5 Lemma 4.3, first part)

For a base cell `c = (2k-1, m, q, r)`, `1 ≤ m ≤ 4`, the letters at `x - a`, `x`, `x + a` of `P` are
`u = wordX (m-1)`, `w = wordX m`, `v = nextLetter m` (`NearWord`).  The identities
`w = mex {u, v}` and `w = 1 ↔ u = 0` are finite identities between the letters `B, Y, Z, G, C_0`.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem mex_pair_le2 (u v w : Nat) (hw : w ≤ 2) :
    mex [u, v] = w ↔ (w ≠ u ∧ w ≠ v ∧ (0 < w → u = 0 ∨ v = 0) ∧ (1 < w → u = 1 ∨ v = 1)) := by
  rw [mex_eq_iff]
  have hq : (∀ j, j < w → j ∈ [u, v]) ↔ ((0 < w → u = 0 ∨ v = 0) ∧ (1 < w → u = 1 ∨ v = 1)) := by
    constructor
    · intro h
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · have := h 0 h0; simp at this; omega
      · have := h 1 h1; simp at this; omega
    · intro ⟨h0, h1⟩ j hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · have := h0 hj; simp; omega
      · have := h1 hj; simp; omega
  rw [hq]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by omega, by omega, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨by omega, by omega⟩, c⟩

theorem lB_le1 (k q : Nat) : lB k q ≤ 1 := by unfold lB; split <;> omega
theorem lY_le2 (k h q r : Nat) : lY k h q r ≤ 2 := by
  have := lB_le1 k q; unfold lY; split <;> omega
theorem lZ_le1 (k q : Nat) : lZ k q ≤ 1 := by unfold lZ; omega
theorem lG_le2 (k q : Nat) : lG k q ≤ 2 := by
  have := lB_spec k q; unfold lG; split <;> omega
theorem lC0_le2 (k h q r : Nat) : lC0 k h q r ≤ 2 := by
  have := lG_le2 k (q + 1); unfold lC0; split <;> omega

/-- The pair identities for letters, negative sign (`ε = -1`): components `1, 2, 3`. -/
theorem letters_neg (H : ParH k h d) (m q r : Nat) (hr : r < d) (hq : q ≤ k) (hqk : q = k → r < h)
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (hq3 : m = 3 → 1 ≤ q) :
    wordX k h m q r = mex [wordX k h (m - 1) q r, nextLetter true k h d m q r] ∧
    (wordX k h m q r = 1 ↔ wordX k h (m - 1) q r = 0) := by
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have s1 := lB_spec k q
  have s2 := lB_spec k (q + 1)
  have s3 := lY_spec k h q r
  have s4 := lG_spec k q
  have s5 := lG_spec k (q + 1)
  have s6 := lC0_spec k h q r
  have s9 := lZ_spec k q
  have b1 := lB_le1 k q
  have b2 := lB_le1 k (q + 1)
  have hmv : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmv with rfl | rfl | rfl
  · simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
    · omega
  · simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte]
      subst hq0
      unfold lYc
      by_cases hhr : h + r < d
      · simp only [hhr, ↓reduceIte]
        have t1 := lY_spec k h (k - 1) (h + r)
        have t2 := lB_spec k (k - 1)
        clear s2 s4 s5 s6 b2
        refine ⟨?_, ?_⟩
        · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
        · omega
      · simp only [hhr, ↓reduceIte]
        have t3 := lY_spec k h k (h + r - d)
        have t4 := lB_spec k k
        clear s2 s4 s5 s6 b2
        refine ⟨?_, ?_⟩
        · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
        · omega
    · simp only [hq0, ↓reduceIte]
      clear s2 s5 s6 b2
      refine ⟨?_, ?_⟩
      · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
      · omega
  · simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]
    have hq1 := hq3 rfl
    have t1 := lY_spec k h (q - 1) r
    have t2 := lB_spec k (q - 1)
    have t3 := lB_le1 k (q - 1)
    clear s2 s3 s5 s6 b2
    refine ⟨?_, ?_⟩
    · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
    · omega

/-- The pair identities for letters, positive sign (`ε = +1`): components `1, 2, 3, 4`. -/
theorem letters_pos (H : ParH k h d) (m q r : Nat) (hr : r < d) (hq : q ≤ k) (hqk : q = k → r < h)
    (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hq4 : m = 4 → q = 0) :
    wordX k h m q r = mex [wordX k h (m - 1) q r, nextLetter false k h d m q r] ∧
    (wordX k h m q r = 1 ↔ wordX k h (m - 1) q r = 0) := by
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have hmv : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hmv with rfl | rfl | rfl | rfl
  · have s1 := lB_spec k q
    have s2 := lB_spec k (q + 1)
    have s3 := lY_spec k h q r
    have s5 := lG_spec k (q + 1)
    have s6 := lC0_spec k h q r
    have s9 := lZ_spec k q
    have b1 := lB_le1 k q
    have b2 := lB_le1 k (q + 1)
    simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true, true_iff]
    refine ⟨?_, ?_⟩
    · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
    · omega
  · have s1 := lB_spec k q
    have s3 := lY_spec k h q r
    have s4 := lG_spec k q
    have s9 := lZ_spec k q
    have b1 := lB_le1 k q
    simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true, true_iff]
    refine ⟨?_, ?_⟩
    · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
    · omega
  · have s1 := lB_spec k q
    have s4 := lG_spec k q
    have s9 := lZ_spec k q
    have b1 := lB_le1 k q
    simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true, true_iff]
    by_cases hq0 : q = 0
    · subst hq0
      simp only [↓reduceIte, true_iff]
      refine ⟨?_, ?_⟩
      · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
      · omega
    · simp only [hq0, ↓reduceIte]
      have t1 := lY_spec k h (q - 1) r
      have t2 := lB_spec k (q - 1)
      have t3 := lB_le1 k (q - 1)
      refine ⟨?_, ?_⟩
      · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
      · omega
  · have hq0 := hq4 rfl
    subst hq0
    have s4 := lG_spec k 0
    have s1 := lB_spec k 0
    simp only [wordX, nextLetter, Nat.reduceSub, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true, true_iff]
    unfold lYc
    by_cases hhr : h + r < d
    · simp only [hhr, ↓reduceIte]
      have t1 := lY_spec k h (k - 1) (h + r)
      have t2 := lB_spec k (k - 1)
      refine ⟨?_, ?_⟩
      · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
      · omega
    · simp only [hhr, ↓reduceIte]
      have t3 := lY_spec k h k (h + r - d)
      have t4 := lB_spec k k
      refine ⟨?_, ?_⟩
      · rw [eq_comm, mex_pair_le2 _ _ _ (by omega)]; omega
      · omega

theorem decode_row_odd (H : ParH k h d) (n : Nat) (h1 : Rof neg k h d ≤ n) (h2 : n < Rof neg k h d + Wof neg k h d) :
    (decode neg k h d n).i = 2 * k - 1 := by
  have hk := H.1
  have hW : 0 < Wof neg k h d := by
    have := Wof_eq (neg := neg) H; have := pOf_gt (neg := neg) H; omega
  show n / Wof neg k h d = 2 * k - 1
  have e : (2 * k - 1 + 1) * Wof neg k h d = Rof neg k h d + Wof neg k h d := by
    unfold Rof; rw [Nat.add_mul, Nat.one_mul]
  exact Nat.div_eq_of_lt_le (by unfold Rof at h1; exact h1) (by rw [e]; exact h2)

/-- Every integer position is a translate by a multiple of `p` of a base cell
(row `2k-1`, components `1..4`). -/
theorem base_cell (H : ParH k h d) (x : Int) :
    ∃ (c : Cell) (j : Int), Phys neg k h d c ∧ c.i = 2 * k - 1 ∧ 1 ≤ c.m ∧
      x = (enc neg k h d c : Int) + (pOf neg k h d : Int) * j := by
  have hp := pOf_pos (neg := neg) H
  have hpI : (0 : Int) < (pOf neg k h d : Int) := by exact_mod_cast hp
  have hA := Astar_add_p (neg := neg) H
  have hR := Rof_add_W (neg := neg) H
  have hRW := Wof_eq (neg := neg) H
  have hAs : Astar neg k h d = Rof neg k h d + aOf k h d := rfl
  have hd := Int.mul_ediv_add_emod (x - (Astar neg k h d : Int)) (pOf neg k h d : Int)
  have ht0 := Int.emod_nonneg (x - (Astar neg k h d : Int)) (Int.ne_of_gt hpI)
  have htp := Int.emod_lt_of_pos (x - (Astar neg k h d : Int)) hpI
  generalize (x - (Astar neg k h d : Int)) / (pOf neg k h d : Int) = j at hd
  generalize (x - (Astar neg k h d : Int)) % (pOf neg k h d : Int) = t at hd ht0 htp
  obtain ⟨t', rfl⟩ : ∃ t' : Nat, t = (t' : Int) := ⟨t.toNat, by omega⟩
  have ht'p : t' < pOf neg k h d := by omega
  let n := Astar neg k h d + t'
  have hn1 : Rof neg k h d ≤ n := by omega
  have hn2 : n < Rof neg k h d + Wof neg k h d := by omega
  have hrow := decode_row_odd (neg := neg) H n hn1 hn2
  have hph := phys_decode (neg := neg) H n
  have hen := enc_decode (neg := neg) H n
  refine ⟨decode neg k h d n, j, hph, hrow, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (decode neg k h d n).m with h0 | h0
    · exfalso
      have e := enc_odd_row (neg := neg) (k := k) (h := h) (d := d) (decode neg k h d n) hrow
      rw [h0] at e
      have hv := physv H _ hph
      have hdl := d_lt_a H
      rcases Bool.eq_false_or_eq_true neg with hn | hn
      · subst hn; simp only [↓reduceIte, Nat.zero_mul] at e; omega
      · subst hn; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul] at e; omega
    · exact h0
  · rw [hen]; push_cast; omega

theorem letters_cell (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hm1 : 1 ≤ c.m) :
    wordX k h c.m c.q c.r = mex [wordX k h (c.m - 1) c.q c.r, nextLetter neg k h d c.m c.q c.r] ∧
    (wordX k h c.m c.q c.r = 1 ↔ wordX k h (c.m - 1) c.q c.r = 0) := by
  obtain ⟨hr, hq, hqk, hm', hneg⟩ := hc
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · subst hn
    have hm3 : c.m ≤ 3 := by
      rcases hm' with h | ⟨h, _⟩
      · exact h
      · simp at h
    exact letters_neg H c.m c.q c.r hr hq hqk hm1 hm3 (hneg rfl)
  · subst hn
    have hm4 : c.m ≤ 4 := by rcases hm' with h | ⟨_, h, _⟩ <;> omega
    have hq4 : c.m = 4 → c.q = 0 := by
      intro h4; rcases hm' with h | ⟨_, _, h⟩ <;> omega
    exact letters_pos H c.m c.q c.r hr hq hqk hm1 hm4 hq4

/-- Lemma 4.3 (first part): the static word `P` is a paired `p`-periodic word. -/
theorem near_paired (H : ParH k h d) : Paired (aOf k h d) (pOf neg k h d) (Pn neg k h d) := by
  refine ⟨fun x => Pn_period neg k h d x, ?_, ?_⟩
  · intro x
    obtain ⟨c, j, hc, hi, hm, rfl⟩ := base_cell (neg := neg) H x
    have hper := fun x => Pn_period neg k h d x
    have e0 := period_mul_of hper (enc neg k h d c : Int) j
    have e1 := period_mul_of hper ((enc neg k h d c : Int) - (aOf k h d : Int)) j
    have e2 := period_mul_of hper ((enc neg k h d c : Int) + (aOf k h d : Int)) j
    have r1 : (enc neg k h d c : Int) + (pOf neg k h d : Int) * j - (aOf k h d : Int) =
        ((enc neg k h d c : Int) - (aOf k h d : Int)) + (pOf neg k h d : Int) * j := by omega
    have r2 : (enc neg k h d c : Int) + (pOf neg k h d : Int) * j + (aOf k h d : Int) =
        ((enc neg k h d c : Int) + (aOf k h d : Int)) + (pOf neg k h d : Int) * j := by omega
    rw [r1, r2, e0, e1, e2, Pn_enc_odd H c hc hi hm, Pn_left H c hc hi hm, Pn_right H c hc hi hm]
    exact (letters_cell H c hc hm).1
  · intro x
    obtain ⟨c, j, hc, hi, hm, rfl⟩ := base_cell (neg := neg) H x
    have hper := fun x => Pn_period neg k h d x
    have e0 := period_mul_of hper (enc neg k h d c : Int) j
    have e1 := period_mul_of hper ((enc neg k h d c : Int) - (aOf k h d : Int)) j
    have r1 : (enc neg k h d c : Int) + (pOf neg k h d : Int) * j - (aOf k h d : Int) =
        ((enc neg k h d c : Int) - (aOf k h d : Int)) + (pOf neg k h d : Int) * j := by omega
    rw [r1, e0, e1, Pn_enc_odd H c hc hi hm, Pn_left H c hc hi hm]
    exact (letters_cell H c hc hm).2

end WS2Full.Hand
