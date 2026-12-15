module

public import WS2Full.Out.Defs

@[expose] public section

/-! # M3: the two-move baseline `T_p = {a, p-a}` (Lemma 3.1) -/

namespace WS2Full
namespace Out

private theorem tm_m11 : mex [1, 1] = 0 := (mex_eq_iff _ _).2 ⟨by simp, by intro k hk; omega⟩
private theorem tm_m21 : mex [2, 1] = 0 := (mex_eq_iff _ _).2 ⟨by simp, by intro k hk; omega⟩
private theorem tm_m00 : mex [0, 0] = 1 :=
  (mex_eq_iff _ _).2 ⟨by simp, by intro k hk; have : k = 0 := by omega
                                  subst this; simp⟩
private theorem tm_m02 : mex [0, 2] = 1 :=
  (mex_eq_iff _ _).2 ⟨by simp, by intro k hk; have : k = 0 := by omega
                                  subst this; simp⟩
private theorem tm_m10 : mex [1, 0] = 2 :=
  (mex_eq_iff _ _).2 ⟨by simp, by
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h | h <;> subst h <;> simp⟩

private theorem tm_mul_swap (a m : Nat) : a * (2 * m) = 2 * a * m := by
  rw [Nat.mul_left_comm, Nat.mul_assoc]

private theorem tm_blk_le (a m B : Nat) (hB : B < 2 * m) : a * B + a ≤ 2 * a * m := by
  have h : a * (B + 1) ≤ a * (2 * m) := Nat.mul_le_mul_left a hB
  rw [Nat.mul_add, Nat.mul_one, tm_mul_swap] at h
  exact h

private theorem tm_blk_eq (a m B : Nat) (hB : B + 1 = 2 * m) : a * B + a = 2 * a * m := by
  rw [← tm_mul_swap, ← hB, Nat.mul_add, Nat.mul_one]

private theorem tm_blk_decomp (a m x : Nat) (ha : 0 < a) (hx : x < 2 * a * m) :
    ∃ B u, x = a * B + u ∧ u < a ∧ B < 2 * m := by
  refine ⟨x / a, x % a, (Nat.div_add_mod x a).symm, Nat.mod_lt _ ha, ?_⟩
  rw [Nat.div_lt_iff_lt_mul ha]
  rw [Nat.mul_comm (2 * m) a, tm_mul_swap]
  exact hx

private theorem tm_Qw_blk (a m r B u : Nat) (ha : 0 < a) (hu : u < a) (hB : B < 2 * m) :
    Qw a m r (a * B + u) = B % 2 := by
  have h1 : a * B + u < 2 * a * m := by have := tm_blk_le a m B hB; omega
  have h2 : (a * B + u) / a = B := by
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hu]; rfl
  unfold Qw
  rw [if_pos h1, h2]

private theorem tm_Qw_tail (a m r t : Nat) :
    Qw a m r (2 * a * m + t) =
      if r < a then 2 else if t < r - a then 0 else if t < a then 2 else 1 := by
  unfold Qw
  have h : ¬ (2 * a * m + t < 2 * a * m) := by omega
  rw [if_neg h, Nat.add_sub_cancel_left]

private theorem tm_mex_pm (B : Nat) (hB : 1 ≤ B) :
    B % 2 = mex [(B - 1) % 2, (B + 1) % 2] := by
  rcases Nat.mod_two_eq_zero_or_one B with h | h
  · have e1 : (B - 1) % 2 = 1 := by omega
    have e2 : (B + 1) % 2 = 1 := by omega
    rw [e1, e2, h]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
  · have e1 : (B - 1) % 2 = 0 := by omega
    have e2 : (B + 1) % 2 = 0 := by omega
    rw [e1, e2, h]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]

private theorem tm_Qw_cyc (a m r x : Nat) (ha : 0 < a) (hm : 1 ≤ m) (hr : r < 2 * a)
    (hx : x < 2 * a * m + r) (y1 y2 : Nat)
    (h1 : (a ≤ x ∧ y1 = x - a) ∨ (x < a ∧ y1 = x + (2 * a * m + r) - a))
    (h2 : (x + a < 2 * a * m + r ∧ y2 = x + a) ∨
          (2 * a * m + r ≤ x + a ∧ y2 = x + a - (2 * a * m + r))) :
    Qw a m r x = mex [Qw a m r y1, Qw a m r y2] := by
  have hP2 : 2 * a ≤ 2 * a * m := by
    have := Nat.mul_le_mul_left (2 * a) hm
    simpa using this
  by_cases hxP : x < 2 * a * m
  · obtain ⟨B, u, hxe, hu, hB⟩ := tm_blk_decomp a m x ha hxP
    have hBa := tm_blk_le a m B hB
    subst hxe
    rw [tm_Qw_blk a m r B u ha hu hB]
    by_cases hB0 : B = 0
    · subst hB0
      have hx0 : a * 0 + u = u := by simp
      have hCe := tm_blk_eq a m (2 * m - 1) (by omega)
      have hC1 := tm_blk_le a m 1 (by omega)
      have hMul1 : a * 1 = a := Nat.mul_one a
      have e2 : y2 = a * 1 + u := by rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
      rw [e2, tm_Qw_blk a m r 1 u ha hu (by omega)]
      by_cases hur : u + r < a
      · have e1 : y1 = a * (2 * m - 1) + (u + r) := by
          rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        rw [e1, tm_Qw_blk a m r (2 * m - 1) (u + r) ha hur (by omega)]
        have : (2 * m - 1) % 2 = 1 := by omega
        rw [this]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
      · have e1 : y1 = 2 * a * m + (u + r - a) := by
          rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        rw [e1, tm_Qw_tail]
        by_cases hra : r < a
        · rw [if_pos hra]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
        · rw [if_neg hra, if_neg (by omega)]
          by_cases hh : u + r - a < a
          · rw [if_pos hh]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
          · rw [if_neg hh]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
    · by_cases hBl : B + 1 = 2 * m
      · -- last block
        have hCe := tm_blk_eq a m B hBl
        have e1 : y1 = a * (B - 1) + u := by
          have := Nat.mul_sub_one a B
          have hh : a * (B - 1) + a = a * B := by
            have := tm_blk_le a m (B - 1) (by omega)
            have h3 : a * (B - 1 + 1) = a * B := by congr 1; omega
            rw [Nat.mul_add, Nat.mul_one] at h3; exact h3
          rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        rw [e1, tm_Qw_blk a m r (B - 1) u ha hu (by omega)]
        have hB1 : (B - 1) % 2 = 0 := by omega
        have hB2 : B % 2 = 1 := by omega
        rw [hB1, hB2]
        by_cases hur : u < r
        · have e2 : y2 = 2 * a * m + u := by rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
          rw [e2, tm_Qw_tail]
          by_cases hra : r < a
          · rw [if_pos hra]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
          · rw [if_neg hra]
            by_cases hs : u < r - a
            · rw [if_pos hs]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
            · rw [if_neg hs, if_pos hu]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
        · have e2 : y2 = a * 0 + (u - r) := by
            rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
          rw [e2, tm_Qw_blk a m r 0 (u - r) ha (by omega) (by omega)]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
      · have hBa2 := tm_blk_le a m (B + 1) (by omega)
        have hmul : a * (B + 1) = a * B + a := by rw [Nat.mul_add, Nat.mul_one]
        have hh : a * (B - 1) + a = a * B := by
          have h3 : a * (B - 1 + 1) = a * B := by congr 1; omega
          rw [Nat.mul_add, Nat.mul_one] at h3; exact h3
        have e1 : y1 = a * (B - 1) + u := by rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        have e2 : y2 = a * (B + 1) + u := by rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        rw [e1, e2, tm_Qw_blk a m r (B - 1) u ha hu (by omega),
          tm_Qw_blk a m r (B + 1) u ha hu (by omega)]
        exact tm_mex_pm B (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * a * m + t := ⟨x - 2 * a * m, by omega⟩
    rw [tm_Qw_tail]
    have hCe := tm_blk_eq a m (2 * m - 1) (by omega)
    by_cases hra : r < a
    · have e1 : y1 = a * (2 * m - 1) + t := by
        rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
      have e2 : y2 = a * 0 + (t + a - r) := by
        rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
      rw [e1, e2, tm_Qw_blk a m r (2 * m - 1) t ha (by omega) (by omega),
        tm_Qw_blk a m r 0 (t + a - r) ha (by omega) (by omega)]
      have : (2 * m - 1) % 2 = 1 := by omega
      rw [this, if_pos hra]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
    · by_cases hts : t < r - a
      · have e1 : y1 = a * (2 * m - 1) + t := by
          rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        have e2 : y2 = 2 * a * m + (t + a) := by
          rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        rw [e1, e2, tm_Qw_blk a m r (2 * m - 1) t ha (by omega) (by omega), tm_Qw_tail]
        have : (2 * m - 1) % 2 = 1 := by omega
        have h3 : ¬ t + a < r - a := by omega
        have h4 : ¬ t + a < a := by omega
        simp [this, hra, hts, h3, h4, tm_m11]
      · have e2 : y2 = a * 0 + (t - (r - a)) := by
          rcases h2 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
        rw [e2, tm_Qw_blk a m r 0 (t - (r - a)) ha (by omega) (by omega)]
        by_cases hta : t < a
        · have e1 : y1 = a * (2 * m - 1) + t := by
            rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
          rw [e1, tm_Qw_blk a m r (2 * m - 1) t ha hta (by omega)]
          have : (2 * m - 1) % 2 = 1 := by omega
          rw [this, if_neg hra, if_neg hts, if_pos hta]; simp [tm_m11, tm_m21, tm_m00, tm_m02, tm_m10]
        · have e1 : y1 = 2 * a * m + (t - a) := by
            rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
          rw [e1, tm_Qw_tail]
          have h3 : t - a < r - a := by omega
          simp [hra, hts, hta, h3, tm_m00]

private theorem tm_Qc_mod (a p z : Nat) : Qc a p (z % p) = Qc a p z := by
  unfold Qc; rw [Nat.mod_mod]

private theorem tm_Qc_lt (a p z : Nat) (h : z < p) : Qc a p z = Qw a (mOf a p) (rOf a p) z := by
  unfold Qc; rw [Nat.mod_eq_of_lt h]

private theorem tm_Qc_add_mod (a p z k : Nat) : Qc a p (z % p + k) = Qc a p (z + k) := by
  unfold Qc; rw [Nat.mod_add_mod]

/-- `Q` is `p`-periodic. -/
theorem Qc_add_p (a p z : Nat) (hp : 0 < p) : Qc a p (z + p) = Qc a p z := by
  unfold Qc; rw [Nat.add_mod_right]

/-- Lemma 3.1, eq. (18): the cyclic two-neighbour equation `Q_z = mex{Q_{z-a}, Q_{z+a}}`
(with `z - a` written `z + (p - a)`). -/
theorem Qc_cyclic (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (z : Nat) :
    Qc a p z = mex [Qc a p (z + (p - a)), Qc a p (z + a)] := by
  have hpe : 2 * a * mOf a p + rOf a p = p := Nat.div_add_mod p (2 * a)
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hm : 1 ≤ mOf a p := by
    unfold mOf; rw [Nat.le_div_iff_mul_le (by omega)]; omega
  rw [← tm_Qc_mod a p z, ← tm_Qc_add_mod a p z (p - a), ← tm_Qc_add_mod a p z a]
  have hx : z % p < p := Nat.mod_lt _ (by omega)
  generalize z % p = x at hx ⊢
  obtain ⟨y1, e1, h1⟩ : ∃ y1, Qc a p (x + (p - a)) = Qw a (mOf a p) (rOf a p) y1 ∧
      ((a ≤ x ∧ y1 = x - a) ∨ (x < a ∧ y1 = x + (2 * a * mOf a p + rOf a p) - a)) := by
    by_cases hxa : a ≤ x
    · refine ⟨x - a, ?_, Or.inl ⟨hxa, rfl⟩⟩
      have : x + (p - a) = (x - a) + p := by omega
      rw [this, Qc_add_p a p _ (by omega), tm_Qc_lt a p (x - a) (by omega)]
    · refine ⟨x + (p - a), tm_Qc_lt a p _ (by omega), Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨y2, e2, h2⟩ : ∃ y2, Qc a p (x + a) = Qw a (mOf a p) (rOf a p) y2 ∧
      ((x + a < 2 * a * mOf a p + rOf a p ∧ y2 = x + a) ∨
        (2 * a * mOf a p + rOf a p ≤ x + a ∧ y2 = x + a - (2 * a * mOf a p + rOf a p))) := by
    by_cases hxa : x + a < p
    · exact ⟨x + a, tm_Qc_lt a p _ hxa, Or.inl ⟨by omega, rfl⟩⟩
    · refine ⟨x + a - p, ?_, Or.inr ⟨by omega, by omega⟩⟩
      have : x + a = (x + a - p) + p := by omega
      rw [this, Qc_add_p a p _ (by omega), tm_Qc_lt a p (x + a - p) (by omega)]
      have : x + a - p + p - p = x + a - p := by omega
      rw [this]
  rw [e1, e2, tm_Qc_lt a p x hx]
  exact tm_Qw_cyc a (mOf a p) (rOf a p) x ha hm hr (by omega) y1 y2 h1 h2

/-- Lemma 3.1 (proof, first paragraph): the first `β = p - a` letters of `Q` are
`q₀(n) = ⌊n/a⌋ mod 2`. -/
theorem Qc_prefix (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (n : Nat) (hn : n < p - a) :
    Qc a p n = (n / a) % 2 := by
  have hpe : 2 * a * mOf a p + rOf a p = p := Nat.div_add_mod p (2 * a)
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  rw [tm_Qc_lt a p n (by omega)]
  generalize mOf a p = m at hpe
  generalize rOf a p = r at hpe hr
  unfold Qw
  by_cases h : n < 2 * a * m
  · rw [if_pos h]
  · rw [if_neg h]
    have hra : ¬ r < a := by omega
    obtain ⟨t, rfl⟩ : ∃ t, n = 2 * a * m + t := ⟨n - 2 * a * m, by omega⟩
    rw [if_neg hra, Nat.add_sub_cancel_left, if_pos (by omega)]
    have : (2 * a * m + t) / a = 2 * m := by
      rw [← tm_mul_swap, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega)]; rfl
    rw [this]; omega

/-- Lemma 3.1: `g_{T_p} = Q^∞`. -/
theorem grundy_Tp (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (n : Nat) :
    grundy (Tp a p) n = Qc a p n := by
  refine ((eq_grundy_all (Tp a p) a (by simp [Tp]) ha ?_ (Qc a p) ?_) n).symm
  · intro s hs
    simp only [Tp, List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  · intro n
    right
    by_cases h1 : n < a
    · have e : optionValues (Tp a p) (Qc a p) n = [] := by
        simp only [optionValues, Tp, List.filterMap_cons, List.filterMap_nil]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [e, Qc_prefix a p ha hp n (by omega)]
      have : n / a = 0 := Nat.div_eq_of_lt h1
      rw [this]
      exact ((mex_eq_iff [] 0).2 ⟨by simp, by intro k hk; omega⟩).symm
    · by_cases h2 : n < p - a
      · have e : optionValues (Tp a p) (Qc a p) n = [Qc a p (n - a)] := by
          simp only [optionValues, Tp, List.filterMap_cons, List.filterMap_nil]
          rw [if_pos (by omega), if_neg (by omega)]
        rw [e, Qc_prefix a p ha hp n h2, Qc_prefix a p ha hp (n - a) (by omega)]
        have hd : (n - a) / a + 1 = n / a := by
          have := Nat.add_div_right (n - a) ha
          rw [show n - a + a = n by omega] at this
          exact this.symm
        rcases Nat.mod_two_eq_zero_or_one ((n - a) / a) with h | h
        · have h' : n / a % 2 = 1 := by omega
          rw [h']
          exact ((mex_eq_iff [0] 1).2 ⟨by simp, by
            intro k hk; have : k = 0 := by omega
            subst this; simp⟩).symm.trans (by rw [h])
        · have h' : n / a % 2 = 0 := by omega
          rw [h']
          exact ((mex_eq_iff [1] 0).2 ⟨by simp, by intro k hk; omega⟩).symm.trans (by rw [h])
      · have e : optionValues (Tp a p) (Qc a p) n = [Qc a p (n - a), Qc a p (n - (p - a))] := by
          simp only [optionValues, Tp, List.filterMap_cons, List.filterMap_nil]
          rw [if_pos (by omega), if_pos (by omega)]
        rw [e, Qc_cyclic a p ha hp n]
        have e1 : Qc a p (n + (p - a)) = Qc a p (n - a) := by
          have : n + (p - a) = (n - a) + p := by omega
          rw [this, Qc_add_p a p _ (by omega)]
        have e2 : Qc a p (n + a) = Qc a p (n - (p - a)) := by
          have : n + a = (n - (p - a)) + p := by omega
          rw [this, Qc_add_p a p _ (by omega)]
        rw [e1, e2]

end Out
end WS2Full
