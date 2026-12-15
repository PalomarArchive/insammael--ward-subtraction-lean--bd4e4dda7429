module

public import WS2Full.Out.TwoMove

@[expose] public section

/-! # M3: word extraction (§3.4) — a combinatorial identity valid for all `a ≥ 1`, `p > 2a` -/

namespace WS2Full
namespace Out


private theorem w_wg_append (xs ys : Word) (n : Nat) :
    wordGet (xs ++ ys) n = if n < xs.length then wordGet xs n else wordGet ys (n - xs.length) := by
  unfold wordGet
  by_cases h : n < xs.length
  · simp [List.getElem?_append_left h, h]
  · have h' : xs.length ≤ n := by omega
    simp [List.getElem?_append_right h', h]

private theorem w_rep_length (x k : Nat) : (rep x k).length = k := by simp [rep]

private theorem w_wp_succ (w : Word) (k : Nat) : wordPow w (k + 1) = w ++ wordPow w k := by
  simp [wordPow, List.replicate_succ]

private theorem w_wp_zero (w : Word) : wordPow w 0 = [] := by simp [wordPow]

private theorem w_K_length (a : Nat) : (kWord a).length = 2 * a := by
  simp [kWord, w_rep_length]; omega

private theorem w_wp_length (w : Word) (k : Nat) : (wordPow w k).length = w.length * k := by
  induction k with
  | zero => simp [w_wp_zero]
  | succ k ih => rw [w_wp_succ, List.length_append, ih, Nat.mul_succ]; omega

private theorem w_wpK_length (a k : Nat) : (wordPow (kWord a) k).length = 2 * a * k := by
  rw [w_wp_length, w_K_length]

private theorem w_J_length (a s : Nat) (h : s ≤ a) : (jWord a s).length = a + s := by
  simp [jWord, w_rep_length]; omega

private theorem w_wg_rep (x k i : Nat) (h : i < k) : wordGet (rep x k) i = x := by
  simp [wordGet, rep, h]

private theorem w_wg_rep_oob (x k i : Nat) (h : k ≤ i) : wordGet (rep x k) i = 0 := by
  have : (rep x k)[i]? = none := List.getElem?_eq_none (by rw [w_rep_length]; exact h)
  simp [wordGet, this]

private theorem w_shift (a x y c : Nat) (ha : 0 < a) (h : x = y + 2 * a * c) :
    (x / a) % 2 = (y / a) % 2 := by
  have e : x = y + a * (2 * c) := by
    rw [h, Nat.mul_comm 2 a, Nat.mul_assoc]
  rw [e, Nat.add_mul_div_left _ _ ha]; omega

private theorem w_wg_K (a i : Nat) (ha : 0 < a) (h : i < 2 * a) :
    wordGet (kWord a) i = (i / a) % 2 := by
  rw [kWord, w_wg_append, w_rep_length]
  by_cases h1 : i < a
  · rw [if_pos h1, w_wg_rep _ _ _ h1, Nat.div_eq_of_lt h1]
  · rw [if_neg h1, w_wg_rep _ _ _ (by omega)]
    have : i / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]

private theorem w_wg_wpK (a j : Nat) (ha : 0 < a) : ∀ i, i < 2 * a * j →
    wordGet (wordPow (kWord a) j) i = (i / a) % 2 := by
  induction j with
  | zero => intro i h; simp at h
  | succ j ih =>
    intro i h
    rw [w_wp_succ, w_wg_append, w_K_length]
    by_cases h1 : i < 2 * a
    · rw [if_pos h1, w_wg_K a i ha h1]
    · rw [if_neg h1]
      have h2 : 2 * a * (j + 1) = 2 * a * j + 2 * a := Nat.mul_succ _ _
      rw [Nat.mul_succ] at h
      rw [ih (i - 2 * a) (by omega)]
      exact (w_shift a i (i - 2 * a) 1 ha (by omega)).symm

private theorem w_wg_J (a s i : Nat) (hs : s ≤ a) (h : i < a + s) :
    wordGet (jWord a s) i = if i < s then 0 else if i < a then 2 else 1 := by
  rw [jWord, w_wg_append, List.length_append, w_rep_length, w_rep_length, w_wg_append,
    w_rep_length]
  by_cases h0 : i < s + (a - s)
  · rw [if_pos h0]
    by_cases h1 : i < s
    · rw [if_pos h1, if_pos h1, w_wg_rep _ _ _ h1]
    · rw [if_neg h1, if_neg h1, w_wg_rep _ _ _ (by omega), if_pos (by omega)]
  · rw [if_neg h0, w_wg_rep _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]

private theorem w_decomp (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) :
    ∃ k r, mOf a p = k + 1 ∧ rOf a p = r ∧ r < 2 * a ∧ p = 2 * a * (k + 1) + r := by
  have h1 := Nat.div_add_mod p (2 * a)
  have h2 : p % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
  have h3 : 1 ≤ p / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  refine ⟨p / (2 * a) - 1, p % (2 * a), ?_, rfl, h2, ?_⟩
  · unfold mOf; omega
  · have : p / (2 * a) - 1 + 1 = p / (2 * a) := by omega
    rw [this]; omega

theorem outA_length (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) :
    (outA a (mOf a p) (rOf a p)).length = outN a p := by
  obtain ⟨k, r, hm, hr, hr2, hpk⟩ := w_decomp a p ha hp
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  unfold outN
  rw [hm, hr]
  by_cases h : r < a
  · simp only [outA, if_pos h, List.length_append, w_wpK_length, w_rep_length,
      Nat.add_sub_cancel]
    omega
  · simp only [outA, if_neg h, List.length_append, w_wpK_length, w_rep_length,
      Nat.add_sub_cancel, w_J_length a (r - a) (by omega)]
    omega

theorem outB_length (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) :
    (outB a (mOf a p) (rOf a p)).length = p := by
  obtain ⟨k, r, hm, hr, hr2, hpk⟩ := w_decomp a p ha hp
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  rw [hm, hr]
  by_cases h : r < a
  · simp only [outB, if_pos h, List.length_append, w_wpK_length, w_rep_length,
      Nat.add_sub_cancel]
    omega
  · simp only [outB, if_neg h, List.length_append, w_wpK_length, w_rep_length,
      Nat.add_sub_cancel, w_J_length a (r - a) (by omega)]
    omega

private theorem w_wgA_lt (a k r n : Nat) (ha : 0 < a) (hra : r < a) :
    wordGet (outA a (k+1) r) n =
      if n < 2*a*(k+1+1) then (n/a)%2
      else if n < 2*a*(k+1+1) + r then 2
      else if n < 2*a*(k+1+1) + r + 2*a*k then ((n - (2*a*(k+1+1) + r))/a)%2
      else if n < 2*a*(k+1+1) + r + 2*a*k + r then 2
      else if n < 2*a*(k+1+1) + r + 2*a*k + r + (a-r) then 0
      else if n < 2*a*(k+1+1) + r + 2*a*k + r + (a-r) + r then 3 else 0 := by
  simp only [outA, if_pos hra, w_wg_append, List.length_append, w_wpK_length, w_rep_length,
    Nat.add_sub_cancel]
  repeat' split
  all_goals first
    | omega
    | (rw [w_wg_wpK a _ ha] <;> omega)
    | (rw [w_wg_rep] <;> omega)
    | (rw [w_wg_rep_oob] <;> omega)

private theorem w_par0 (a c z : Nat) (ha : 0 < a) (h1 : 2 * a * c ≤ z) (h2 : z < 2 * a * c + a) :
    (z / a) % 2 = 0 := by
  rw [w_shift a z (z - 2 * a * c) c ha (by omega), Nat.div_eq_of_lt (by omega)]

private theorem w_par1 (a c z : Nat) (ha : 0 < a) (h1 : 2 * a * c + a ≤ z)
    (h2 : z < 2 * a * c + 2 * a) : (z / a) % 2 = 1 := by
  rw [w_shift a z (z - 2 * a * c) c ha (by omega)]
  have : (z - 2 * a * c) / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this]

private theorem w_wgB_lt (a k r t : Nat) (ha : 0 < a) (hra : r < a) :
    wordGet (outB a (k+1) r) t =
      if t < a - r then 1
      else if t < a - r + r then 2
      else if t < a - r + r + 2*a*k then ((t - (a - r + r))/a)%2
      else if t < a - r + r + 2*a*k + a then 0
      else if t < a - r + r + 2*a*k + a + r then 1 else 0 := by
  simp only [outB, if_pos hra, w_wg_append, List.length_append, w_wpK_length, w_rep_length,
    Nat.add_sub_cancel]
  repeat' split
  all_goals first
    | omega
    | (rw [w_wg_wpK a _ ha] <;> omega)
    | (rw [w_wg_rep] <;> omega)
    | (rw [w_wg_rep_oob] <;> omega)

private theorem w_Fout_lt (a p r n : Nat) (hr : rOf a p = r) (hra : r < a) (hp : 2 * a < p) :
    Fout a p n =
      if a - r ≤ n ∧ n < a then 0
      else if 2 * a - r ≤ n ∧ n < 2 * a then 1
      else if 2 * p - r ≤ n ∧ n < 2 * p then 2
      else if 2 * p + a - r ≤ n ∧ n < 2 * p + a then 3
      else hh a p n := by
  have hee : min r (2 * a - r) = r := Nat.min_eq_left (by omega)
  have c1 : (a - r ≤ n ∧ n < a - r + r) ↔ (a - r ≤ n ∧ n < a) := by omega
  have c2 : (a ≤ n ∧ a - r ≤ n - a ∧ n - a < a - r + r) ↔ (2 * a - r ≤ n ∧ n < 2 * a) := by omega
  have c3 : (2 * p - a ≤ n ∧ a - r ≤ n - (2 * p - a) ∧ n - (2 * p - a) < a - r + r) ↔
      (2 * p - r ≤ n ∧ n < 2 * p) := by omega
  have c4 : (2 * p ≤ n ∧ a - r ≤ n - 2 * p ∧ n - 2 * p < a - r + r) ↔
      (2 * p + a - r ≤ n ∧ n < 2 * p + a) := by omega
  simp only [Fout, inL, ell, ee, hr, hee, c1, c2, c3, c4]

private theorem w_hh_cases (a p k r n : Nat) (hm : mOf a p = k + 1) (hr : rOf a p = r)
    (hpk : p = 2 * a * (k + 1) + r) (hp : 2 * a < p) (hn : n < 2 * p + 2 * a) :
    hh a p n =
      if n < 2 * a then Qw a (k+1) r (n + (p - 2 * a))
      else if n < p + 2 * a then Qw a (k+1) r (n - 2 * a)
      else Qw a (k+1) r (n - 2 * a - p) := by
  have h0 : hh a p n = Qw a (k+1) r ((n + (p - 2 * a)) % p) := by
    unfold hh Qc; rw [hm, hr]
  rw [h0]
  by_cases h1 : n < 2 * a
  · rw [if_pos h1, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h1]
    have e : n + (p - 2 * a) = (n - 2 * a) + p := by omega
    rw [e, Nat.add_mod_right]
    by_cases h2 : n < p + 2 * a
    · rw [if_pos h2, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h2]
      have e2 : n - 2 * a = (n - 2 * a - p) + p := by omega
      rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 1; omega

private theorem w_Bt_lt (a p k r t : Nat) (ha : 0 < a) (hra : r < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hpk : p = 2 * a * (k + 1) + r) (ht : t < p) :
    wordGet (outB a (k+1) r) t = Qw a (k+1) r ((t + (p - a)) % p) := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have hz : (t + (p - a)) % p = if t < a then t + (p - a) else t - a := by
    by_cases h : t < a
    · rw [if_pos h, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h]
      have : t + (p - a) = (t - a) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hz, w_wgB_lt a k r t ha hra]
  simp only [Qw, if_pos hra]
  repeat' split
  all_goals first
    | omega
    | rfl
    | exact (w_par0 a k _ ha (by omega) (by omega)).symm
    | exact (w_par1 a k _ ha (by omega) (by omega)).symm
    | (congr 2; omega)

private theorem w_hh_def (a p k r n : Nat) (hm : mOf a p = k + 1) (hr : rOf a p = r) :
    hh a p n = Qw a (k+1) r ((n + (p - 2 * a)) % p) := by
  unfold hh Qc; rw [hm, hr]

set_option maxHeartbeats 400000 in
private theorem w_case_lt_small (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : r < a) (hpk : p = 2 * a * (k + 1) + r) (hp : 2 * a < p)
    (hN : n < 2 * p + a) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_lt a k r n ha hra, w_Fout_lt a p r n hr hra hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [Qw, if_pos hra]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm
      | (by_cases hn : n < a <;> first
          | (rw [w_par0 a 0 n ha (by omega) (by omega),
              w_par0 a k (n + (p - 2 * a)) ha (by omega) (by omega)])
          | (rw [w_par1 a 0 n ha (by omega) (by omega),
              w_par1 a k (n + (p - 2 * a)) ha (by omega) (by omega)]))

private theorem w_case_lt (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : r < a) (hpk : p = 2 * a * (k + 1) + r) (hp : 2 * a < p) :
    prefixPeriodic (outA a (k+1) r) (outB a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  have hAl : (outA a (k+1) r).length = 2 * p + a := by
    simp only [outA, if_pos hra, List.length_append, w_wpK_length, w_rep_length,
      Nat.add_sub_cancel]
    omega
  have hBl : (outB a (k+1) r).length = p := by
    simp only [outB, if_pos hra, List.length_append, w_wpK_length, w_rep_length,
      Nat.add_sub_cancel]
    omega
  unfold prefixPeriodic
  rw [hAl, hBl]
  by_cases hN : n < 2 * p + a
  · rw [if_pos hN]
    exact w_case_lt_small a p k r n ha hm hr hra hpk hp hN
  · rw [if_neg hN, w_Bt_lt a p k r _ ha hra hm hr hpk (Nat.mod_lt _ (by omega)),
      w_Fout_lt a p r n hr hra hp, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), w_hh_def a p k r n hm hr]
    have hx := Nat.div_add_mod (n - (2 * p + a)) p
    have e3 : n + (p - 2 * a) = ((n - (2 * p + a)) % p + (p - a)) +
        p * ((n - (2 * p + a)) / p + 2) := by
      rw [Nat.mul_add]; omega
    rw [e3, Nat.add_mul_mod_self_left]

private theorem w_wg_J0 (a s i : Nat) (hs : s ≤ a) (h : i < s) :
    wordGet (jWord a s) i = 0 := by
  rw [w_wg_J a s i hs (by omega), if_pos h]

private theorem w_wg_J2 (a s i : Nat) (hs : s ≤ a) (h1 : s ≤ i) (h2 : i < a) :
    wordGet (jWord a s) i = 2 := by
  rw [w_wg_J a s i hs (by omega), if_neg (by omega), if_pos h2]

private theorem w_wg_J1 (a s i : Nat) (hs : s ≤ a) (h1 : a ≤ i) (h2 : i < a + s) :
    wordGet (jWord a s) i = 1 := by
  rw [w_wg_J a s i hs h2, if_neg (by omega), if_neg (by omega)]

set_option maxHeartbeats 400000 in
private theorem w_wgA_ge (a k r n : Nat) (ha : 0 < a) (hra : a ≤ r) (hr2 : r < 2 * a) :
    wordGet (outA a (k+1) r) n =
      if n < 2*a*(k+1+1) then (n/a)%2
      else if n < 2*a*(k+1+1) + (r - a) then 0
      else if n < 2*a*(k+1+1) + a then 2
      else if n < 2*a*(k+1+1) + r then 1
      else if n < 2*a*(k+1+1) + r + 2*a*k then ((n - (2*a*(k+1+1) + r))/a)%2
      else if n < 2*a*(k+1+1) + r + 2*a*k + (r - a) then 0
      else if n < 2*a*(k+1+1) + r + 2*a*k + a then 2
      else if n < 2*a*(k+1+1) + r + 2*a*k + r then 1
      else if n < 2*a*(k+1+1) + r + 2*a*k + r + (a - (r - a)) then 3 else 0 := by
  have hJ := w_J_length a (r - a) (by omega)
  simp only [outA, if_neg (show ¬ r < a by omega), w_wg_append, List.length_append,
    w_wpK_length, w_rep_length, Nat.add_sub_cancel, hJ]
  repeat' (first | omega | split)
  all_goals first
    | omega
    | (rw [w_wg_wpK a _ ha] <;> omega)
    | (rw [w_wg_wpK a k ha (n - (2 * a * (k + 1 + 1) + (a + (r - a)))) (by omega)]
       congr 2; omega)
    | (rw [w_wg_rep] <;> omega)
    | (rw [w_wg_rep_oob] <;> omega)
    | (rw [w_wg_J0] <;> omega)
    | (rw [w_wg_J2] <;> omega)
    | (rw [w_wg_J1] <;> omega)

private theorem w_wgB_ge (a k r t : Nat) (ha : 0 < a) (hra : a ≤ r) (hr2 : r < 2 * a)
    (ht : t < r + 2 * a * (k + 1)) :
    wordGet (outB a (k+1) r) t =
      if t < r - a then 0
      else if t < a then 2
      else if t < r then 1
      else if t < r + 2*a*(k+1) then ((t - r)/a)%2 else 0 := by
  have hJ := w_J_length a (r - a) (by omega)
  simp only [outB, if_neg (show ¬ r < a by omega), w_wg_append, List.length_append,
    w_wpK_length, w_rep_length, Nat.add_sub_cancel, hJ]
  repeat' (first | omega | split)
  all_goals first
    | omega
    | (rw [w_wg_wpK a (k + 1) ha (t - (a + (r - a))) (by omega)]; congr 2; omega)
    | (rw [w_wg_J0] <;> omega)
    | (rw [w_wg_J2] <;> omega)
    | (rw [w_wg_J1] <;> omega)

private theorem w_Fout_ge (a p r n : Nat) (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a)
    (hp : 2 * a < p) :
    Fout a p n =
      if n < 2 * a - r then 0
      else if a ≤ n ∧ n < 3 * a - r then 1
      else if 2 * p - a ≤ n ∧ n < 2 * p + a - r then 2
      else if 2 * p ≤ n ∧ n < 2 * p + 2 * a - r then 3
      else hh a p n := by
  have hee : min r (2 * a - r) = 2 * a - r := Nat.min_eq_right (by omega)
  have c1 : (a - r ≤ n ∧ n < a - r + (2 * a - r)) ↔ n < 2 * a - r := by omega
  have c2 : (a ≤ n ∧ a - r ≤ n - a ∧ n - a < a - r + (2 * a - r)) ↔
      (a ≤ n ∧ n < 3 * a - r) := by omega
  have c3 : (2 * p - a ≤ n ∧ a - r ≤ n - (2 * p - a) ∧ n - (2 * p - a) < a - r + (2 * a - r)) ↔
      (2 * p - a ≤ n ∧ n < 2 * p + a - r) := by omega
  have c4 : (2 * p ≤ n ∧ a - r ≤ n - 2 * p ∧ n - 2 * p < a - r + (2 * a - r)) ↔
      (2 * p ≤ n ∧ n < 2 * p + 2 * a - r) := by omega
  simp only [Fout, inL, ell, ee, hr, hee, c1, c2, c3, c4]

private theorem w_Bt_ge (a p k r t : Nat) (ha : 0 < a) (hra : a ≤ r) (hr2 : r < 2 * a)
    (hm : mOf a p = k + 1) (hr : rOf a p = r) (hpk : p = 2 * a * (k + 1) + r) (ht : t < p) :
    wordGet (outB a (k+1) r) t = Qw a (k+1) r ((t + (p - r)) % p) := by
  have hz : (t + (p - r)) % p = if t < r then t + (p - r) else t - r := by
    by_cases h : t < r
    · rw [if_pos h, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h]
      have : t + (p - r) = (t - r) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hz, w_wgB_ge a k r t ha hra hr2 (by omega)]
  simp only [Qw, if_neg (show ¬ r < a by omega)]
  repeat' (first | omega | split)
  all_goals first
    | omega
    | rfl

private theorem w_Qw_ge (a k r z : Nat) (hra : a ≤ r) :
    Qw a (k+1) r z =
      if z < 2 * a * (k + 1) then (z / a) % 2
      else if z < 2 * a * (k + 1) + (r - a) then 0
      else if z < 2 * a * (k + 1) + a then 2 else 1 := by
  simp only [Qw, if_neg (show ¬ r < a by omega)]
  repeat' (first | omega | split)
  all_goals first
    | omega
    | rfl

private theorem w_Fout_ge2 (a p r n : Nat) (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a)
    (hp : 2 * a < p) :
    Fout a p n =
      if n < 2 * a - r then 0
      else if n < a then hh a p n
      else if n < 3 * a - r then 1
      else if n < 2 * p - a then hh a p n
      else if n < 2 * p + a - r then 2
      else if n < 2 * p then hh a p n
      else if n < 2 * p + 2 * a - r then 3
      else hh a p n := by
  rw [w_Fout_ge a p r n hr hra hr2 hp]
  repeat' (first | omega | split)
  all_goals first
    | omega
    | rfl

private theorem w_case_ge_s1 (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (h1 : 0 ≤ n) (h2 : n < 2 * a) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_ge a k r n ha hra hr2, w_Fout_ge2 a p r n hr hra hr2 hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [w_Qw_ge a k r _ hra]
  try simp (disch := omega) only [if_pos, if_neg]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm

private theorem w_case_ge_s2 (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (h1 : 2 * a ≤ n) (h2 : n < 2 * a * (k + 1 + 1)) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_ge a k r n ha hra hr2, w_Fout_ge2 a p r n hr hra hr2 hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [w_Qw_ge a k r _ hra]
  try simp (disch := omega) only [if_pos, if_neg]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm

private theorem w_case_ge_s3 (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (h1 : 2 * a * (k + 1 + 1) ≤ n) (h2 : n < 2 * a * (k + 1 + 1) + r) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_ge a k r n ha hra hr2, w_Fout_ge2 a p r n hr hra hr2 hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [w_Qw_ge a k r _ hra]
  try simp (disch := omega) only [if_pos, if_neg]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm

private theorem w_case_ge_s4 (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (h1 : 2 * a * (k + 1 + 1) + r ≤ n) (h2 : n < 2 * a * (k + 1 + 1) + r + 2 * a * k) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_ge a k r n ha hra hr2, w_Fout_ge2 a p r n hr hra hr2 hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [w_Qw_ge a k r _ hra]
  try simp (disch := omega) only [if_pos, if_neg]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm

private theorem w_case_ge_s5 (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (h1 : 2 * a * (k + 1 + 1) + r + 2 * a * k ≤ n) (h2 : n < 2 * a * (k + 1 + 1) + r + 2 * a * k + r) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_ge a k r n ha hra hr2, w_Fout_ge2 a p r n hr hra hr2 hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [w_Qw_ge a k r _ hra]
  try simp (disch := omega) only [if_pos, if_neg]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm

private theorem w_case_ge_s6 (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (h1 : 2 * a * (k + 1 + 1) + r + 2 * a * k + r ≤ n) (h2 : n < 2 * p + 2 * a - r) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  rw [w_wgA_ge a k r n ha hra hr2, w_Fout_ge2 a p r n hr hra hr2 hp,
      w_hh_cases a p k r n hm hr hpk hp (by omega)]
  simp only [w_Qw_ge a k r _ hra]
  try simp (disch := omega) only [if_pos, if_neg]
  repeat' (first | omega | split)
  all_goals first
      | omega
      | rfl
      | (congr 2; omega)
      | exact (w_par0 a k _ ha (by omega) (by omega)).symm
      | exact (w_par1 a k _ ha (by omega) (by omega)).symm
      | exact w_par0 a k _ ha (by omega) (by omega)
      | exact w_par1 a k _ ha (by omega) (by omega)
      | exact (w_par0 a 0 _ ha (by omega) (by omega)).symm
      | exact (w_par1 a 0 _ ha (by omega) (by omega)).symm
      | exact w_par0 a 0 _ ha (by omega) (by omega)
      | exact w_par1 a 0 _ ha (by omega) (by omega)
      | exact w_shift a _ _ 1 ha (by omega)
      | exact w_shift a _ _ k ha (by omega)
      | exact (w_shift a _ _ 1 ha (by omega)).symm
      | exact (w_shift a _ _ k ha (by omega)).symm

private theorem w_case_ge_small (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) (hN : n < 2 * p + 2 * a - r) :
    wordGet (outA a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  by_cases c1 : n < 2 * a
  · exact w_case_ge_s1 a p k r n ha hm hr hra hr2 hpk hp (by omega) c1
  by_cases c2 : n < 2 * a * (k + 1 + 1)
  · exact w_case_ge_s2 a p k r n ha hm hr hra hr2 hpk hp (by omega) c2
  by_cases c3 : n < 2 * a * (k + 1 + 1) + r
  · exact w_case_ge_s3 a p k r n ha hm hr hra hr2 hpk hp (by omega) c3
  by_cases c4 : n < 2 * a * (k + 1 + 1) + r + 2 * a * k
  · exact w_case_ge_s4 a p k r n ha hm hr hra hr2 hpk hp (by omega) c4
  by_cases c5 : n < 2 * a * (k + 1 + 1) + r + 2 * a * k + r
  · exact w_case_ge_s5 a p k r n ha hm hr hra hr2 hpk hp (by omega) c5
  by_cases c6 : n < 2 * p + 2 * a - r
  · exact w_case_ge_s6 a p k r n ha hm hr hra hr2 hpk hp (by omega) c6
  omega

private theorem w_case_ge (a p k r n : Nat) (ha : 0 < a) (hm : mOf a p = k + 1)
    (hr : rOf a p = r) (hra : a ≤ r) (hr2 : r < 2 * a) (hpk : p = 2 * a * (k + 1) + r)
    (hp : 2 * a < p) :
    prefixPeriodic (outA a (k+1) r) (outB a (k+1) r) n = Fout a p n := by
  have e1 : 2 * a * (k + 1) = 2 * a * k + 2 * a := Nat.mul_succ _ _
  have e2 : 2 * a * (k + 1 + 1) = 2 * a * (k + 1) + 2 * a := Nat.mul_succ _ _
  have hJ := w_J_length a (r - a) (by omega)
  have hAl : (outA a (k+1) r).length = 2 * p + 2 * a - r := by
    simp only [outA, if_neg (show ¬ r < a by omega), List.length_append, w_wpK_length,
      w_rep_length, Nat.add_sub_cancel, hJ]
    omega
  have hBl : (outB a (k+1) r).length = p := by
    simp only [outB, if_neg (show ¬ r < a by omega), List.length_append, w_wpK_length, hJ]
    omega
  unfold prefixPeriodic
  rw [hAl, hBl]
  by_cases hN : n < 2 * p + 2 * a - r
  · rw [if_pos hN]
    exact w_case_ge_small a p k r n ha hm hr hra hr2 hpk hp hN
  · rw [if_neg hN, w_Bt_ge a p k r _ ha hra hr2 hm hr hpk (Nat.mod_lt _ (by omega)),
      w_Fout_ge a p r n hr hra hr2 hp, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), w_hh_def a p k r n hm hr]
    have hx := Nat.div_add_mod (n - (2 * p + 2 * a - r)) p
    have e3 : n + (p - 2 * a) = ((n - (2 * p + 2 * a - r)) % p + (p - r)) +
        p * ((n - (2 * p + 2 * a - r)) / p + 2) := by
      rw [Nat.mul_add]; omega
    rw [e3, Nat.add_mul_mod_self_left]

/-- §3.4: `A B^∞` is the candidate `F` letter by letter. -/
theorem words_eq_Fout (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (n : Nat) :
    prefixPeriodic (outA a (mOf a p) (rOf a p)) (outB a (mOf a p) (rOf a p)) n = Fout a p n := by
  obtain ⟨k, r, hm, hr, hr2, hpk⟩ := w_decomp a p ha hp
  rw [hm, hr]
  by_cases h : r < a
  · exact w_case_lt a p k r n ha hm hr h hpk hp
  · exact w_case_ge a p k r n ha hm hr (by omega) hr2 hpk hp

end Out
end WS2Full
