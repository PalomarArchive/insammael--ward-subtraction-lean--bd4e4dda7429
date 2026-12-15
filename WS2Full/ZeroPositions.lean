module

public import WS2Full.MainTheorem

@[expose] public section

/-!
# `ws2_zero_positions`: Corollary 5.4 (positions of value zero), manuscript v0.8

Proof of the second theorem of `ChallengeMain.lean` (same name, same type; the definition block and the
statement are copied from `scripts/zero_block.lean.txt`, the text appended to the statement file).
For `de > 0` the proof uses the conclusions of `ws2_main_theorem` (least preperiods and periods of `g`
and of `g mod 2`, and `g n ≤ 2` for `n ≥ N`) together with the pairing rule `g (n + a) = 1 ↔ g n = 0`;
for `e = 0` and `d = 0` it reads the zero set off the explicit words.
-/

namespace WS2Full

-- BEGIN ZERO DEFS
/-- `Z(n) = [g(n) = 0]`: the indicator of the positions of value zero, which decide the outcome
(manuscript v0.8, Corollary 5.4, `cor:outcome`). -/
def zeroInd (a p : Nat) (n : Nat) : Nat := if grundy (S a p) n = 0 then 1 else 0
-- END ZERO DEFS

/-! ## Helper lemmas (new in `ZeroPositions`; nothing in the earlier files is changed) -/

/-- Iterating a period: `x (n + K t) = x n` for `n ≥ M`. -/
theorem zp_iter (x : Nat → Nat) (M t : Nat) (h : ∀ n, M ≤ n → x (n + t) = x n)
    (n : Nat) (hn : M ≤ n) : ∀ K, x (n + K * t) = x n := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have e : n + (K + 1) * t = (n + K * t) + t := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e, h (n + K * t) (by omega), ih]

/-- If `t` is a period from `M` and `P` is a period from `M'`, then `P` is a period from `M`. -/
theorem zp_transfer (x : Nat → Nat) (M M' t P : Nat) (ht : 0 < t)
    (h : ∀ n, M ≤ n → x (n + t) = x n) (h' : ∀ n, M' ≤ n → x (n + P) = x n) :
    ∀ n, M ≤ n → x (n + P) = x n := by
  intro n hn
  have hK : M' ≤ M' * t := by
    calc M' = M' * 1 := (Nat.mul_one _).symm
      _ ≤ M' * t := Nat.mul_le_mul_left _ ht
  have i1 := zp_iter x M t h n hn M'
  have i2 := zp_iter x M t h (n + P) (by omega) M'
  have e : n + P + M' * t = (n + M' * t) + P := by omega
  rw [e, h' (n + M' * t) (by omega)] at i2
  omega

/-- The pairing rule in the form used below: `g (n + a) = 1 ↔ g n = 0`. -/
theorem zp_pair (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (n : Nat) :
    grundy (S a p) (n + a) = 1 ↔ grundy (S a p) n = 0 := by
  have := Hand.pairing_S a p (by omega) (by omega) (n + a)
  rw [this, Nat.add_sub_cancel]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

/-- The two possible values of the zero indicator. -/
theorem zp_val (a p n : Nat) :
    (zeroInd a p n = 1 ∧ grundy (S a p) n = 0) ∨ (zeroInd a p n = 0 ∧ ¬ grundy (S a p) n = 0) := by
  unfold zeroInd
  by_cases h : grundy (S a p) n = 0
  · simp [h]
  · simp [h]

theorem zp_N_ge (a p : Nat) : 2 * p ≤ mainN a p := by
  unfold mainN mainN0; omega

/-- For `de > 0` and `n ≥ N`: `g n ≤ 2` (from the tail clauses of Theorem 1.1). -/
theorem zp_tail_le2 (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hd : 0 < mainDist a p)
    (he : 0 < mainE a p) : ∀ n, mainN a p ≤ n → grundy (S a p) n ≤ 2 := by
  obtain ⟨_, _, _, _, m5, m6⟩ := (ws2_main_theorem a p ha hp).1 hd he
  intro n hn
  by_cases hδ : mainDelta a p = 0
  · rw [m5 hδ n hn]
    have := Nat.mod_lt (n / mainQ a p) (show 2 > 0 by omega)
    omega
  · obtain ⟨_, m7⟩ := m6 (by omega)
    obtain ⟨τ, _, _, h⟩ := m7 n hn
    rw [h]
    split <;> omega

/-- `de > 0`: least preperiod `N - a` and least eventual period `P_min` of the zero indicator. -/
theorem zp_pos (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hd : 0 < mainDist a p)
    (he : 0 < mainE a p) :
    IsLeastPreperiod (zeroInd a p) (mainN a p - a) ∧
    IsLeastEventualPeriod (zeroInd a p) (mainPmin a p) := by
  obtain ⟨m1, m2, m3, m4, _, _⟩ := (ws2_main_theorem a p ha hp).1 hd he
  have le2 := zp_tail_le2 a p ha hp hd he
  have hN2 := zp_N_ge a p
  have hc : mainC a p = 2 * p - a := rfl
  obtain ⟨⟨t0, ht0pos, ht0⟩, hmin1⟩ := m1
  obtain ⟨⟨N2, hPpos, hP2⟩, hmin2⟩ := m2
  obtain ⟨⟨tf, htfpos, htf⟩, _⟩ := m3
  obtain ⟨Nf, _, hfP⟩ := (m4 (mainPmin a p)).1 ⟨N2, hPpos, hP2⟩
  have gper : ∀ n, mainN a p ≤ n → grundy (S a p) (n + mainPmin a p) = grundy (S a p) n :=
    zp_transfer (grundy (S a p)) _ N2 t0 _ ht0pos ht0 hP2
  have fper : ∀ n, mainN a p - mainC a p ≤ n →
      grundy (S a p) (n + mainPmin a p) % 2 = grundy (S a p) n % 2 :=
    zp_transfer (fun n => grundy (S a p) n % 2) _ Nf tf _ htfpos htf hfP
  have zper : ∀ n, mainN a p - a ≤ n →
      zeroInd a p (n + mainPmin a p) = zeroInd a p n := by
    intro n hn
    have e1 := gper (n + a) (by omega)
    have e2 := zp_pair a p ha hp (n + mainPmin a p)
    have e3 := zp_pair a p ha hp n
    have e4 : n + mainPmin a p + a = n + a + mainPmin a p := by omega
    rw [e4] at e2
    have v1 := zp_val a p (n + mainPmin a p)
    have v2 := zp_val a p n
    omega
  refine ⟨⟨⟨mainPmin a p, hPpos, fun n hn => zper n hn⟩, ?_⟩, ⟨⟨mainN a p - a, hPpos, fun n hn => zper n hn⟩, ?_⟩⟩
  · intro M t ht
    obtain ⟨htpos, ht'⟩ := ht
    by_cases hM : mainN a p - a ≤ M
    · exact hM
    · exfalso
      have zP : ∀ n, M ≤ n → zeroInd a p (n + mainPmin a p) = zeroInd a p n :=
        zp_transfer (zeroInd a p) M _ t _ htpos ht' (fun n hn => zper n hn)
      have z1 := zP (mainN a p - 1) (by omega)
      have z2 := zP (mainN a p - 1 - a) (by omega)
      have p1 := zp_pair a p ha hp (mainN a p - 1 - a)
      have p2 := zp_pair a p ha hp (mainN a p - 1 - a + mainPmin a p)
      have e0 : mainN a p - 1 - a + a = mainN a p - 1 := by omega
      have e5 : mainN a p - 1 - a + mainPmin a p + a = mainN a p - 1 + mainPmin a p := by omega
      rw [e0] at p1
      rw [e5] at p2
      have hne : grundy (S a p) (mainN a p - 1 + mainPmin a p) ≠ grundy (S a p) (mainN a p - 1) := by
        intro heq
        have := hmin1 (mainN a p - 1) (mainPmin a p) ⟨hPpos, fun n hn => by
          by_cases h : n = mainN a p - 1
          · subst h; exact heq
          · exact gper n (by omega)⟩
        omega
      have hf := fper (mainN a p - 1) (by omega)
      have hy := le2 (mainN a p - 1 + mainPmin a p) (by omega)
      have hx := Hand.grundy_S_le_three a p (by omega) (by omega) (mainN a p - 1)
      have v1 := zp_val a p (mainN a p - 1 + mainPmin a p)
      have v2 := zp_val a p (mainN a p - 1)
      have v3 := zp_val a p (mainN a p - 1 - a + mainPmin a p)
      have v4 := zp_val a p (mainN a p - 1 - a)
      omega
  · intro t M' ht
    obtain ⟨htpos, ht'⟩ := ht
    have hper : PeriodicFrom (grundy (S a p)) (M' + a + mainN a p) t := by
      refine ⟨htpos, fun n hn => ?_⟩
      have a1 := ht' n (by omega)
      have a2 := ht' (n - a) (by omega)
      have q1 := Hand.pairing_S a p (by omega) (by omega) n
      have q2 := Hand.pairing_S a p (by omega) (by omega) (n + t)
      have e : n + t - a = n - a + t := by omega
      rw [e] at q2
      have b1 := le2 n (by omega)
      have b2 := le2 (n + t) (by omega)
      have v1 := zp_val a p (n + t)
      have v2 := zp_val a p n
      have v3 := zp_val a p (n - a + t)
      have v4 := zp_val a p (n - a)
      omega
    exact hmin2 t _ hper

/-- `e = 0`: `Z` is purely periodic with least period `2a`. -/
theorem zp_e0 (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (he0 : mainE a p = 0) :
    IsLeastPreperiod (zeroInd a p) 0 ∧ IsLeastEventualPeriod (zeroInd a p) (2 * a) := by
  obtain ⟨c1, _, c3⟩ := (ws2_main_theorem a p ha hp).2.1 he0
  have g1 : ∀ n, grundy (S a p) n = (n / a) % 2 := fun n => by
    rw [c1 n, mt_prefix_kWord a n (by omega)]
  have zper : ∀ n, zeroInd a p (n + 2 * a) = zeroInd a p n := by
    intro n
    have d1 : (n + 2 * a) / a = n / a + 2 := Nat.add_mul_div_right n 2 (by omega)
    have v1 := zp_val a p (n + 2 * a)
    have v2 := zp_val a p n
    have w1 := g1 (n + 2 * a)
    have w2 := g1 n
    rw [d1] at w1
    omega
  refine ⟨⟨⟨2 * a, by omega, fun n _ => zper n⟩, fun M t _ => Nat.zero_le _⟩,
    ⟨⟨0, by omega, fun n _ => zper n⟩, ?_⟩⟩
  intro t N' ht
  obtain ⟨htpos, ht'⟩ := ht
  refine c3.2 t N' ⟨htpos, fun n hn => ?_⟩
  have h := ht' n hn
  have v1 := zp_val a p (n + t)
  have v2 := zp_val a p n
  have w1 := g1 (n + t)
  have w2 := g1 n
  have b1 := Nat.mod_lt ((n + t) / a) (show 2 > 0 by omega)
  have b2 := Nat.mod_lt (n / a) (show 2 > 0 by omega)
  omega

/-- `d = 0`: the zero set of the word `u8 (⌊n/a⌋ mod 8)` in terms of `n mod 8a`. -/
theorem zp_d0_iff (a : Nat) (ha : 0 < a) (g : Nat → Nat)
    (hg : ∀ n, g n = u8 ((n / a) % 8)) (x : Nat) :
    g x = 0 ↔ (x % (a * 8) < a ∨ (2 * a ≤ x % (a * 8) ∧ x % (a * 8) < 3 * a)) := by
  rw [hg, ← Nat.mod_mul_right_div_self]
  have h1 := Nat.div_mul_le_self (x % (a * 8)) a
  have h2 := Nat.lt_mul_div_succ (x % (a * 8)) ha
  have h3 := Nat.mod_lt x (show a * 8 > 0 by omega)
  generalize x % (a * 8) = r at *
  generalize hj : r / a = j at *
  have hj8 : j < 8 := by
    refine Classical.byContradiction fun hc => ?_
    have : 8 * a ≤ j * a := Nat.mul_le_mul_right a (by omega)
    omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [u8, wordGet] <;> omega

/-- A rising edge of the zero set can only sit at residue `0` or `2a` modulo `8a`. -/
theorem zp_edge (a : Nat) (ha : 0 < a) (g : Nat → Nat)
    (hg : ∀ n, g n = u8 ((n / a) % 8)) (y : Nat) (hy : 0 < y)
    (h1 : g y = 0) (h2 : ¬ g (y - 1) = 0) :
    y % (a * 8) = 0 ∨ y % (a * 8) = 2 * a := by
  have i1 := (zp_d0_iff a ha g hg y).1 h1
  have i2 : ¬ ((y - 1) % (a * 8) < a ∨
      (2 * a ≤ (y - 1) % (a * 8) ∧ (y - 1) % (a * 8) < 3 * a)) :=
    fun h => h2 ((zp_d0_iff a ha g hg (y - 1)).2 h)
  have hB : 0 < a * 8 := by omega
  have hdm := Nat.div_add_mod y (a * 8)
  have hlt := Nat.mod_lt y hB
  by_cases hr : y % (a * 8) = 0
  · exact Or.inl hr
  · right
    have key : (y - 1) % (a * 8) = y % (a * 8) - 1 := by
      have e : y - 1 = a * 8 * (y / (a * 8)) + (y % (a * 8) - 1) := by omega
      rw [e, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [key] at i2
    omega

/-- `d = 0`: `Z` is purely periodic with least period `8a`. -/
theorem zp_d0 (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) (hd0 : mainDist a p = 0) :
    IsLeastPreperiod (zeroInd a p) 0 ∧ IsLeastEventualPeriod (zeroInd a p) (8 * a) := by
  obtain ⟨c1, _, _⟩ := (ws2_main_theorem a p ha hp).2.2 hd0
  have g1 : ∀ n, grundy (S a p) n = u8 ((n / a) % 8) := fun n => by
    rw [c1 n, mt_prefix_pure a n (by omega)]
  have zper : ∀ n, zeroInd a p (n + 8 * a) = zeroInd a p n := by
    intro n
    have d1 : (n + 8 * a) / a = n / a + 8 := Nat.add_mul_div_right n 8 (by omega)
    have v1 := zp_val a p (n + 8 * a)
    have v2 := zp_val a p n
    have w1 := g1 (n + 8 * a)
    have w2 := g1 n
    rw [d1] at w1
    have m8 : (n / a + 8) % 8 = (n / a) % 8 := by omega
    rw [m8] at w1
    omega
  refine ⟨⟨⟨8 * a, by omega, fun n _ => zper n⟩, fun M t _ => Nat.zero_le _⟩,
    ⟨⟨0, by omega, fun n _ => zper n⟩, ?_⟩⟩
  intro t N0 ht
  obtain ⟨htpos, ht'⟩ := ht
  have hB : 0 < a * 8 := by omega
  have hE : ∀ n, N0 ≤ n → (grundy (S a p) (n + t) = 0 ↔ grundy (S a p) n = 0) := by
    intro n hn
    have h := ht' n hn
    have v1 := zp_val a p (n + t)
    have v2 := zp_val a p n
    omega
  -- x1 = 8a (N0 + 1), a multiple of 8a above N0
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = a * 8 * (N0 + 1) := ⟨_, rfl⟩
  have hx1ge : N0 + 1 ≤ x1 := by
    rw [hx1]
    calc N0 + 1 = 1 * (N0 + 1) := (Nat.one_mul _).symm
      _ ≤ a * 8 * (N0 + 1) := Nat.mul_le_mul_right _ (by omega)
  have hx1mod : ∀ s, (x1 + s) % (a * 8) = s % (a * 8) := by
    intro s; rw [hx1, Nat.mul_add_mod]
  have hx1m1 : (x1 - 1) % (a * 8) = a * 8 - 1 := by
    have e : x1 - 1 = a * 8 * N0 + (a * 8 - 1) := by
      rw [hx1, Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  -- first rising edge at x1 + t
  have A1 : grundy (S a p) x1 = 0 := by
    have e0 : x1 % (a * 8) = 0 := by rw [hx1]; exact Nat.mul_mod_right _ _
    rw [zp_d0_iff a (by omega) _ g1, e0]; omega
  have A2 : ¬ grundy (S a p) (x1 - 1) = 0 := by
    rw [zp_d0_iff a (by omega) _ g1, hx1m1]; omega
  have y1 : grundy (S a p) (x1 + t) = 0 := (hE x1 (by omega)).2 A1
  have y2 : ¬ grundy (S a p) (x1 + t - 1) = 0 := by
    have e : x1 + t - 1 = x1 - 1 + t := by omega
    rw [e]
    exact fun h => A2 ((hE (x1 - 1) (by omega)).1 h)
  have R1 := zp_edge a (by omega) _ g1 (x1 + t) (by omega) y1 y2
  rw [hx1mod t] at R1
  -- second rising edge at x1 + 2a + t
  have B1 : grundy (S a p) (x1 + 2 * a) = 0 := by
    rw [zp_d0_iff a (by omega) _ g1, hx1mod (2 * a), Nat.mod_eq_of_lt (by omega)]; omega
  have B2 : ¬ grundy (S a p) (x1 + 2 * a - 1) = 0 := by
    have e : x1 + 2 * a - 1 = x1 + (2 * a - 1) := by omega
    rw [e, zp_d0_iff a (by omega) _ g1, hx1mod, Nat.mod_eq_of_lt (by omega)]; omega
  have z1 : grundy (S a p) (x1 + 2 * a + t) = 0 := (hE (x1 + 2 * a) (by omega)).2 B1
  have z2 : ¬ grundy (S a p) (x1 + 2 * a + t - 1) = 0 := by
    have e : x1 + 2 * a + t - 1 = x1 + 2 * a - 1 + t := by omega
    rw [e]
    exact fun h => B2 ((hE (x1 + 2 * a - 1) (by omega)).1 h)
  have R2 := zp_edge a (by omega) _ g1 (x1 + 2 * a + t) (by omega) z1 z2
  have e2 : x1 + 2 * a + t = x1 + (2 * a + t) := by omega
  rw [e2, hx1mod] at R2
  -- t mod 8a = 0
  have hdm := Nat.div_add_mod t (a * 8)
  have hlt := Nat.mod_lt t hB
  have hr0 : t % (a * 8) = 0 := by
    rcases R1 with h | h
    · exact h
    · exfalso
      have e : 2 * a + t = a * 8 * (t / (a * 8)) + 4 * a := by omega
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at R2
      omega
  have hs : 0 < t / (a * 8) := by
    refine Classical.byContradiction fun hc => ?_
    have : t / (a * 8) = 0 := Nat.eq_zero_of_not_pos hc
    rw [this] at hdm
    omega
  have hge : a * 8 ≤ a * 8 * (t / (a * 8)) := by
    calc a * 8 = a * 8 * 1 := (Nat.mul_one _).symm
      _ ≤ a * 8 * (t / (a * 8)) := Nat.mul_le_mul_left _ hs
  omega

-- BEGIN ZERO THEOREM
/-- **Corollary 5.4** (manuscript v0.8, `cor:outcome`): positions of value zero.
Sprague–Grundy sequence `g = g_{S(a,p)}`, `a ≥ 1`, `p > 2a`, `Z(n) = [g(n) = 0]`.
* `de > 0`: `Z` has least preperiod `N - a` and least eventual period `P_min`.
* `e = 0`: `Z` is purely periodic with least period `2a`.
* `d = 0`: `Z` is purely periodic with least period `8a`. -/
theorem ws2_zero_positions (a p : Nat) (ha : 1 ≤ a) (hp : 2 * a < p) :
    (0 < mainDist a p → 0 < mainE a p →
      IsLeastPreperiod (zeroInd a p) (mainN a p - a) ∧
      IsLeastEventualPeriod (zeroInd a p) (mainPmin a p)) ∧
    (mainE a p = 0 →
      IsLeastPreperiod (zeroInd a p) 0 ∧
      IsLeastEventualPeriod (zeroInd a p) (2 * a)) ∧
    (mainDist a p = 0 →
      IsLeastPreperiod (zeroInd a p) 0 ∧
      IsLeastEventualPeriod (zeroInd a p) (8 * a))  := by
  refine ⟨fun hd he => zp_pos a p ha hp hd he, fun he0 => zp_e0 a p ha hp he0,
    fun hd0 => zp_d0 a p ha hp hd0⟩
-- END ZERO THEOREM

end WS2Full
