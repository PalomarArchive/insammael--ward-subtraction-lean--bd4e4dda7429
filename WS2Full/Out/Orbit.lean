module

public import WS2Full.Out.TwoMove

@[expose] public section

/-! # M3: initial discrepancy and the six-point orbit (Lemmas 3.2, 3.3) -/

namespace WS2Full
namespace Out

private theorem orb_rlt (a p : Nat) (ha : 0 < a) : rOf a p < 2 * a := by
  unfold rOf; exact Nat.mod_lt _ (by omega)

private theorem orb_decomp (a p : Nat) : 2 * a * mOf a p + rOf a p = p := by
  unfold mOf rOf; exact Nat.div_add_mod p (2 * a)

private theorem orb_m_pos (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) : 1 ≤ mOf a p := by
  unfold mOf
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

private theorem orb_p_form1 (a p k : Nat) (hk : mOf a p = k + 1) :
    p = 2 * (a * k) + 2 * a + rOf a p := by
  have h := orb_decomp a p
  rw [hk, Nat.mul_add, Nat.mul_assoc] at h
  omega

private theorem orb_p_form2 (a p k : Nat) (hk : mOf a p = k + 2) :
    p = 2 * (a * k) + 4 * a + rOf a p := by
  have h := orb_decomp a p
  rw [hk, Nat.mul_add, Nat.mul_assoc] at h
  omega

private theorem orb_Qc_p {a p : Nat} (hp : 0 < p) {w z : Nat} (h : w = z + p) :
    Qc a p w = Qc a p z := by
  subst h; exact Qc_add_p a p z hp

private theorem orb_par_shift (a k y : Nat) (ha : 0 < a) :
    ((2 * (a * k) + y) / a) % 2 = (y / a) % 2 := by
  have : 2 * (a * k) = a * (2 * k) := by rw [Nat.mul_left_comm]
  rw [this, Nat.mul_add_div ha]
  generalize y / a = q
  omega

private theorem orb_par3 (a y : Nat) (ha : 0 < a) (hy : y < 3 * a) :
    (y / a) % 2 = if (a ≤ y ∧ y < 2 * a) then 1 else 0 := by
  by_cases h1 : y < a
  · rw [Nat.div_eq_of_lt h1, if_neg (by omega)]
  · by_cases h2 : y < 2 * a
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), if_pos (by omega)]
    · rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega), if_neg (by omega)]

private theorem orb_inL_iff (a p x : Nat) (ha : 0 < a) (hx : x < a) :
    inL a p x ↔ (a ≤ rOf a p + x ∧ rOf a p + x < 2 * a) := by
  have := orb_rlt a p ha
  unfold inL ell ee
  generalize rOf a p = r at *
  omega

theorem inL_lt (a p x : Nat) (ha : 0 < a) (hx : inL a p x) : x < a := by
  have := orb_rlt a p ha
  unfold inL ell ee at hx
  generalize rOf a p = r at *
  omega

/-- `h` is `p`-periodic. -/
theorem hh_add_p (a p n : Nat) (hp : 0 < p) : hh a p (n + p) = hh a p n := by
  unfold hh
  exact orb_Qc_p hp (by omega)

/-- `h(n) = t(n - 2a)` for `n ≥ 2a`. -/
theorem hh_eq_Qc (a p n : Nat) (hp : 2 * a < p) (hn : 2 * a ≤ n) :
    hh a p n = Qc a p (n - 2 * a) := by
  unfold hh
  exact orb_Qc_p (by omega) (by omega)

/-- eq. (19): `h(n) = mex{h(n-a), h(n-W), h(n-c)}` (for `n ≥ c`, where all three moves are
legal). -/
theorem H_three (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (n : Nat) (hn : 2 * p - a ≤ n) :
    hh a p n = mex [hh a p (n - a), hh a p (n - (a + p)), hh a p (n - (2 * p - a))] := by
  have hp0 : 0 < p := by omega
  have key := Qc_cyclic a p ha hp (n + (p - 2 * a))
  have e1 : hh a p (n - a) = hh a p (n - (a + p)) := by
    unfold hh; exact orb_Qc_p hp0 (by omega)
  have e3 : Qc a p (n + (p - 2 * a) + (p - a)) = hh a p (n - a) := by
    unfold hh; exact orb_Qc_p hp0 (by omega)
  have e2 : Qc a p (n + (p - 2 * a) + a) = hh a p (n - (2 * p - a)) := by
    unfold hh
    rw [orb_Qc_p hp0 (z := n - (2 * p - a) + (p - 2 * a) + p) (by omega)]
    exact orb_Qc_p hp0 (by omega)
  show Qc a p (n + (p - 2 * a)) = _
  rw [key, e3, e2, e1]
  apply mex_congr
  intro k
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h

private theorem orb_mex_nil : mex ([] : List Nat) = 0 :=
  (mex_eq_iff [] 0).2 ⟨by simp, fun k hk => by omega⟩

private theorem orb_mex_0 : mex [0] = 1 := by
  rw [mex_eq_iff]
  refine ⟨by simp, fun k hk => ?_⟩
  have : k = 0 := by omega
  subst this; simp

private theorem orb_mex_1 : mex [1] = 0 := by
  rw [mex_eq_iff]
  refine ⟨by simp, fun k hk => by omega⟩

private theorem orb_mex_00 : mex [0, 0] = 1 := by
  rw [mex_eq_iff]
  refine ⟨by simp, fun k hk => ?_⟩
  have : k = 0 := by omega
  subst this; simp

private theorem orb_mex_10 : mex [1, 0] = 2 := by
  rw [mex_eq_iff]
  refine ⟨by simp, fun k hk => ?_⟩
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> simp

private theorem orb_g_low (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) :
    ∀ n, n < a + p → grundy (S a p) n = (n / a) % 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rw [grundy_S_eq a p ha (by omega)]
    unfold opts3
    by_cases h1 : a ≤ n
    · rw [if_pos h1, if_neg (by omega : ¬ (a + p ≤ n)), if_neg (by omega : ¬ (2 * p - a ≤ n))]
      rw [ih (n - a) (by omega) (by omega)]
      have hd : n / a = (n - a) / a + 1 := by
        calc n / a = ((n - a) + a) / a := by rw [Nat.sub_add_cancel h1]
          _ = (n - a) / a + 1 := Nat.add_div_right _ ha
      rw [hd]
      generalize (n - a) / a = q
      rcases Nat.mod_two_eq_zero_or_one q with h | h
      · have : (q + 1) % 2 = 1 := by omega
        rw [h, this]; simp only [List.append_nil]; exact orb_mex_0
      · have : (q + 1) % 2 = 0 := by omega
        rw [h, this]; simp only [List.append_nil]; exact orb_mex_1
    · rw [if_neg h1, if_neg (by omega : ¬ (a + p ≤ n)), if_neg (by omega : ¬ (2 * p - a ≤ n))]
      rw [Nat.div_eq_of_lt (by omega)]
      exact orb_mex_nil

/-- `g = K = 0^a 1^a` on `[0, 2a)` (only the move `a` is legal there). -/
theorem grundy_S_initial (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (x : Nat) (hx : x < 2 * a) :
    grundy (S a p) x = (x / a) % 2 :=
  orb_g_low a p ha hp x (by omega)

private theorem orb_slide_aux (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) :
    ∀ n, 2 * a ≤ n → n < 2 * p - a → grundy (S a p) n = Qc a p (n - 2 * a) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h1 h2
    by_cases hlt : n < a + p
    · rw [orb_g_low a p ha hp n hlt, Qc_prefix a p ha hp (n - 2 * a) (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, k = n - 2 * a := ⟨_, rfl⟩
      have hn' : n = k + 2 * a := by omega
      rw [← hk, hn', Nat.add_mul_div_right k 2 ha]
      generalize k / a = q
      omega
    · rw [grundy_S_eq a p ha (by omega)]
      unfold opts3
      rw [if_pos (by omega : a ≤ n), if_pos (by omega : a + p ≤ n),
        if_neg (by omega : ¬ (2 * p - a ≤ n))]
      rw [ih (n - a) (by omega) (by omega) (by omega)]
      rw [orb_g_low a p ha hp (n - (a + p)) (by omega),
        ← Qc_prefix a p ha hp (n - (a + p)) (by omega)]
      have key := Qc_cyclic a p ha hp (n - 2 * a)
      have e3 : Qc a p (n - 2 * a + (p - a)) = Qc a p (n - a - 2 * a) :=
        orb_Qc_p (by omega) (by omega)
      have e2 : Qc a p (n - 2 * a + a) = Qc a p (n - (a + p)) :=
        orb_Qc_p (by omega) (by omega)
      rw [key, e3, e2]
      simp

/-- Lemma 3.2 (slide): `g = h` on `[2a, c)`. -/
theorem slide (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (n : Nat) (h1 : 2 * a ≤ n)
    (h2 : n < 2 * p - a) : grundy (S a p) n = hh a p n := by
  rw [hh_eq_Qc a p n hp h1]
  exact orb_slide_aux a p ha hp n h1 h2

/-- Lemma 3.2, eq. (21): the values of `h` on `[0, 2a)`. -/
theorem hh_initial (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (x : Nat) (hx : x < a) :
    hh a p x = (if inL a p x then 1 else 0) ∧
    hh a p (a + x) = (if inL a p x then 2 else 1) := by
  have hp0 : 0 < p := by omega
  have hr := orb_rlt a p ha
  have hm := orb_m_pos a p ha hp
  have hx1 : hh a p x = (if inL a p x then 1 else 0) := by
    unfold hh
    rw [Qc_prefix a p ha hp _ (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, mOf a p = k + 1 := ⟨mOf a p - 1, by omega⟩
    have hpf := orb_p_form1 a p k hk
    have e : x + (p - 2 * a) = 2 * (a * k) + (rOf a p + x) := by omega
    rw [e, orb_par_shift a k _ ha, orb_par3 a _ ha (by omega)]
    have := (orb_inL_iff a p x ha hx)
    by_cases h : inL a p x
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  refine ⟨hx1, ?_⟩
  have key := Qc_cyclic a p ha hp (x + (p - a))
  have e1 : Qc a p (x + (p - a) + (p - a)) = hh a p x := by
    unfold hh; exact orb_Qc_p hp0 (by omega)
  have e2 : Qc a p (x + (p - a) + a) = Qc a p x := orb_Qc_p hp0 (by omega)
  have e3 : Qc a p x = 0 := by
    rw [Qc_prefix a p ha hp x (by omega), Nat.div_eq_of_lt hx]
  have e4 : hh a p (a + x) = Qc a p (x + (p - a)) := by
    unfold hh; congr 1; omega
  rw [e4, key, e1, e2, e3, hx1]
  by_cases h : inL a p x
  · rw [if_pos h, if_pos h]; exact orb_mex_10
  · rw [if_neg h, if_neg h]; exact orb_mex_00

/-- Lemma 3.2, eq. (22): the four-point orbit `h(x-a), h(x), h(x+a), h(x+2a) = 0,1,2,0`. -/
theorem four_orbit (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (x : Nat) (hx : inL a p x) :
    hh a p (x + (p - a)) = 0 ∧ hh a p x = 1 ∧ hh a p (x + a) = 2 ∧ hh a p (x + 2 * a) = 0 := by
  have hp0 : 0 < p := by omega
  have hxa : x < a := inL_lt a p x ha hx
  obtain ⟨i1, i2⟩ := hh_initial a p ha hp x hxa
  rw [if_pos hx] at i1 i2
  have key := Qc_cyclic a p ha hp (x + (p - 2 * a))
  have e1 : hh a p (x + (p - a)) = Qc a p (x + (p - 2 * a) + (p - a)) := by
    unfold hh; congr 1; omega
  have e2 : Qc a p (x + (p - 2 * a) + a) = 2 := by
    have h : Qc a p (a + x + (p - 2 * a)) = 2 := i2
    rw [show x + (p - 2 * a) + a = a + x + (p - 2 * a) by omega]; exact h
  have e0 : hh a p x = Qc a p (x + (p - 2 * a)) := rfl
  rw [← e1, e2, ← e0, i1] at key
  have h := (mex_eq_iff [hh a p (x + (p - a)), 2] 1).1 key.symm
  have h0 := h.2 0 (by omega)
  simp at h0
  have h3 : hh a p (x + 2 * a) = 0 := by
    unfold hh
    rw [orb_Qc_p hp0 (z := x) (by omega), Qc_prefix a p ha hp x (by omega),
      Nat.div_eq_of_lt hxa]
  have h2' : hh a p (x + a) = 2 := by rw [Nat.add_comm]; exact i2
  exact ⟨by omega, i1, h2', h3⟩

/-- Lemma 3.3, eq. (24): out of band, `h(x-3a) = 0` and `h(x-2a) = 1` on `L`. -/
theorem six_orbit (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p)
    (x : Nat) (hx : inL a p x) :
    hh a p (x + (2 * p - 3 * a)) = 0 ∧ hh a p (x + (p - 2 * a)) = 1 := by
  have hp0 : 0 < p := by omega
  have hxa : x < a := inL_lt a p x ha hx
  have hr := orb_rlt a p ha
  have hm := orb_m_pos a p ha hp
  have hxi := (orb_inL_iff a p x ha hxa).1 hx
  rcases Nat.lt_or_ge 1 (mOf a p) with hm2 | hm1
  · obtain ⟨k, hk⟩ : ∃ k, mOf a p = k + 2 := ⟨mOf a p - 2, by omega⟩
    have hpf := orb_p_form2 a p k hk
    constructor
    · unfold hh
      rw [orb_Qc_p hp0 (z := 2 * (a * k) + (rOf a p + x - a) + p) (by omega),
        orb_Qc_p hp0 (z := 2 * (a * k) + (rOf a p + x - a)) (by omega),
        Qc_prefix a p ha hp _ (by omega), orb_par_shift a k _ ha,
        Nat.div_eq_of_lt (by omega)]
    · unfold hh
      rw [orb_Qc_p hp0 (z := 2 * (a * k) + (rOf a p + x)) (by omega),
        Qc_prefix a p ha hp _ (by omega), orb_par_shift a k _ ha,
        orb_par3 a _ ha (by omega), if_pos (by omega)]
  · have hm1' : mOf a p = 1 := by omega
    have hpf : p = 2 * a + rOf a p := by
      have h := orb_decomp a p
      rw [hm1'] at h; omega
    have hob : 2 * rOf a p ≤ a ∨ 3 * a ≤ 2 * rOf a p := by
      unfold OutBandCond dist3 at hout
      omega
    have hv0 : Qc a p (x + 2 * rOf a p - a) = 0 := by
      rw [Qc_prefix a p ha hp _ (by omega), orb_par3 a _ ha (by omega), if_neg (by omega)]
    constructor
    · unfold hh
      rw [orb_Qc_p hp0 (z := x + 2 * rOf a p - a) (by omega)]
      exact hv0
    · unfold hh
      have key := Qc_cyclic a p ha hp (2 * rOf a p + x)
      have e3 : Qc a p (2 * rOf a p + x + (p - a)) = 0 := by
        rw [orb_Qc_p hp0 (z := x + 2 * rOf a p - a) (by omega)]
        exact hv0
      have e2 : Qc a p (2 * rOf a p + x + a) = 0 := by
        rw [orb_Qc_p hp0 (z := rOf a p + x - a) (by omega),
          Qc_prefix a p ha hp _ (by omega), Nat.div_eq_of_lt (by omega)]
      have e1 : x + (p - 2 * a) + (p - 2 * a) = 2 * rOf a p + x := by omega
      rw [e1, key, e3, e2]
      exact orb_mex_00

end Out
end WS2Full
