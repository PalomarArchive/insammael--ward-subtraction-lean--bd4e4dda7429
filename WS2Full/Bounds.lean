module

public import WS2Full.PaperDefs

@[expose] public section

namespace WS2Full.Paper

private def step (a p : Nat) : Nat :=
  2 * (a + p) - uSigma a p * uD a p

private theorem distCases (a p : Nat) :
    (p < 3 * a ∧ p + uD a p = 3 * a) ∨
      (3 * a ≤ p ∧ p = 3 * a + uD a p) := by
  by_cases hp : p < 3 * a
  · have h := Int.ofNat_natAbs_of_nonpos
      (show (p : Int) - 3 * (a : Int) ≤ 0 by omega)
    change ((uD a p : Nat) : Int) = -((p : Int) - 3 * (a : Int)) at h
    exact Or.inl ⟨hp, by omega⟩
  · have h := Int.ofNat_natAbs_of_nonneg
      (show 0 ≤ (p : Int) - 3 * (a : Int) by omega)
    change ((uD a p : Nat) : Int) = (p : Int) - 3 * (a : Int) at h
    exact Or.inr ⟨by omega, by omega⟩

private theorem nearData (a p : Nat) (hv : Valid a p) (hd : 0 < uD a p)
    (hda : uD a p < a) :
    uE a p = a - uD a p ∧
      ((step a p + 3 * uD a p = 8 * a ∧
        largest a p + 2 * uD a p = 5 * a ∧
        uN0 a p + a = step a p + uD a p) ∨
      (step a p = 8 * a + 2 * uD a p ∧
        largest a p = 5 * a + 2 * uD a p ∧
        uN0 a p + a + uD a p = step a p)) := by
  obtain ⟨ha, hp⟩ := hv
  have hr : uR a p = p - 2 * a := by
    unfold uR
    rw [Nat.mod_eq_sub_mod (show 2 * a ≤ p by omega)]
    apply Nat.mod_eq_of_lt
    rcases distCases a p with h | h <;> omega
  rcases distCases a p with ⟨hsgn, hdist⟩ | ⟨hsgn, hdist⟩
  · have he : uE a p = a - uD a p := by
      unfold uE
      rw [hr, Nat.min_eq_left (by omega)]
      omega
    have hell : uEll a p = uD a p := by unfold uEll; omega
    refine ⟨he, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp only [step, uSigma, if_pos hsgn, Nat.one_mul]
      omega
    · unfold largest
      omega
    · simp only [uN0, he, hell, step, uSigma, if_pos hsgn, Nat.one_mul]
      omega
  · have he : uE a p = a - uD a p := by
      unfold uE
      rw [hr, Nat.min_eq_right (by omega)]
      omega
    have hell : uEll a p = 0 := by unfold uEll; omega
    refine ⟨he, Or.inr ⟨?_, ?_, ?_⟩⟩
    · simp only [step, uSigma, if_neg (Nat.not_lt.mpr hsgn), Nat.zero_mul, Nat.sub_zero]
      omega
    · unfold largest
      omega
    · simp only [uN0, he, hell, step, uSigma, if_neg (Nat.not_lt.mpr hsgn),
        Nat.zero_mul, Nat.sub_zero]
      omega

private theorem nearIndex (a p : Nat) (hd : 0 < uD a p) (hda : uD a p < a)
    (he : uE a p = a - uD a p) :
    0 < uKappa a p ∧
      uKappa a p * uD a p < a ∧
      a ≤ uKappa a p * uD a p + uD a p := by
  -- In the near regime the ceiling for e = a - d is the quotient of a - 1.
  let d := uD a p
  have hk : uKappa a p = (a - 1) / d := by
    unfold uKappa
    rw [he, show a - uD a p + uD a p - 1 = a - 1 by omega]
  have hpos : 0 < uKappa a p := by
    rw [hk]
    exact Nat.div_pos (by dsimp [d]; omega) hd
  have hmod : (a - 1) % d < d := Nat.mod_lt _ hd
  have hsum := Nat.div_add_mod (a - 1) d
  rw [← hk, Nat.mul_comm d] at hsum
  change 0 < uKappa a p ∧
    uKappa a p * d < a ∧ a ≤ uKappa a p * d + d
  exact ⟨hpos, by omega, by omega⟩

private theorem nearOnset (a p : Nat) (hd : 0 < uD a p) (he : 0 < uE a p)
    (hk : 0 < uKappa a p) :
    onset a p + step a p = uN0 a p + uKappa a p * step a p := by
  rw [onset, if_neg (by omega), uN]
  change uN0 a p + (uKappa a p - 1) * step a p + step a p = _
  have h := congrArg (· * step a p)
    (show (uKappa a p - 1) + 1 = uKappa a p by omega)
  simp only [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem farData (a p : Nat) (hv : Valid a p) (hda : a ≤ uD a p) :
    7 ≤ largest a p ∧ largest a p ≤ 7 * uD a p ∧ onset a p ≤ 2 * largest a p := by
  obtain ⟨ha, hp⟩ := hv
  have hdist : p = 3 * a + uD a p := by
    rcases distCases a p with h | h <;> omega
  have hsum : uEll a p + uE a p ≤ a := by
    unfold uEll uE
    by_cases hr : uR a p ≤ a
    · rw [Nat.min_eq_left (by omega)]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  have hk : uKappa a p < 2 := by
    unfold uKappa
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    omega
  have hn : uN a p = uN0 a p := by
    unfold uN
    rw [show uKappa a p - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]
  have hN : onset a p ≤ 2 * p + a := by
    unfold onset
    split
    · omega
    · rw [hn, uN0]
      omega
  unfold largest
  omega

private theorem farApprox (c d n : Nat) (hc : c ≤ 7 * d) (hn : n ≤ 2 * c) :
    25 * d * n ≤ 8 * (c * c) + 500 * d * c ∧
      8 * (c * c) ≤ 25 * d * n + 500 * d * c := by
  have hm := Nat.mul_le_mul_right c hc
  have hN := Nat.mul_le_mul_left d hn
  simp only [Nat.mul_assoc, Nat.mul_left_comm d] at hm hN ⊢
  omega

private theorem nearApprox (a d b c n x : Nat)
    (hda : d ≤ a) (hc : a ≤ c)
    (hx : x ≤ a) (hx' : a ≤ x + d)
    (hb : b ≤ 8 * a + 3 * d) (hb' : 8 * a ≤ b + 3 * d) (hb'' : b ≤ 10 * a)
    (hc₁ : c ≤ 5 * a + 2 * d) (hc₂ : 5 * a ≤ c + 2 * d)
    (hn : d * n ≤ x * b + d * d)
    (hn' : x * b ≤ d * n + a * d + d * d) :
    25 * d * n ≤ 8 * (c * c) + 500 * d * c ∧
      8 * (c * c) ≤ 25 * d * n + 500 * d * c := by
  -- Compare d*n and c*c separately with 8*a*a and 25*a*a.
  have hdd : d * d ≤ a * d := Nat.mul_le_mul_right d hda
  have had : a * d ≤ d * c := by
    rw [Nat.mul_comm d c]
    exact Nat.mul_le_mul_right d hc
  have hdn : d * n ≤ 8 * (a * a) + 4 * (a * d) := by
    have h₁ := Nat.mul_le_mul_right b hx
    have h₂ := Nat.mul_le_mul_left a hb
    simp only [Nat.mul_add, Nat.mul_left_comm a] at h₂
    omega
  have hdn' : 8 * (a * a) ≤ d * n + 15 * (a * d) := by
    have h₁ := Nat.mul_le_mul_right b hx'
    have h₂ := Nat.mul_le_mul_left a hb'
    have h₃ := Nat.mul_le_mul_left d hb''
    simp only [Nat.add_mul] at h₁
    simp only [Nat.mul_add, Nat.mul_left_comm a] at h₂
    simp only [Nat.mul_left_comm d, Nat.mul_comm d a] at h₃
    omega
  have hcA : c * c ≤ 25 * (a * a) + 10 * (a * d) + 2 * (d * c) := by
    have h₁ := Nat.mul_le_mul_right c hc₁
    have h₂ := Nat.mul_le_mul_left (5 * a) hc₁
    simp only [Nat.add_mul, Nat.mul_assoc] at h₁
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm a] at h₂
    omega
  have hcA' : 25 * (a * a) ≤ c * c + 10 * (a * d) + 2 * (d * c) := by
    have h₁ := Nat.mul_le_mul_right c hc₂
    have h₂ := Nat.mul_le_mul_left (5 * a) hc₂
    simp only [Nat.add_mul, Nat.mul_assoc] at h₁
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm a] at h₂
    omega
  simp only [Nat.mul_assoc]
  omega

/-- The two cross-multiplied uniform error bounds of Corollary 5.5. -/
theorem approx (a p : Nat) (hv : Valid a p) (hd : 0 < uD a p) :
    25 * uD a p * onset a p ≤ 8 * (largest a p * largest a p) + 500 * uD a p * largest a p ∧
    8 * (largest a p * largest a p) ≤ 25 * uD a p * onset a p + 500 * uD a p * largest a p := by
  by_cases hda : uD a p < a
  · obtain ⟨he, hdata⟩ := nearData a p hv hd hda
    obtain ⟨hk, hkd, hkd'⟩ := nearIndex a p hd hda he
    have hN := nearOnset a p hd (by omega) hk
    generalize uD a p = d at *
    generalize step a p = b at *
    generalize largest a p = c at *
    generalize onset a p = n at *
    have hbal : n + a ≤ uKappa a p * b + d ∧ uKappa a p * b ≤ n + a + d := by
      rcases hdata with h | h <;> omega
    have hupper := Nat.mul_le_mul_left d hbal.1
    have hlower := Nat.mul_le_mul_left d hbal.2
    simp only [Nat.mul_add, Nat.mul_comm d a, Nat.mul_left_comm d (uKappa a p),
      ← Nat.mul_assoc (uKappa a p)] at hupper hlower
    refine nearApprox a d b c n (uKappa a p * d) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rcases hdata with h | h <;> omega
    · omega
    · exact hkd'
    · rcases hdata with h | h <;> omega
    · rcases hdata with h | h <;> omega
    · rcases hdata with h | h <;> omega
    · rcases hdata with h | h <;> omega
    · rcases hdata with h | h <;> omega
    · omega
    · omega
  · obtain ⟨_, hc, hn⟩ := farData a p hv (by omega)
    exact farApprox (largest a p) (uD a p) (onset a p) hc hn

private theorem unitSharp (a b c n k : Nat) (hk : k + 1 = a)
    (h : (b + 3 = 8 * a ∧ c + 2 = 5 * a ∧ n + a = k * b + 1) ∨
         (b = 8 * a + 2 ∧ c = 5 * a + 2 ∧ n + a + 1 = k * b)) :
    25 * n < 8 * (c * c) := by
  have hkb := congrArg (· * b) hk
  simp only [Nat.add_mul, Nat.one_mul] at hkb
  rcases h with ⟨hb, hc, hn⟩ | ⟨hb, hc, hn⟩
  all_goals
    have hb' := congrArg (a * ·) hb
    have hc' := congrArg (a * ·) hc
    have hcc := congrArg (· * c) hc
    simp only [Nat.mul_add, Nat.mul_left_comm a, Nat.mul_comm a 2,
      Nat.mul_comm a 3, Nat.add_mul, Nat.mul_assoc] at hb' hc' hcc
    omega

private theorem multiSharp (a d b c n k : Nat) (hd : 2 ≤ d) (hk : k * d < a)
    (hn : n ≤ k * b) (hb : 3 * b ≤ 5 * c) (hc : 3 * a ≤ c) (hcpos : 0 < c) :
    25 * n < 8 * (c * c) := by
  have hscaled : 3 * (d * n) < 5 * (a * c) := calc
    3 * (d * n) ≤ 3 * (d * (k * b)) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left d hn)
    _ = (k * d) * (3 * b) := by ac_rfl
    _ ≤ (k * d) * (5 * c) := Nat.mul_le_mul_left _ hb
    _ = 5 * ((k * d) * c) := by ac_rfl
    _ < 5 * (a * c) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hk hcpos) (by decide)
  have hdn := Nat.mul_le_mul_right n hd
  have hcc := Nat.mul_le_mul_right c hc
  rw [Nat.mul_assoc] at hcc
  omega

/-- The strict quadratic bound of Corollary 5.5. -/
theorem sharp (a p : Nat) (hv : Valid a p) :
    25 * onset a p < 8 * (largest a p * largest a p) := by
  by_cases hd : uD a p = 0
  · obtain ⟨ha, hp⟩ := hv
    have hc : 0 < largest a p := by unfold largest; omega
    have hcc := Nat.mul_pos hc hc
    simp only [onset, hd, true_or, if_true, Nat.mul_zero]
    omega
  by_cases hda : uD a p < a
  · have hdpos : 0 < uD a p := by omega
    obtain ⟨he, hdata⟩ := nearData a p hv hdpos hda
    obtain ⟨hk, hkd, hkd'⟩ := nearIndex a p hdpos hda he
    have hN := nearOnset a p hdpos (by omega) hk
    generalize uD a p = d at *
    generalize step a p = b at *
    generalize largest a p = c at *
    generalize onset a p = n at *
    generalize uKappa a p = k at *
    by_cases hd1 : d = 1
    · subst d
      simp only [Nat.mul_one] at hkd hkd'
      apply unitSharp a b c n k (by omega)
      rcases hdata with ⟨hb, hc, hn⟩ | ⟨hb, hc, hn⟩
      · exact Or.inl ⟨hb, hc, by omega⟩
      · exact Or.inr ⟨hb, hc, by omega⟩
    · refine multiSharp a d b c n k (by omega) hkd ?_ ?_ ?_ ?_
      all_goals rcases hdata with h | h <;> omega
  · obtain ⟨hc, _, hn⟩ := farData a p hv (by omega)
    have hcc := Nat.mul_le_mul_right (largest a p) hc
    omega

end WS2Full.Paper
