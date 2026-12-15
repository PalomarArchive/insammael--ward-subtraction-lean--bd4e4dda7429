module

public import WS2Full.Unified
public import WS2Full.Basic

@[expose] public section

/-!
# U5e: scaling layer for the unified statement (v0.5 Lemma 5.2, `lem:scaling`)

Generic copy of `Basic.scale_least` for an arbitrary sequence `f0` that is not eventually constant
(used for the parity sequence `g mod 2`), and the homogeneity of the parameters
`d, r, ℓ, e, σ, κ, h, δ, N₀, N, c` under `(a,p) ↦ (q a, q p)`.
-/

namespace WS2Full.Hand

open WS2Full

/-- Periods of the stretched sequence `n ↦ g0 (n / e)` come from periods of `g0`. -/
theorem us_period_back (g0 : Nat → Nat) (e : Nat) (he : 0 < e)
    (hnc : ¬ ∃ M1, ∀ m, M1 ≤ m → g0 (m + 1) = g0 m) (M t : Nat)
    (hper : PeriodicFrom (fun n => g0 (n / e)) M t) :
    ∃ t0, t = e * t0 ∧ PeriodicFrom g0 (M / e) t0 := by
  have ht0 := hper.1
  have hdm := Nat.div_add_mod t e
  have hr : t % e < e := Nat.mod_lt _ he
  have hdiv : ∀ m x, x < e → (e * m + x) / e = m := by
    intro m x hx
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hx, Nat.zero_add]
  generalize hq : t / e = q at hdm
  generalize hr' : t % e = r at hdm hr
  have hr0 : r = 0 := by
    refine Classical.byContradiction fun hrne => ?_
    have hA : ∀ m', M ≤ m' → g0 (m' + q) = g0 m' := by
      intro m' hm'
      have hge : m' ≤ e * m' := Nat.le_mul_of_pos_left _ he
      have := hper.2 (e * m') (by omega)
      simp only at this
      have e1 : e * m' + t = e * (m' + q) + r := by
        rw [Nat.mul_add]; omega
      rw [e1, hdiv _ _ hr, Nat.mul_div_cancel_left _ he] at this
      exact this
    have hB : ∀ m', M ≤ m' → g0 (m' + q + 1) = g0 m' := by
      intro m' hm'
      have hge : m' ≤ e * m' := Nat.le_mul_of_pos_left _ he
      have := hper.2 (e * m' + (e - 1)) (by omega)
      simp only at this
      have e1 : e * m' + (e - 1) + t = e * (m' + q + 1) + (r - 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have e2 : (e * m' + (e - 1)) / e = m' := hdiv _ _ (by omega)
      rw [e1, hdiv _ _ (by omega), e2] at this
      exact this
    apply hnc
    refine ⟨M + q, fun m hm => ?_⟩
    have h1 := hB (m - q) (by omega)
    have h2 := hA (m - q) (by omega)
    have e : m - q + q = m := by omega
    rw [e] at h1 h2
    rw [h1, h2]
  subst hr0
  have ht : t = e * q := by omega
  refine ⟨q, ht, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0; simp at ht; omega
    · exact hq0
  · intro m' hm'
    by_cases hle : M ≤ e * m'
    · have := hper.2 (e * m') hle
      simp only at this
      rw [ht, ← Nat.mul_add, Nat.mul_div_cancel_left _ he, Nat.mul_div_cancel_left _ he] at this
      exact this
    · have hm'2 : m' ≤ M / e := (Nat.le_div_iff_mul_le he).mpr (by rw [Nat.mul_comm]; omega)
      have hm'3 : m' = M / e := by omega
      subst hm'3
      have := hper.2 M (Nat.le_refl _)
      simp only at this
      rw [ht, Nat.add_mul_div_left _ _ he] at this
      exact this


/-- Generic form of `scale_least` for any sequence `f0` that is not eventually constant. -/
theorem us_scale_least (f0 : Nat → Nat) (e : Nat) (he : 0 < e)
    (hnc : ¬ ∃ M1, ∀ m, M1 ≤ m → f0 (m + 1) = f0 m) :
    (∀ N0, IsLeastPreperiod f0 N0 → IsLeastPreperiod (fun n => f0 (n / e)) (e * N0)) ∧
    (∀ P0, IsLeastEventualPeriod f0 P0 → IsLeastEventualPeriod (fun n => f0 (n / e)) (e * P0)) ∧
    (∀ t, (∃ N', PeriodicFrom (fun n => f0 (n / e)) N' t) → ∃ t0, t = e * t0 ∧ ∃ N', PeriodicFrom f0 N' t0) ∧
    (∀ t0, (∃ N', PeriodicFrom f0 N' t0) → ∃ N', PeriodicFrom (fun n => f0 (n / e)) N' (e * t0)) := by
  -- forward direction of periodicity
  have fwd : ∀ N0 t0, PeriodicFrom (f0) N0 t0 →
      PeriodicFrom (fun n => f0 (n / e)) (e * N0) (e * t0) := by
    intro N0 t0 h
    refine ⟨Nat.mul_pos he h.1, ?_⟩
    intro n hn
    simp only
    have e1 : (n + e * t0) / e = n / e + t0 := by
      rw [Nat.add_mul_div_left _ _ he]
    rw [e1]
    apply h.2
    exact (Nat.le_div_iff_mul_le he).mpr (by rw [Nat.mul_comm]; exact hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N0 hN0
    refine ⟨?_, ?_⟩
    · obtain ⟨t0, ht0⟩ := hN0.1
      exact ⟨e * t0, fwd N0 t0 ht0⟩
    · intro M t ht
      obtain ⟨t0, _, hper0⟩ := us_period_back _ e he hnc M t ht
      have := hN0.2 (M / e) t0 hper0
      have h2 : N0 * e ≤ M := (Nat.le_div_iff_mul_le he).mp this
      rw [Nat.mul_comm]; exact h2
  · intro P0 hP0
    refine ⟨?_, ?_⟩
    · obtain ⟨N0, hN0⟩ := hP0.1
      exact ⟨e * N0, fwd N0 P0 hN0⟩
    · intro t M ht
      obtain ⟨t0, ht0, hper0⟩ := us_period_back _ e he hnc M t ht
      have := hP0.2 t0 (M / e) hper0
      rw [ht0]
      exact Nat.mul_le_mul_left e this
  · rintro t ⟨M, ht⟩
    obtain ⟨t0, ht0, hper0⟩ := us_period_back _ e he hnc M t ht
    exact ⟨t0, ht0, _, hper0⟩
  · rintro t0 ⟨N0, h⟩
    exact ⟨e * N0, fwd N0 t0 h⟩


/-! ### Homogeneity of the parameters -/

theorem us_dist3 (q a0 p0 : Nat) : dist3 (q * a0) (q * p0) = q * dist3 a0 p0 := by
  unfold dist3
  have : ((q * p0 : Nat) : Int) - 3 * ((q * a0 : Nat) : Int) = (q : Int) * ((p0 : Int) - 3 * (a0 : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub, Int.mul_left_comm]
  rw [this, Int.natAbs_mul]
  rfl

theorem us_D (q a0 p0 : Nat) : uD (q * a0) (q * p0) = q * uD a0 p0 := us_dist3 q a0 p0

theorem us_R (q a0 p0 : Nat) : uR (q * a0) (q * p0) = q * uR a0 p0 := by
  unfold uR
  rw [Nat.mul_left_comm 2 q a0]
  exact Nat.mul_mod_mul_left q p0 (2 * a0)

theorem us_Ell (q a0 p0 : Nat) : uEll (q * a0) (q * p0) = q * uEll a0 p0 := by
  unfold uEll; rw [us_R, Nat.mul_sub]

theorem us_E (q a0 p0 : Nat) : uE (q * a0) (q * p0) = q * uE a0 p0 := by
  unfold uE; rw [us_R, Nat.mul_left_comm 2 q a0, ← Nat.mul_sub]
  rcases Nat.le_total (uR a0 p0) (2 * a0 - uR a0 p0) with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left q h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_left q h)]

theorem us_Sigma (q a0 p0 : Nat) (hq : 0 < q) : uSigma (q * a0) (q * p0) = uSigma a0 p0 := by
  unfold uSigma
  have h3 : 3 * (q * a0) = q * (3 * a0) := Nat.mul_left_comm 3 q a0
  rw [h3]
  by_cases h : p0 < 3 * a0
  · rw [if_pos h, if_pos (Nat.mul_lt_mul_of_pos_left h hq)]
  · rw [if_neg h, if_neg (fun h' => h (Nat.lt_of_mul_lt_mul_left h'))]

theorem us_Kappa (q a0 p0 : Nat) (hq : 0 < q) (hd : 0 < uD a0 p0) :
    uKappa (q * a0) (q * p0) = uKappa a0 p0 := by
  unfold uKappa
  have hD : uD (q * a0) (q * p0) = q * uD a0 p0 := us_dist3 q a0 p0
  have hE : uE (q * a0) (q * p0) = q * uE a0 p0 := us_E q a0 p0
  rw [hD, hE]
  obtain ⟨x, hx⟩ : ∃ x, uE a0 p0 + uD a0 p0 = x + 1 := ⟨uE a0 p0 + uD a0 p0 - 1, by omega⟩
  have hx1 : uE a0 p0 + uD a0 p0 - 1 = x := by omega
  have hx2 : q * uE a0 p0 + q * uD a0 p0 - 1 = q * x + (q - 1) := by
    have := congrArg (q * ·) hx
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [hx1, hx2, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hq, Nat.div_eq_of_lt (show q - 1 < q by omega), Nat.add_zero]


theorem us_H (q a0 p0 : Nat) (hq : 0 < q) (hd : 0 < uD a0 p0) :
    uH (q * a0) (q * p0) = q * uH a0 p0 := by
  unfold uH
  rw [us_Kappa q a0 p0 hq hd, us_E, us_D, Nat.mul_left_comm (uKappa a0 p0 - 1) q, ← Nat.mul_sub]

theorem us_Delta (q a0 p0 : Nat) (hq : 0 < q) (hd : 0 < uD a0 p0) :
    uDelta (q * a0) (q * p0) = q * uDelta a0 p0 := by
  unfold uDelta
  rw [us_Kappa q a0 p0 hq hd, us_H q a0 p0 hq hd]
  have hD : uD (q * a0) (q * p0) = q * uD a0 p0 := us_dist3 q a0 p0
  rw [hD]
  by_cases h : uKappa a0 p0 % 2 = 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Nat.mul_sub]

theorem us_N0 (q a0 p0 : Nat) : uN0 (q * a0) (q * p0) = q * uN0 a0 p0 := by
  unfold uN0
  rw [us_Ell, us_E, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 2 q p0]

theorem us_c (q a0 p0 : Nat) : 2 * (q * p0) - q * a0 = q * (2 * p0 - a0) := by
  rw [Nat.mul_sub, Nat.mul_left_comm 2 q p0]

theorem us_N (q a0 p0 : Nat) (hq : 0 < q) (hd : 0 < uD a0 p0) :
    uN (q * a0) (q * p0) = q * uN a0 p0 := by
  unfold uN
  rw [us_N0, us_Kappa q a0 p0 hq hd, us_Sigma q a0 p0 hq, us_D]
  have h1 : 2 * (q * a0 + q * p0) - uSigma a0 p0 * (q * uD a0 p0)
      = q * (2 * (a0 + p0) - uSigma a0 p0 * uD a0 p0) := by
    have e1 : 2 * (q * a0 + q * p0) = q * (2 * (a0 + p0)) := by
      rw [← Nat.mul_add, Nat.mul_left_comm]
    rw [e1, Nat.mul_left_comm (uSigma a0 p0) q, ← Nat.mul_sub]
  rw [h1, Nat.mul_left_comm (uKappa a0 p0 - 1) q, ← Nat.mul_add]

end WS2Full.Hand
