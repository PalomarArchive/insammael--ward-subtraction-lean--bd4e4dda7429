module

public import WS2Full.In.Defs

@[expose] public section

/-! # M4: the parameters `k = ⌊(a-1)/d⌋`, `h = a - kd` (§4 preamble) -/

namespace WS2Full
namespace In

/-- `a = k d + h` with `1 ≤ h ≤ d` and `k ≥ 2` whenever `0 < 2d < a`. -/
theorem inParam (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    a = inK a d * d + inH a d ∧ 1 ≤ inH a d ∧ inH a d ≤ d ∧ 2 ≤ inK a d := by
  unfold inH inK
  have h1 : (a - 1) / d * d ≤ a - 1 := Nat.div_mul_le_self (a - 1) d
  have h2 : a - 1 < ((a - 1) / d + 1) * d := by
    have := Nat.lt_mul_div_succ (a - 1) hd; rwa [Nat.mul_comm] at this
  have h3 : 2 ≤ (a - 1) / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2
  refine ⟨by omega, by omega, by omega, h3⟩

private theorem ws2p_nminus (j f d e a h : Nat) (hf : f + d = 2 * a) (he : e + d = 4 * a)
    (hx : a = j * d + d + h) (hh : 1 ≤ h) (hhd : h ≤ d) :
    (2 * (j + 1) - 1) * e + 2 * a + h = 4 * (j + 1) * f + d - h := by
  have h1 : (2 * (j + 1) - 1) = 2 * j + 1 := by omega
  have h2 : e = 2 * f + d := by omega
  have h3 : (2 * j + 1) * e = 4 * (j * f) + 2 * f + 2 * (j * d) + d := by
    rw [h2]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul, show 2 * (2 * f) = 4 * f by omega]; omega
  have h4 : 4 * (j + 1) * f = 4 * (j * f) + 4 * f := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]
  rw [h1, h3, h4]; omega

private theorem ws2p_nplus (j a d h : Nat) (hx : a = j * d + d + h) (hh : 1 ≤ h) (hhd : h ≤ d) :
    (2 * (j + 1) - 1) * (4 * a + d) + 3 * a = (j + 1) * (8 * a + d) - d - h := by
  have h1 : (2 * (j + 1) - 1) = 2 * j + 1 := by omega
  have h3 : (2 * j + 1) * (4 * a + d) = 8 * (j * a) + 2 * (j * d) + 4 * a + d := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul, show 2 * (4 * a) = 8 * a by omega]; omega
  have h4 : (j + 1) * (8 * a + d) = 8 * (j * a) + j * d + 8 * a + d := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul]; omega
  rw [h1, h3, h4]; omega

/-- Parameter facts asserted in Theorem 1.2 (§1, eqs. (11)–(13)). -/
theorem inband_param_facts (a d : Nat) (hyp : InbandHyp a d) : InbandParameterFacts a d := by
  obtain ⟨hd, had, -⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := inParam a d hd had
  unfold InbandParameterFacts inNminus inNplus
  generalize hk : inK a d = k at *
  generalize hh : inH a d = h at *
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hx : a = j * d + d + h := by rw [Nat.add_mul, Nat.one_mul] at h1; omega
  refine ⟨h4, ?_, h2, h3, h1, ?_, ?_⟩
  · have : (a + d - 1) / d = j + 1 + 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
      · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
    omega
  · have := ws2p_nminus j (2 * a - d) d (4 * a - d) a h (by omega) (by omega) hx h2 h3
    exact this
  · exact ws2p_nplus j a d h hx h2 h3

/-- `δ > 0` iff `k` is odd or `h < d`. -/
theorem delta_pos_iff (a d : Nat) (hd : 0 < d) (had : 2 * d < a) :
    0 < inDelta a d ↔ (inK a d % 2 = 1 ∨ inH a d < d) := by
  obtain ⟨-, h2, h3, -⟩ := inParam a d hd had
  unfold inDelta
  by_cases hk : inK a d % 2 = 1
  · rw [if_pos hk]; omega
  · rw [if_neg hk]; omega

/-- The case `δ = 0` of Theorem 1.2: `k` even, `h = d`, hence `d = 1` by `gcd(a,d) = 1`. -/
theorem delta_zero (a d : Nat) (hyp : InbandHyp a d) (h0 : inDelta a d = 0) :
    d = 1 ∧ inH a d = 1 ∧ a = inK a d + 1 ∧ a % 2 = 1 ∧ inK a d % 2 = 0 := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := inParam a d hd had
  unfold inDelta at h0
  generalize hk : inK a d = k at *
  generalize hh : inH a d = h at *
  by_cases hko : k % 2 = 1
  · rw [if_pos hko] at h0; omega
  · rw [if_neg hko] at h0
    have hhd : h = d := by omega
    subst hhd
    have hdvd : h ∣ a := ⟨k + 1, by rw [h1, Nat.mul_add, Nat.mul_one, Nat.mul_comm]⟩
    have : Nat.gcd a h = h := Nat.gcd_eq_right hdvd
    have hd1 : h = 1 := by omega
    subst hd1
    refine ⟨rfl, rfl, by omega, by omega, by omega⟩

end In
end WS2Full
