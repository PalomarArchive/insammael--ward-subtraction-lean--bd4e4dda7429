module

public import WS2Full.Hand.UnifiedProof
public import WS2Full.Hand.UnifiedImplies
public import WS2Full.Hand.UnifiedScale
public import WS2Full.Corollaries

@[expose] public section

/-!
# U5f: `unified_proof_hand : UnifiedStatement` for all `(a,p)` (v0.5 Lemma 5.2 scaling + coprime case)

For `q = gcd(a,p)`, `(a,p) = (q a₀, q p₀)` with `gcd(a₀,p₀) = 1`.  The coprime statement
(`unified_proof_cop`) is carried to `(a,p)` by `g(n) = g₀(⌊n/q⌋)` (Corollary 1.4,
`divisor_scaling_proof`), the generic scaling of least minima for the parity sequence
(`us_scale_least`) and the homogeneity of all parameters (`UnifiedScale`).
-/

namespace WS2Full.Hand

open WS2Full

theorem us_nonconst (g0 f0 : Nat → Nat) (hf : ∀ n, f0 n = g0 n % 2) (P : Nat) (hP : 2 ≤ P)
    (m2 : IsLeastEventualPeriod g0 P)
    (m4 : ∀ t, (∃ N', PeriodicFrom g0 N' t) ↔ (∃ N', PeriodicFrom f0 N' t)) :
    (¬ ∃ M1, ∀ m, M1 ≤ m → g0 (m + 1) = g0 m) ∧ (¬ ∃ M1, ∀ m, M1 ≤ m → f0 (m + 1) = f0 m) := by
  constructor
  · rintro ⟨M1, h⟩
    have := m2.2 1 M1 ⟨by omega, fun n hn => h n hn⟩
    omega
  · rintro ⟨M1, h⟩
    obtain ⟨N', hN'⟩ := (m4 1).2 ⟨M1, by omega, fun n hn => h n hn⟩
    have := m2.2 1 N' hN'
    omega

theorem us_mul_eq_zero {q x : Nat} (hq : 0 < q) (h : q * x = 0) : x = 0 :=
  (Nat.mul_eq_zero.mp h).resolve_left (by omega)

theorem unified_proof_hand : UnifiedStatement := by
  intro a p ha hp
  have hqpos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨q, hq⟩ : ∃ q, Nat.gcd a p = q := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ := Nat.gcd_dvd_left a p
  obtain ⟨p0, hp0⟩ := Nat.gcd_dvd_right a p
  rw [hq] at ha0 hp0 hqpos
  subst ha0 hp0
  have hg0 : Nat.gcd a0 p0 = 1 := by
    rw [Nat.gcd_mul_left] at hq
    have : q * Nat.gcd a0 p0 = q * 1 := by rw [hq, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hqpos this
  have ha00 : 1 ≤ a0 := by
    rcases Nat.eq_zero_or_pos a0 with h | h
    · subst h; simp at ha
    · exact h
  have hp00 : 2 * a0 < p0 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    exact hp
  obtain ⟨C1, C2, C3⟩ := unified_proof_cop a0 p0 ha00 hp00 hg0
  -- Corollary 1.4 for (q a0, q p0)
  have hsc := divisor_scaling_proof (q * a0) (q * p0) ha hp
  simp only [hq, Nat.mul_div_cancel_left _ hqpos] at hsc
  obtain ⟨hs1, hs2, hs3⟩ := hsc
  have hD := us_D q a0 p0
  refine ⟨fun hd he => ?_, fun he0 => ?_, fun hd0 => ?_⟩
  · -- d, e > 0
    have hd0 : 0 < uD a0 p0 := by
      rw [hD] at hd; exact Nat.pos_of_ne_zero (fun h => by rw [h] at hd; simp at hd)
    have he0 : 0 < uE a0 p0 := by
      rw [us_E] at he; exact Nat.pos_of_ne_zero (fun h => by rw [h] at he; simp at he)
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := C1 hd0 he0
    have hPer2 : 2 ≤ uPer a0 p0 := by
      unfold uPer
      by_cases h : 0 < uDelta a0 p0
      · rw [if_pos h]; omega
      · rw [if_neg h, hg0]; omega
    have hfun : (fun n => grundy (S (q * a0) (q * p0)) n % 2) =
        fun n => (fun m => grundy (S a0 p0) m % 2) (n / q) := by
      funext n; rw [hs1 n]
    obtain ⟨nc1, nc2⟩ := us_nonconst (grundy (S a0 p0)) (fun m => grundy (S a0 p0) m % 2)
      (fun _ => rfl) _ hPer2 m2 m4
    have hsl := us_scale_least (fun m => grundy (S a0 p0) m % 2) q hqpos nc2
    have hsg := us_scale_least (grundy (S a0 p0)) q hqpos nc1
    have hgf : grundy (S (q * a0) (q * p0)) = fun n => grundy (S a0 p0) (n / q) := funext hs1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun hg => ?_⟩
    · rw [us_N q a0 p0 hqpos hd0]; exact hs2 _ m1
    · have hDe := us_Delta q a0 p0 hqpos hd0
      unfold uPer
      rw [hDe, hq]
      unfold uPer at m2
      by_cases h : 0 < uDelta a0 p0
      · rw [if_pos h] at m2
        rw [if_pos (Nat.mul_pos hqpos h)]
        exact hs3 _ m2
      · have h0 : uDelta a0 p0 = 0 := by omega
        rw [if_neg h, hg0] at m2
        rw [h0, Nat.mul_zero, if_neg (by omega), Nat.mul_comm 2 q]
        exact hs3 _ m2
    · rw [hfun, us_N q a0 p0 hqpos hd0, us_c, ← Nat.mul_sub]
      exact hsl.1 _ m3
    · intro t
      rw [hfun, hgf]
      constructor
      · intro h
        obtain ⟨t0, ht0, h0⟩ := hsg.2.2.1 t h
        obtain ⟨N', hN'⟩ := (m4 t0).1 h0
        rw [ht0]; exact hsl.2.2.2 t0 ⟨N', hN'⟩
      · intro h
        obtain ⟨t0, ht0, h0⟩ := hsl.2.2.1 t h
        obtain ⟨N', hN'⟩ := (m4 t0).2 h0
        rw [ht0]; exact hsg.2.2.2 t0 ⟨N', hN'⟩
    · intro hδ n hn
      rw [us_Delta q a0 p0 hqpos hd0] at hδ
      have hδ0 := us_mul_eq_zero hqpos hδ
      rw [us_N q a0 p0 hqpos hd0] at hn
      have hn2 : uN a0 p0 ≤ n / q := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [Nat.mul_comm]; exact hn)
      rw [hs1 n, hq, m5 hδ0 _ hn2, hg0, Nat.div_one]
    · have hq1 : q = 1 := by rw [hg] at hq; exact hq.symm
      subst hq1
      rw [Nat.one_mul, Nat.one_mul]
      exact m6
  · have he00 := us_mul_eq_zero hqpos (by rw [← us_E]; exact he0)
    obtain ⟨c1, c2, c3⟩ := unified_e0 a0 p0 ha00 hp00 hg0 he00
    refine ⟨fun n => ?_, ?_, ?_⟩
    · rw [hs1 n, c1, Nat.div_div_eq_div_mul]
    · have := hs2 _ c2; rwa [Nat.mul_zero] at this
    · have := hs3 _ c3; rwa [Nat.mul_left_comm] at this
  · have hd00 := us_mul_eq_zero hqpos (by rw [← hD]; exact hd0)
    obtain ⟨c1, c2, c3⟩ := unified_d0 a0 p0 ha00 hp00 hg0 hd00
    refine ⟨fun n => ?_, ?_, ?_⟩
    · rw [hs1 n, c1, Nat.div_div_eq_div_mul]
    · have := hs2 _ c2; rwa [Nat.mul_zero] at this
    · have := hs3 _ c3; rwa [Nat.mul_left_comm] at this

theorem unified_gen_implies_cop (U : UnifiedStatement) : UnifiedStatementCop := by
  intro a p ha hp hg
  obtain ⟨C1, C2, C3⟩ := U a p ha hp
  refine ⟨fun hd he => ?_, C2, C3⟩
  obtain ⟨⟨m1, m2, m3, m4, m5⟩, m6⟩ := C1 hd he
  exact ⟨m1, m2, m3, m4, m5, m6 hg⟩

/-- The two earlier statements follow from `unified_proof_hand` (U5d bookkeeping). -/
theorem unified_hand_outband : OutbandStatement :=
  unified_implies_outband (unified_gen_implies_cop unified_proof_hand)

theorem unified_hand_inband : InbandStatement :=
  unified_implies_inband (unified_gen_implies_cop unified_proof_hand)

end WS2Full.Hand
