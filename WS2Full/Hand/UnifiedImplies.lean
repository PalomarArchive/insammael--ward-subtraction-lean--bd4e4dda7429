module

public import WS2Full.Hand.UnifiedProof

@[expose] public section

/-!
# U5d: `UnifiedStatementCop ⇒ OutbandStatement ∧ InbandStatement`

Bookkeeping: identification of the common parameters `κ, h, δ, N` (`far_params`,
`uparams_minus/plus`) with the two regimes' parameters, and the parameter facts of `In.Param`
(arithmetic only).  For `r = 0` the explicit words `A`, `B` are not part of the unified statement; they
are recovered from `g = n mod 2` with `Out.Words: words_eq_Fout` (the manuscript's displayed words).
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

theorem unified_implies_outband (U : UnifiedStatementCop) : OutbandStatement := by
  intro a p ⟨ha, hp, hg, hout⟩
  have ha0 : 0 < a := ha
  have hr2 : p % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
  obtain ⟨Um, Ue0, Ud0⟩ := U a p ha hp hg
  by_cases hr0 : p % (2 * a) = 0
  · have hu := Nat.div_add_mod p (2 * a)
    have hE0 : uE a p = 0 := by unfold uE uR; rw [hr0]; simp
    obtain ⟨u1, u2, u3⟩ := Ue0 hE0
    have hdvd : a ∣ p := by
      generalize p / (2 * a) = m at hu
      refine ⟨2 * m, ?_⟩
      have h2 : p = 2 * (a * m) := by rw [← Nat.mul_assoc]; omega
      exact h2.trans (Nat.mul_left_comm 2 a m)
    have ha1 : a = 1 := by
      have := Nat.gcd_eq_left hdvd
      omega
    subst ha1
    have hev : p % 2 = 0 := by omega
    have hr0' : rOf 1 p = 0 := hr0
    have hg1 : ∀ n, grundy (S 1 p) n = n % 2 := fun n => by rw [u1 n, Nat.div_one]
    have hL : ∀ y, ¬ inL 1 p y := by
      intro y h; unfold inL ell ee at h; omega
    have hF : ∀ n, Fout 1 p n = n % 2 := by
      intro n
      unfold Fout
      rw [if_neg (hL n), if_neg (fun h => hL _ h.2), if_neg (fun h => hL _ h.2),
        if_neg (fun h => hL _ h.2)]
      exact fm_hh_parity_of_r0 p (by omega) hr0' n
    refine ⟨?_, outA_length 1 p ha0 hp, outB_length 1 p ha0 hp, ?_, fun h => absurd h (by omega),
      fun _ => ⟨rfl, hev, hg1, by simpa using u3, u2⟩⟩
    · intro n
      exact (hg1 n).trans ((hF n).symm.trans (words_eq_Fout 1 p ha0 hp n).symm)
    · intro n hn
      have h2 : 2 ≤ n := by
        have : 2 ≤ outN 1 p := by unfold outN; omega
        omega
      rw [hg1 n, grundy_Tp 1 p ha0 hp, ← hh_eq_Qc 1 p n hp (by omega)]
      exact (fm_hh_parity_of_r0 p (by omega) hr0' n).symm
  · have hr : 0 < p % (2 * a) := Nat.pos_of_ne_zero hr0
    have hd : 0 < uD a p := by
      unfold uD dist3 at *; unfold OutBandCond dist3 at hout; omega
    have he : 0 < uE a p := by unfold uE uR; omega
    obtain ⟨Um1, Um2, Um3, Um4, Um5, Um6⟩ := Um hd he
    obtain ⟨hk, hDe, hPer, hN⟩ := far_params a p ha0 hp hout he
    obtain ⟨w1, w2, w3, w4⟩ := Um6 hout
    rw [hN] at w2 w4 Um1
    rw [hPer] at Um2
    exact ⟨w1, w2, w3, w4, fun _ => ⟨Um2, Um1⟩, fun h => absurd h (by omega)⟩

theorem unified_implies_inband (U : UnifiedStatementCop) : InbandStatement := by
  intro a d hyp
  obtain ⟨hd, had, hgd⟩ := hyp
  have hyp : InbandHyp a d := ⟨hd, had, hgd⟩
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have hda : d < a := by omega
  refine ⟨WS2Full.In.inband_param_facts a d hyp, ?_, ?_⟩
  · -- ε = -1, p = 3a - d
    obtain ⟨hpa, hD, hE, hK, hH, hDe, hN⟩ := uparams_minus a d hyp
    have hgp : Nat.gcd a (3 * a - d) = 1 := by
      have hdvd : Nat.gcd a (3 * a - d) ∣ d := by
        have h3a : Nat.gcd a (3 * a - d) ∣ 3 * a :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left a 3)
        have := Nat.dvd_sub h3a (Nat.gcd_dvd_right a (3 * a - d))
        rwa [show 3 * a - (3 * a - d) = d by omega] at this
      have := Nat.dvd_gcd (Nat.gcd_dvd_left a (3 * a - d)) hdvd
      rw [hgd] at this
      exact Nat.dvd_one.mp this
    obtain ⟨Um, _, _⟩ := U a (3 * a - d) (by omega) hpa hgp
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := Um (by omega) (by omega)
    rw [hN] at m1 m5
    refine ⟨m1, ?_, fun hz => ?_⟩
    · unfold uPer at m2; rw [hDe, hgp, Nat.mul_one] at m2; exact m2
    · obtain ⟨z1, z2, z3, z4, z5⟩ := WS2Full.In.delta_zero a d hyp hz
      refine ⟨z1, z2, z3, z4, fun n hn => ?_⟩
      have := m5 (by rw [hDe]; exact hz) n hn
      rw [hgp, Nat.div_one] at this
      exact this
  · -- ε = +1, p = 3a + d
    obtain ⟨hpa, hD, hE, hK, hH, hDe, hN⟩ := uparams_plus a d hyp
    have hgp : Nat.gcd a (3 * a + d) = 1 := by
      have hdvd : Nat.gcd a (3 * a + d) ∣ d := by
        have h3a : Nat.gcd a (3 * a + d) ∣ 3 * a :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left a 3)
        have := Nat.dvd_sub (Nat.gcd_dvd_right a (3 * a + d)) h3a
        rwa [show 3 * a + d - 3 * a = d by omega] at this
      have := Nat.dvd_gcd (Nat.gcd_dvd_left a (3 * a + d)) hdvd
      rw [hgd] at this
      exact Nat.dvd_one.mp this
    obtain ⟨Um, _, _⟩ := U a (3 * a + d) (by omega) hpa hgp
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := Um (by omega) (by omega)
    rw [hN] at m1 m5
    refine ⟨m1, ?_, fun hz => ?_⟩
    · unfold uPer at m2; rw [hDe, hgp, Nat.mul_one] at m2; exact m2
    · obtain ⟨z1, z2, z3, z4, z5⟩ := WS2Full.In.delta_zero a d hyp hz
      refine ⟨z1, z2, z3, z4, fun n hn => ?_⟩
      have := m5 (by rw [hDe]; exact hz) n hn
      rw [hgp, Nat.div_one] at this
      exact this

end WS2Full.Hand
