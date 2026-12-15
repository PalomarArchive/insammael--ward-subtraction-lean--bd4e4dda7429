module

public import WS2Full.Hand.FarCapture
public import WS2Full.Out.Words

@[expose] public section

/-!
# U3d: Theorem 1.1 (out-of-band classification) from Proposition 3.4

`outband_proof_hand : OutbandStatement`.  The finite part `g = Fout` on `[0, c+3a)` is
`scatter_prefix` (Lemmas 3.2–3.3), the tail `g = H` from `N_0` is `outer_capture` (Proposition 3.4 via
Corollary 2.4), the explicit words `A`, `B` are `WS2Full.Out.Words` (`words_eq_Fout`, the displays
`eq:AB-small`, `eq:AB-large`; recorded in `STATEMENT_DIFFS_KO.md`), the least preperiod is
`outer_preperiods` (marker), and the least period is the unique rising edge into the block of twos
(the `fm_*` pieces, copied from the existing `Out/Main` proof; the manuscript's Lemma 2.3 (3) states
the same fact as a single run of `e` twos).
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

theorem fm_Fout_tail (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (n : Nat) (hn : outN a p ≤ n) :
    Fout a p n = hh a p n := by
  have hrr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  unfold Fout
  have h1 : ¬ inL a p n := by
    intro h; have := inL_lt a p n ha h; unfold outN at hn; omega
  have h2 : ¬ (a ≤ n ∧ inL a p (n - a)) := by
    rintro ⟨h, h'⟩; have := inL_lt a p (n - a) ha h'; unfold outN at hn; omega
  have h3 : ¬ (2 * p - a ≤ n ∧ inL a p (n - (2 * p - a))) := by
    rintro ⟨h, h'⟩; have := inL_lt a p _ ha h'; unfold outN at hn; omega
  have h4 : ¬ (2 * p ≤ n ∧ inL a p (n - 2 * p)) := by
    rintro ⟨h, h'⟩; unfold inL ell ee at h'; unfold outN at hn; omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

theorem fm_Qw_two (a m r z : Nat) (hr : r < 2 * a) (hz : z < 2 * a * m + r) :
    Qw a m r z = 2 ↔
      ((r < a ∧ 2 * a * m ≤ z) ∨ (a ≤ r ∧ 2 * a * m + (r - a) ≤ z ∧ z < 2 * a * m + a)) := by
  unfold Qw
  generalize z / a = y
  generalize 2 * a * m = B at *
  (repeat' split) <;> omega

def fm_outZ1 (a p : Nat) : Nat :=
  if rOf a p < a then 2 * a * mOf a p else 2 * a * mOf a p + (rOf a p - a)

theorem fm_pred_mod (p w : Nat) (hp : 0 < p) (hu : 0 < w % p) :
    (w - 1) % p = w % p - 1 := by
  have h := Nat.div_add_mod w p
  have hlt := Nat.mod_lt w hp
  have e : w - 1 = (w % p - 1) + p * (w / p) := by omega
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem fm_mod_shift (p n k : Nat) (hk : k < p) :
    (n + k) % p = if n % p + k < p then n % p + k else n % p + k - p := by
  have h1 : (n + k) % p = (n % p + k) % p := (Nat.mod_add_mod n p k).symm
  have h2 := Nat.mod_lt n (show 0 < p by omega)
  rw [h1]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

theorem fm_edge_char (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (w : Nat) (hw : 1 ≤ w) :
    (Qc a p (w - 1) ≠ 2 ∧ Qc a p w = 2) ↔ w % p = fm_outZ1 a p := by
  have hp0 : 0 < p := by omega
  have hmod := Nat.mod_lt w hp0
  have hu : 2 * a * mOf a p + rOf a p = p := Nat.div_add_mod p (2 * a)
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hm1 : 1 ≤ mOf a p := Nat.pos_of_ne_zero (fun h => by rw [h] at hu; omega)
  have hB : 2 * a * 1 ≤ 2 * a * mOf a p := Nat.mul_le_mul_left (2 * a) hm1
  obtain ⟨u, hux⟩ : ∃ u, u = w % p := ⟨_, rfl⟩
  have e1 : Qc a p w = Qw a (mOf a p) (rOf a p) u := by unfold Qc; rw [hux]
  rw [← hux] at hmod
  unfold fm_outZ1
  rw [← hux, e1]
  have hq := fm_Qw_two a (mOf a p) (rOf a p) u hr (by omega)
  by_cases h0 : u = 0
  · subst h0
    simp only [hq]
    generalize 2 * a * mOf a p = B at *
    (repeat' split) <;> omega
  · have e2 : Qc a p (w - 1) = Qw a (mOf a p) (rOf a p) (u - 1) := by
      unfold Qc; rw [fm_pred_mod p w hp0 (by omega), ← hux]
    have hq' := fm_Qw_two a (mOf a p) (rOf a p) (u - 1) hr (by omega)
    rw [e2]
    simp only [ne_eq, hq, hq']
    generalize 2 * a * mOf a p = B at *
    (repeat' split) <;> omega

theorem fm_hh_unique_edge (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hr : 0 < rOf a p) :
    ∃ z0, ∀ n, outN a p + 1 ≤ n → n ≤ outN a p + p →
      ((hh a p (n - 1) ≠ 2 ∧ hh a p n = 2) ↔ n % p = z0 % p) := by
  have hu : 2 * a * mOf a p + rOf a p = p := Nat.div_add_mod p (2 * a)
  have hrr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hz1 : fm_outZ1 a p < p := by unfold fm_outZ1; (repeat' split) <;> omega
  have hz2 : p ≤ fm_outZ1 a p + 2 * a := by unfold fm_outZ1; (repeat' split) <;> omega
  refine ⟨fm_outZ1 a p + 2 * a - p, ?_⟩
  intro n h1 h2
  have hn1 : 1 ≤ n := by unfold outN at h1; omega
  have hw := fm_edge_char a p ha hp (n + (p - 2 * a)) (by omega)
  have e1 : hh a p n = Qc a p (n + (p - 2 * a)) := rfl
  have e2 : hh a p (n - 1) = Qc a p (n + (p - 2 * a) - 1) := by
    unfold hh; congr 1; omega
  rw [e1, e2, hw, fm_mod_shift p n (p - 2 * a) (by omega),
    Nat.mod_eq_of_lt (show fm_outZ1 a p + 2 * a - p < p by omega)]
  have hx := Nat.mod_lt n (show 0 < p by omega)
  generalize n % p = x at *
  generalize fm_outZ1 a p = z at *
  (repeat' split) <;> omega

theorem fm_hh_parity_of_r0 (p : Nat) (hp : 2 < p) (hr : rOf 1 p = 0) (n : Nat) :
    hh 1 p n = n % 2 := by
  have hu : 2 * 1 * mOf 1 p + rOf 1 p = p := Nat.div_add_mod p (2 * 1)
  have hdvd : 2 ∣ p := by
    have : p % (2 * 1) = 0 := hr
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hmod := Nat.mod_lt (n + (p - 2 * 1)) (show 0 < p by omega)
  unfold hh Qc
  have hz : (n + (p - 2 * 1)) % p < 2 * 1 * mOf 1 p := by omega
  unfold Qw
  rw [if_pos hz, Nat.div_one, Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- **Theorem 1.1** (out-of-band classification), via the new hand proof. -/
theorem outband_proof_hand : OutbandStatement := by
  intro a p ⟨ha, hp, hg, hout⟩
  have ha0 : 0 < a := ha
  have hrr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hN2 : 2 * p ≤ outN a p := by unfold outN; omega
  have hNa : outN a p ≤ 2 * p + a := by unfold outN; omega
  have hall : ∀ n, Fout a p n = grundy (S a p) n := by
    intro n
    by_cases hn : n < 2 * p + 2 * a
    · exact scatter_prefix a p ha0 hp hout n hn
    · rw [outer_capture a p ha0 hp hout n (by omega)]
      exact fm_Fout_tail a p ha0 hp n (by omega)
  have hper : PeriodicFrom (grundy (S a p)) (outN a p) p := by
    refine ⟨by omega, fun n hn => ?_⟩
    rw [← hall, ← hall, fm_Fout_tail a p ha0 hp n hn, fm_Fout_tail a p ha0 hp (n + p) (by omega),
      hh_add_p a p n (by omega)]
  have htail : ∀ n, outN a p ≤ n → grundy (S a p) n = hh a p n := fun n hn =>
    outer_capture a p ha0 hp hout n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((hall n).symm.trans (words_eq_Fout a p ha0 hp n).symm)
  · exact outA_length a p ha0 hp
  · exact outB_length a p ha0 hp
  · intro n hn
    have hn' : outN a p ≤ n := hn
    rw [htail n hn', hh_eq_Qc a p n hp (by omega), grundy_Tp a p ha0 hp]
  · intro hr
    have hr' : 0 < rOf a p := hr
    refine ⟨?_, ?_⟩
    · obtain ⟨z0, hz0⟩ := fm_hh_unique_edge a p ha0 hp hr'
      refine least_period_of_unique_edge _ (outN a p) p z0 hper ?_
      intro n h1 h2
      rw [htail n (by omega), htail (n - 1) (by omega)]
      exact hz0 n h1 h2
    · exact (outer_preperiods a p ha0 hp hout hr').1
  · intro hr
    have hr' : rOf a p = 0 := hr
    have hu : 2 * a * mOf a p + rOf a p = p := Nat.div_add_mod p (2 * a)
    have hdvd : a ∣ p := by
      generalize mOf a p = m at hu
      refine ⟨2 * m, ?_⟩
      have h2 : p = 2 * (a * m) := by rw [← Nat.mul_assoc]; omega
      exact h2.trans (Nat.mul_left_comm 2 a m)
    have ha1 : a = 1 := by
      have := Nat.gcd_eq_left hdvd
      omega
    subst ha1
    have hev : p % 2 = 0 := by omega
    have hall2 : ∀ n, grundy (S 1 p) n = n % 2 := by
      intro n
      rw [← hall n]
      have hL : ∀ y, ¬ inL 1 p y := by
        intro y h; unfold inL ell ee at h; omega
      unfold Fout
      rw [if_neg (hL n), if_neg (fun h => hL _ h.2), if_neg (fun h => hL _ h.2),
        if_neg (fun h => hL _ h.2)]
      exact fm_hh_parity_of_r0 p (by omega) hr' n
    refine ⟨rfl, hev, hall2, ?_, ?_⟩
    · exact least_period_two_of_parity _ 0 (fun n _ => hall2 n)
    · refine ⟨⟨2, by omega, fun n _ => ?_⟩, fun M t _ => Nat.zero_le M⟩
      rw [hall2, hall2]; omega

end WS2Full.Hand
