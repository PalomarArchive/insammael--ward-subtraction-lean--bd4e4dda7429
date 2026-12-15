module

public import WS2Full.Hand.ParitySeed
public import WS2Full.Hand.ParityWindows
public import WS2Full.Hand.ParityMarker

@[expose] public section

/-!
# U1b (assembly): Corollary 2.4 of v0.5 — parity and the last mismatch

Manuscript: v0.5 `sections/capture.tex`, Corollary 2.4 (`cor:parity`); the finite version of
H3 `parity_window_corollary.tex` (`cor:finite-parity-capture`).

With `c = 2p - a`, `N = M + c`, `I = [M, N + a) = [M, M + 2p)` and `P` paired:
* `parity_capture_iff`       capture at `N` ⟺ the obstruction set `𝓔` is empty;
* `capture_of_zero_sets`     equal zero sets on `[M, M+a)` suffice (eq. `eq:guard`);
* `parity_tail`              after capture, parity agrees from `M`;
* `same_eventual_periods`    `g` and `g mod 2` have the same positive eventual periods;
* `least_preperiods`         with the marker (eq. `eq:mark`): least preperiods `N` and `M`.
The seed description (eq. `eq:obstruction`) is `seed_description` (`ParitySeed`).
-/

namespace WS2Full.Hand

open WS2Full

variable {a p M : Nat} {P : Int → Nat}

/-- **Corollary 2.4, capture criterion.** Under the parity window, `g = P` from
`N = M + (2p - a)` iff the obstruction set `𝓔` is empty. -/
theorem parity_capture_iff (H : ParityHyp a p M P) :
    (∀ n, M + (2 * p - a) ≤ n → grundy (S a p) n = P (n : Int)) ↔
      ∀ y, ¬ Danger a p M P y := by
  constructor
  · intro hcap y hy
    have hy1 := hy.1
    have hy2 := hy.2.1
    have hx1 : M + (2 * p - a) ≤ y + (2 * p - a) := by omega
    have hx2 : y + (2 * p - a) < M + (2 * p - a) + a := by omega
    have e : y + (2 * p - a) - (2 * p - a) = y := by omega
    have hd := (seed_description H (y + (2 * p - a)) hx1 hx2).2
    rw [e] at hd
    obtain ⟨h0, h2⟩ := hd hy
    have := hcap (y + (2 * p - a)) hx1
    omega
  · intro hE
    have hp' := H.hp
    have hseed : ∀ n, M + (2 * p - a) ≤ n → n < M + (2 * p - a) + a →
        grundy (S a p) n = P (n : Int) := by
      intro n h1 h2
      refine Classical.byContradiction fun hne => ?_
      exact hE _ ((seed_description H n h1 h2).1.mp hne)
    exact capture_Sap a p (M + (2 * p - a)) P H.ha H.hp H.paired (by omega) hseed
      (fun y h1 h2 h3 => windowA H y (by omega) h2 h3)
      (fun y h1 h2 h3 => windowB H y (by omega) h2 h3)

/-- **Equation `eq:guard`.** Equality of the actual and template zero sets on `[M, M + a)`
suffices for capture. -/
theorem capture_of_zero_sets (H : ParityHyp a p M P)
    (hz : ∀ y, M ≤ y → y < M + a → (grundy (S a p) y = 0 ↔ P (y : Int) = 0)) :
    ∀ n, M + (2 * p - a) ≤ n → grundy (S a p) n = P (n : Int) := by
  rw [parity_capture_iff H]
  intro y hy
  have := (hz y hy.1 hy.2.1).mpr hy.2.2.1
  have h2 := hy.2.2.2.1
  omega

/-- After capture the actual parity agrees with `Q = P mod 2` from `M` on. -/
theorem parity_tail (H : ParityHyp a p M P)
    (hcap : ∀ n, M + (2 * p - a) ≤ n → grundy (S a p) n = P (n : Int)) :
    ∀ n, M ≤ n → grundy (S a p) n % 2 = P (n : Int) % 2 := by
  intro n hn
  by_cases h : n < M + 2 * p
  · exact H.par n hn h
  · have := H.hp
    rw [hcap n (by omega)]

/-- After capture, `g` and `g mod 2` have the same positive eventual periods. -/
theorem same_eventual_periods (H : ParityHyp a p M P)
    (hcap : ∀ n, M + (2 * p - a) ≤ n → grundy (S a p) n = P (n : Int)) (t : Nat) :
    (∃ N', PeriodicFrom (grundy (S a p)) N' t) ↔
      (∃ N', PeriodicFrom (fun n => grundy (S a p) n % 2) N' t) := by
  have hp0 : 0 < p := by have := H.hp; omega
  have h1 := eventual_period_iff (grundy (S a p)) P p (M + (2 * p - a)) t hp0
    H.paired.period hcap
  have h2 := eventual_period_iff (fun n => grundy (S a p) n % 2) (fun x => P x % 2) p
    (M + (2 * p - a)) t hp0 (fun x => by simp only [H.paired.period x])
    (fun n hn => by simp only [hcap n hn])
  rw [h1, h2]
  exact transPeriod_parity H.paired t

/-- **Corollary 2.4, last assertion.** After capture, with the marker (`eq:mark`)
`g (M-1) = 1`, `P (M-1)` even, `M > 0`: `N = M + c` is the least preperiod of `g` and `M`
that of `g mod 2`; also `(g (N-1), P (N-1)) = (3, 1)`. -/
theorem least_preperiods (H : ParityHyp a p M P)
    (hcap : ∀ n, M + (2 * p - a) ≤ n → grundy (S a p) n = P (n : Int))
    (hM : 0 < M) (hg : grundy (S a p) (M - 1) = 1) (hQ : P ((M - 1 : Nat) : Int) % 2 = 0) :
    IsLeastPreperiod (grundy (S a p)) (M + (2 * p - a)) ∧
    IsLeastPreperiod (fun n => grundy (S a p) n % 2) M := by
  have hp' := H.hp
  have hp0 : 0 < p := by omega
  obtain ⟨m1, m2⟩ := marker H hM hg hQ
  constructor
  · rw [least_preperiod_iff (grundy (S a p)) P p (M + (2 * p - a)) hp0 H.paired.period
      hcap (by omega), m1, m2]
    omega
  · rw [least_preperiod_iff (fun n => grundy (S a p) n % 2) (fun x => P x % 2) p M hp0
      (fun x => by simp only [H.paired.period x])
      (fun n hn => (parity_tail H hcap n hn)) hM]
    simp only [hg, hQ]
    omega

end WS2Full.Hand
