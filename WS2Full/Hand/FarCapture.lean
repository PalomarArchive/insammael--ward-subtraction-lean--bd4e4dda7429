module

public import WS2Full.Hand.FarBase
public import WS2Full.Hand.FarScatter
public import WS2Full.Hand.ParityCapture

@[expose] public section

/-!
# U3c: Proposition 3.4 (`prop:outer`), the outer regime `2d ≥ a`

Manuscript: the discrepancy set of `g` and `H` on `ℕ` is exactly `P ∪ (c+P)`; with `M = a+ℓ+e`,
`M + c = N_0` the first discrepancies lie strictly before `M`, those on `c+P` are `(g,H) = (2,0),(3,1)`
and preserve parity, so `g mod 2 = H mod 2` on `[M, N_0+a)` and `g = H` on `[M, M+a)`;
Corollary 2.4 (`capture_of_zero_sets`, `least_preperiods`) gives capture at `N_0 = 2p+ℓ+e`
(`= outN`) and the least preperiods.  (`L_2 = ∅` here, so there is no third-halfrow discrepancy.)
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

/-- `P ∪ (c+P)` with `P = L ∪ (a+L)`, `c = 2p - a`, `c + a = 2p`. -/
def DefSet (a p n : Nat) : Prop :=
  inL a p n ∨ (a ≤ n ∧ inL a p (n - a)) ∨ (2 * p - a ≤ n ∧ inL a p (n - (2 * p - a))) ∨
    (2 * p ≤ n ∧ inL a p (n - 2 * p))

theorem far_ell_ee (a p : Nat) (ha : 0 < a) :
    ell a p + ee a p = min a (2 * a - rOf a p) ∧ ell a p + ee a p ≤ a ∧ 0 < ee a p ∨
      ell a p + ee a p = min a (2 * a - rOf a p) ∧ ell a p + ee a p ≤ a ∧ rOf a p = 0 := by
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  unfold ell ee
  generalize rOf a p = r at *
  by_cases h0 : r = 0
  · right; refine ⟨?_, ?_, h0⟩ <;> omega
  · left; refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `M + c = N_0 = outN`, with `M = a + ℓ + e`. -/
theorem far_M_N (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) :
    a + ell a p + ee a p + (2 * p - a) = outN a p := by
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  unfold outN ell ee
  generalize rOf a p = r at *
  omega

/-- First half of Proposition 3.4: the exact discrepancy set of `g` and `H` on `ℕ`
(eq. `eq:finite-defects` with `L_2 = ∅`). -/
theorem defect_set_fin (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) :
    Fout a p n ≠ hh a p n ↔ DefSet a p n := by
  have hp0 : 0 < p := by omega
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  constructor
  · intro hne
    refine Classical.byContradiction fun hnot => ?_
    apply hne
    unfold DefSet at hnot
    exact sc_Fh a p n (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr (Or.inl h)))
      (fun h => hnot (Or.inr (Or.inr (Or.inl h)))) (fun h => hnot (Or.inr (Or.inr (Or.inr h))))
  · intro hD
    rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [sc_F0 a p n h]
      have hx := inL_lt a p n ha h
      rw [(hh_initial a p ha hp n hx).1, if_pos h]; omega
    · have hx := inL_lt a p _ ha h2
      rw [sc_F1 a p (n - a) n hLE (by omega) h2]
      rw [show n = a + (n - a) by omega, (hh_initial a p ha hp (n - a) hx).2, if_pos h2]
      omega
    · obtain ⟨x, hxe⟩ : ∃ x, n = 2 * p - a + x := ⟨n - (2 * p - a), by omega⟩
      subst hxe
      have h2' : inL a p x := by rw [show 2 * p - a + x - (2 * p - a) = x by omega] at h2; exact h2
      rw [sc_F2 a p x _ hLE hp rfl h2']
      have := (four_orbit a p ha hp x h2').1
      have e : hh a p (2 * p - a + x) = hh a p (x + (p - a)) := by
        rw [show 2 * p - a + x = (x + (p - a)) + p by omega, hh_add_p a p _ hp0]
      rw [e, this]; omega
    · obtain ⟨x, hxe⟩ : ∃ x, n = 2 * p + x := ⟨n - 2 * p, by omega⟩
      subst hxe
      have h2' : inL a p x := by rw [show 2 * p + x - 2 * p = x by omega] at h2; exact h2
      rw [sc_F3 a p x _ hLE hp rfl h2']
      have hx := inL_lt a p x ha h2'
      have e : hh a p (2 * p + x) = hh a p x := by
        rw [Nat.add_comm, show x + 2 * p = (x + p) + p by omega, hh_add_p a p _ hp0, hh_add_p a p _ hp0]
      rw [e, (hh_initial a p ha hp x hx).1, if_pos h2']; omega

/-- Parity of `F` against `H` from `M` on (the discrepancies on `c + P` are `(2,0)`, `(3,1)`). -/
theorem fout_parity (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat)
    (hn : a + ell a p + ee a p ≤ n) : Fout a p n % 2 = hh a p n % 2 := by
  have hp0 : 0 < p := by omega
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  by_cases hD : DefSet a p n
  · rcases hD with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; unfold inL at h; omega
    · exfalso; unfold inL at h2; omega
    · obtain ⟨x, hxe⟩ : ∃ x, n = 2 * p - a + x := ⟨n - (2 * p - a), by omega⟩
      subst hxe
      have h2' : inL a p x := by rw [show 2 * p - a + x - (2 * p - a) = x by omega] at h2; exact h2
      rw [sc_F2 a p x _ hLE hp rfl h2']
      have := (four_orbit a p ha hp x h2').1
      have e : hh a p (2 * p - a + x) = hh a p (x + (p - a)) := by
        rw [show 2 * p - a + x = (x + (p - a)) + p by omega, hh_add_p a p _ hp0]
      rw [e, this]
    · obtain ⟨x, hxe⟩ : ∃ x, n = 2 * p + x := ⟨n - 2 * p, by omega⟩
      subst hxe
      have h2' : inL a p x := by rw [show 2 * p + x - 2 * p = x by omega] at h2; exact h2
      rw [sc_F3 a p x _ hLE hp rfl h2']
      have hx := inL_lt a p x ha h2'
      have e : hh a p (2 * p + x) = hh a p x := by
        rw [Nat.add_comm, show x + 2 * p = (x + p) + p by omega, hh_add_p a p _ hp0, hh_add_p a p _ hp0]
      rw [e, (hh_initial a p ha hp x hx).1, if_pos h2']
  · have := (defect_set_fin a p ha hp hout n)
    have heq : Fout a p n = hh a p n := by
      refine Classical.byContradiction fun hne => ?_; exact hD (this.mp hne)
    rw [heq]

/-- `F = H` on `[M, M + a)` (the first discrepancies lie before `M`, the next ones at `c ≥ M + a`). -/
theorem fout_eq_hh_window (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat)
    (hn : a + ell a p + ee a p ≤ n) (hn2 : n < a + ell a p + ee a p + a) :
    Fout a p n = hh a p n := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have := defect_set_fin a p ha hp hout n
  refine Classical.byContradiction fun hne => ?_
  have hD := this.mp hne
  unfold DefSet inL at hD
  omega

/-- Corollary 2.4's hypotheses for `P = H` on the window `[M, N_0 + a)`, `M = a + ℓ + e`. -/
theorem outer_hyp (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    ParityHyp a p (a + ell a p + ee a p) (Hbi a p) := by
  have hLE : ell a p + ee a p ≤ a := by
    have := far_ell_ee a p ha; omega
  refine ⟨ha, hp, Hbi_paired a p ha hp, ?_⟩
  intro n h1 h2
  rw [Hbi_nat a p hp n, ← scatter_prefix a p ha hp hout n (by omega)]
  exact fout_parity a p ha hp hout n h1

/-- **Proposition 3.4** (`prop:outer`), `2d ≥ a`: `g = H` from `N_0 = outN`
(Corollary 2.4 applied to `P = H`, window `[M, N_0 + a)`). -/
theorem outer_capture (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    ∀ n, outN a p ≤ n → grundy (S a p) n = hh a p n := by
  have hMN := far_M_N a p ha hp
  have hLE : ell a p + ee a p ≤ a := by
    have := far_ell_ee a p ha; omega
  have HP := outer_hyp a p ha hp hout
  have hcap := capture_of_zero_sets HP (by
    intro y hy1 hy2
    rw [Hbi_nat a p hp y, ← scatter_prefix a p ha hp hout y (by omega),
      fout_eq_hh_window a p ha hp hout y hy1 hy2])
  intro n hn
  have := hcap n (by rw [hMN]; exact hn)
  rw [this, Hbi_nat a p hp n]

/-- **Proposition 3.4**, least preperiods for `e > 0`: the point `M - 1` ends `a + L` with
`(g, H) = (1, 2)`, so `N_0 = outN` is the least preperiod of `g` and `M = N_0 - c` that of `g mod 2`
(Corollary 2.4, marker). -/
theorem outer_preperiods (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p)
    (hr : 0 < rOf a p) :
    IsLeastPreperiod (grundy (S a p)) (outN a p) ∧
    IsLeastPreperiod (fun n => grundy (S a p) n % 2) (a + ell a p + ee a p) := by
  have hMN := far_M_N a p ha hp
  have hLE : ell a p + ee a p ≤ a := by
    have := far_ell_ee a p ha; omega
  have hr2 : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hee : 0 < ee a p := by unfold ee; omega
  have HP := outer_hyp a p ha hp hout
  have hcap := capture_of_zero_sets HP (by
    intro y hy1 hy2
    rw [Hbi_nat a p hp y, ← scatter_prefix a p ha hp hout y (by omega),
      fout_eq_hh_window a p ha hp hout y hy1 hy2])
  have hL : inL a p (ell a p + ee a p - 1) := by unfold inL; omega
  have hxa := inL_lt a p _ ha hL
  have e1 : a + ell a p + ee a p - 1 = a + (ell a p + ee a p - 1) := by omega
  have hg : grundy (S a p) (a + ell a p + ee a p - 1) = 1 := by
    rw [← scatter_prefix a p ha hp hout _ (by omega), e1]
    exact sc_F1 a p _ _ hLE rfl hL
  have hQ : Hbi a p ((a + ell a p + ee a p - 1 : Nat) : Int) % 2 = 0 := by
    rw [Hbi_nat a p hp, e1, (hh_initial a p ha hp _ hxa).2, if_pos hL]
  have := least_preperiods HP hcap (by omega) hg hQ
  rw [hMN] at this
  exact this

/-- The capture of Corollary 2.4 against the paired template `Hbi`, from `M + c`. -/
theorem outer_hcap (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    ∀ n, a + ell a p + ee a p + (2 * p - a) ≤ n → grundy (S a p) n = Hbi a p (n : Int) := by
  have hLE : ell a p + ee a p ≤ a := by
    have := far_ell_ee a p ha; omega
  exact capture_of_zero_sets (outer_hyp a p ha hp hout) (by
    intro y hy1 hy2
    rw [Hbi_nat a p hp y, ← scatter_prefix a p ha hp hout y (by omega),
      fout_eq_hh_window a p ha hp hout y hy1 hy2])

end WS2Full.Hand
