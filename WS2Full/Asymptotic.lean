module

public import WS2Full.Limits
public import WS2Full.MainTheorem

@[expose] public section

namespace WS2Full.Paper

/-- No abstract preperiod parameter is assumed. -/
theorem onset_least (a p : Nat) (h : Valid a p) :
    IsLeastPreperiod (grundy (S a p)) (onset a p) := by
  have H := ws2_main_theorem a p h.1 h.2
  unfold onset
  split
  · rename_i h0
    rcases h0 with hd | he
    · exact (H.2.2 hd).2.1
    · exact (H.2.1 he).2.1
  · rename_i h0
    exact (H.1 (show 0 < uD a p by omega) (show 0 < uE a p by omega)).1

def ratio (a p : Nat) : Rat :=
  (onset a p : Rat) / ((largest a p : Rat) * largest a p)

def Estimate : Prop := ∀ a p : Nat, Valid a p → 0 < uD a p →
  25 * uD a p * onset a p ≤ 8 * (largest a p * largest a p) + 500 * uD a p * largest a p ∧
  8 * (largest a p * largest a p) ≤ 25 * uD a p * onset a p + 500 * uD a p * largest a p

private theorem to_rat (N d c : Nat) (hd : 0 < d) (hc : 0 < c)
    (H : 25*d*N ≤ 8*(c*c) + 500*d*c ∧ 8*(c*c) ≤ 25*d*N + 500*d*c)
    (ε : Rat) (he : 500 < ε * (c : Rat)) :
    (N : Rat) / (c * (c : Rat)) < level d + ε ∧
    level d < (N : Rat) / (c * (c : Rat)) + ε := by
  have D := Rat.natCast_pos.mpr hd
  have C := Rat.natCast_pos.mpr hc
  have X := Rat.natCast_le_natCast.mpr H.1
  have Y := Rat.natCast_le_natCast.mpr H.2
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at X Y
  have DC := Rat.mul_lt_mul_of_pos_left C D
  rw [Rat.mul_zero] at DC
  have CC := Rat.mul_lt_mul_of_pos_left C C
  rw [Rat.mul_zero] at CC
  have den := Rat.mul_lt_mul_of_pos_right (show 0 < 25 * (d : Rat) by grind) CC
  rw [Rat.zero_mul] at den
  have err := Rat.mul_lt_mul_of_pos_right he DC
  have leq := level_mul d hd
  have a := congrArg (fun z : Rat => z * ((c : Rat) * c)) leq
  have hq := Rat.div_mul_cancel (a := (N : Rat)) (b := (c : Rat)*c) (by grind)
  have e := congrArg (fun z : Rat => 25 * (d : Rat) * z) hq
  constructor
  · apply cancel_right den
    grind
  · apply cancel_right den
    grind

theorem ratio_near (hB : Estimate) (a p : Nat → Nat)
    (hv : ∀ n, Valid (a n) (p n)) (hc : Grows (fun n => largest (a n) (p n))) :
    Near (fun n => ratio (a n) (p n)) (fun n => level (uD (a n) (p n))) := by
  intro ε he
  obtain ⟨K,H⟩ := threshold ε he
  obtain ⟨M,G⟩ := hc K
  refine ⟨M,fun n hn => ?_⟩
  have h := hv n
  have cp : 0 < largest (a n) (p n) := by unfold largest; unfold Valid at h; omega
  by_cases hd : uD (a n) (p n) = 0
  · dsimp only
    rw [hd, level_zero, ratio, onset, if_pos (Or.inl hd)]
    simp only [Rat.natCast_ofNat, Rat.div_def, Rat.zero_mul]
    grind
  · have hp : 0 < uD (a n) (p n) := by omega
    exact to_rat _ _ _ hp cp (hB _ _ h hp) ε (H _ (G n hn))

end WS2Full.Paper
