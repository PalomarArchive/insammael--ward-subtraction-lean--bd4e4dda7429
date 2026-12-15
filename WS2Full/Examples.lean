module

public import WS2Full.PaperDefs

@[expose] public section

namespace WS2Full.Paper

theorem realize (j m : Nat) (hj : 0 < j) :
    ∃ a p, Valid a p ∧ Nat.gcd a p = 1 ∧ 0 < onset a p ∧ m ≤ largest a p ∧ uD a p = j := by
  let a := (m + 1) * j + 1
  let p := 3 * a + j
  have ha : (m + 1) * j + 1 = a := rfl
  have hp : p = 3 * a + j := rfl
  have hjMul : j ≤ (m + 1) * j := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right j (show 1 ≤ m + 1 by omega)
  have hmMul : m + 1 ≤ (m + 1) * j := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m + 1) hj
  have hja : j < a := by omega
  have hd : uD a p = j := by
    unfold uD dist3
    omega
  have hr : uR a p = a + j := by
    have hpMod : p = (a + j) + (2 * a) * 1 := by omega
    unfold uR
    rw [hpMod, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have he : 0 < uE a p := by
    unfold uE
    rw [hr]
    omega
  refine ⟨a, p, ?_, ?_, ?_, ?_, hd⟩
  · unfold Valid
    omega
  · rw [hp, Nat.gcd_mul_right_add_right, ← ha]
    simp only [Nat.gcd_mul_right_add_left, Nat.gcd_one_left]
  · have hd0 : uD a p ≠ 0 := by
      rw [hd]
      exact Nat.ne_of_gt hj
    rw [onset, if_neg (fun h => h.elim hd0 (Nat.ne_of_gt he))]
    unfold uN uN0
    omega
  · unfold largest
    omega

theorem realizeZero (m : Nat) :
    ∃ a p, Valid a p ∧ Nat.gcd a p = 1 ∧ 0 < onset a p ∧ m ≤ largest a p ∧ m ≤ uD a p := by
  obtain ⟨a, p, hv, hg, hn, hc, hd⟩ := realize (m + 1) m (Nat.succ_pos m)
  exact ⟨a, p, hv, hg, hn, hc, hd.symm ▸ Nat.le_succ m⟩

end WS2Full.Paper
