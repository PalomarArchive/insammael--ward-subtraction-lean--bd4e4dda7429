module

public import WS2Full.Hand.ParityBase

@[expose] public section

/-!
# U1b (windows): the two source conditions of Theorem 2.2 on the parity window

v0.5 Corollary 2.4 proof, paragraph "Now let `K = N + a`": with `N = M + c`,
`J₊ = [M + p - a, N)` and `J₋ = [M + a, N)`; conditions (2.4) `eq:plus` and (2.5) `eq:minus`
follow from the parity window alone (and `lock`).
-/

namespace WS2Full.Hand

open WS2Full

theorem grundy_ne_sub {a p : Nat} (ha : 0 < a) (hp : a < p) (y : Nat) (hy : a ≤ y) :
    grundy (S a p) y ≠ grundy (S a p) (y - a) := by
  intro h
  have := mex_not_mem (opts3 a p (grundy (S a p)) y)
  rw [← grundy_S_eq a p ha hp y] at this
  apply this
  unfold opts3
  simp [hy, h]

/-- Condition `eq:plus` on `J₊ = [M + p - a, N)`. -/
theorem windowA {a p M : Nat} {P : Int → Nat} (H : ParityHyp a p M P) (y : Nat)
    (h1 : M + p - a ≤ y) (h2 : y < M + (2 * p - a))
    (h : P ((y : Int) + a) = 0 ∨ P ((y : Int) + a) = 2) :
    grundy (S a p) y ≠ P ((y : Int) + a) := by
  have hp := H.hp
  have hpar := H.par y (by omega) (by omega)
  rcases h with h | h
  · rw [h]
    obtain ⟨_, hne⟩ := H.paired.zero_nbr h
    have e : (y : Int) + a - a = y := by omega
    rw [e] at hne
    have hle := H.paired.le_two (y : Int)
    by_cases h1' : P (y : Int) = 1
    · rw [h1'] at hpar; omega
    · have h2' : P (y : Int) = 2 := by omega
      have := lock H (z := y) (by omega) (by omega) h2'
      omega
  · rw [h]
    obtain ⟨hl, _⟩ := H.paired.two_nbr h
    have e : (y : Int) + a - a = y := by omega
    rw [e] at hl
    rw [hl] at hpar
    omega

/-- Condition `eq:minus` on `J₋ = [M + a, N)`. -/
theorem windowB {a p M : Nat} {P : Int → Nat} (H : ParityHyp a p M P) (y : Nat)
    (h1 : M + a ≤ y) (h2 : y < M + (2 * p - a))
    (h : ¬ (grundy (S a p) y = 0 ↔ P (y : Int) = 0)) :
    P ((y : Int) - a) = 1 := by
  have hp := H.hp
  have ha := H.ha
  have hpar := H.par y (by omega) (by omega)
  have hle := H.paired.le_two (y : Int)
  have hP0 : P (y : Int) = 0 := by
    by_cases h1' : P (y : Int) = 1
    · rw [h1'] at hpar
      exfalso; apply h; constructor <;> intro hh <;> omega
    · by_cases h0 : P (y : Int) = 0
      · exact h0
      · have h2' : P (y : Int) = 2 := by omega
        have := lock H (z := y) (by omega) (by omega) h2'
        exfalso; apply h; constructor <;> intro hh <;> omega
  have hg3 := grundy_S_le_three a p ha (by omega) y
  rw [hP0] at hpar
  have hg0 : grundy (S a p) y ≠ 0 := fun hh => h ⟨fun _ => hP0, fun _ => hh⟩
  have hg2 : grundy (S a p) y = 2 := by omega
  obtain ⟨_, hne⟩ := H.paired.zero_nbr hP0
  have hle' := H.paired.le_two ((y : Int) - a)
  by_cases hc : P ((y : Int) - a) = 2
  · exfalso
    have e : (((y - a : Nat)) : Int) = (y : Int) - a := by omega
    have hz1 : M ≤ y - a := by omega
    have hz2 : y - a + a < M + 2 * p := by omega
    have hz3 : P ((y - a : Nat) : Int) = 2 := by rw [e]; exact hc
    have hl := lock H hz1 hz2 hz3
    have hlt : a < p := by omega
    have hya : a ≤ y := by omega
    exact grundy_ne_sub ha hlt y hya (by omega)
  · omega

end WS2Full.Hand
