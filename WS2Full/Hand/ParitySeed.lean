module

public import WS2Full.Hand.ParityBase

@[expose] public section

/-!
# U1b (seed): the seed `[N, N+a)` of Corollary 2.4

v0.5 Corollary 2.4 (`cor:parity`), proof paragraph "Consider `x ∈ [N, N+a)`": the mismatches on
the seed occur exactly at `c + 𝓔`, all with `(g, P) = (0, 2)`.  Here `c = 2p - a`, `N = M + c`.
-/

namespace WS2Full.Hand

open WS2Full

private theorem seed_core {gx u1 u2 u3 PA PB PQ : Nat}
    (hnm : ¬(gx = u1 ∨ gx = u2 ∨ gx = u3))
    (hl0 : 0 < gx → (0 = u1 ∨ 0 = u2 ∨ 0 = u3))
    (hl1 : 1 < gx → (1 = u1 ∨ 1 = u2 ∨ 1 = u3))
    (hl2 : 2 < gx → (2 = u1 ∨ 2 = u2 ∨ 2 = u3))
    (p1 : u1 % 2 = PA % 2) (p2 : u2 % 2 = PA % 2) (p3 : u3 % 2 = PB % 2)
    (px : gx % 2 = PQ % 2) (hle : gx ≤ 3) (hle' : u3 ≤ 3)
    (hQ : PQ ≤ 2) (hB : PB ≤ 2) (hA : PA ≤ 2)
    (z0 : PQ = 0 → PB = 1 ∧ PA ≠ 0) (z1 : PQ = 1 → PA = 0 ∧ PB ≠ 1)
    (z2 : PQ = 2 → PA = 1 ∧ PB = 0) (hlock : PA = 2 → u1 = 2) :
    (PB = 0 ∧ u3 = 2 ∧ PQ = 2 ∧ gx = 0) ∨ (¬(PB = 0 ∧ u3 = 2 ∧ PQ = 2) ∧ gx = PQ) := by
  have hqq : PQ = 0 ∨ PQ = 1 ∨ PQ = 2 := by omega
  rcases hqq with h0 | h1 | h2
  · have := z0 h0
    have := hlock
    omega
  · have := z1 h1
    omega
  · have := z2 h2
    omega

/-- Seed description (eq. `eq:obstruction`): for `x ∈ [N, N + a)`, `g x ≠ P x` iff
`x - c ∈ 𝓔`, and then `(g x, P x) = (0, 2)`. -/
theorem seed_description {a p M : Nat} {P : Int → Nat} (H : ParityHyp a p M P) (x : Nat)
    (hx1 : M + (2 * p - a) ≤ x) (hx2 : x < M + (2 * p - a) + a) :
    (grundy (S a p) x ≠ P (x : Int) ↔ Danger a p M P (x - (2 * p - a))) ∧
    (Danger a p M P (x - (2 * p - a)) → grundy (S a p) x = 0 ∧ P (x : Int) = 2) := by
  have ha := H.ha
  have hp := H.hp
  have hmex := grundy_S_mex3 a p ha hp x (by omega)
  have hle3 := grundy_S_le_three a p ha (by omega)
  have e1 : (((x - a : Nat)) : Int) = (x : Int) - a := by omega
  have e2 : (((x - (a + p) : Nat)) : Int) = ((x : Int) - a) + p * (-1) := by omega
  have e3 : (((x - (2 * p - a) : Nat)) : Int) = ((x : Int) + a) + p * (-2) := by omega
  have e4 : ((x : Int) - a) + p * (-1) = (x : Int) - a - p := by omega
  have e5 : (((x - (2 * p - a) : Nat) : Int) - a) = (x : Int) + p * (-2) := by omega
  have p1 := H.par (x - a) (by omega) (by omega)
  have p2 := H.par (x - (a + p)) (by omega) (by omega)
  have p3 := H.par (x - (2 * p - a)) (by omega) (by omega)
  have px := H.par x (by omega) (by omega)
  rw [e1] at p1
  rw [e2, H.paired.period_mul] at p2
  rw [e3, H.paired.period_mul] at p3
  have hPy : P (((x - (2 * p - a) : Nat)) : Int) = P ((x : Int) + a) := by
    rw [e3, H.paired.period_mul]
  have hPya : P ((((x - (2 * p - a) : Nat)) : Int) - a) = P (x : Int) := by
    rw [e5, H.paired.period_mul]
  have hlock : P ((x : Int) - a) = 2 → grundy (S a p) (x - a) = 2 := by
    intro h
    have h1 : M ≤ x - a := by omega
    have h2 : x - a + a < M + 2 * p := by omega
    have h3 : P ((x - a : Nat) : Int) = 2 := by rw [e1]; exact h
    exact lock H h1 h2 h3
  have hD : Danger a p M P (x - (2 * p - a)) ↔
      (P ((x : Int) + a) = 0 ∧ grundy (S a p) (x - (2 * p - a)) = 2 ∧ P (x : Int) = 2) := by
    unfold Danger
    rw [hPy, hPya]
    constructor
    · intro h; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · intro h; exact ⟨by omega, by omega, h.1, h.2.1, h.2.2⟩
  have hnm : ¬(grundy (S a p) x = grundy (S a p) (x - a) ∨
      grundy (S a p) x = grundy (S a p) (x - (a + p)) ∨
      grundy (S a p) x = grundy (S a p) (x - (2 * p - a))) := by
    intro h
    have := mex_not_mem [grundy (S a p) (x - a), grundy (S a p) (x - (a + p)),
      grundy (S a p) (x - (2 * p - a))]
    rw [← hmex] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact this h
  have hlt : ∀ k, k < grundy (S a p) x → (k = grundy (S a p) (x - a) ∨
      k = grundy (S a p) (x - (a + p)) ∨ k = grundy (S a p) (x - (2 * p - a))) := by
    intro k hk
    have h := mem_of_lt_mex [grundy (S a p) (x - a), grundy (S a p) (x - (a + p)),
      grundy (S a p) (x - (2 * p - a))] (k := k) (by rw [← hmex]; exact hk)
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  have hl0 := hlt 0
  have hl1 := hlt 1
  have hl2 := hlt 2
  have hQ := H.paired.le_two (x : Int)
  have hB := H.paired.le_two ((x : Int) + a)
  have z0 := H.paired.zero_nbr (x := (x : Int))
  have z1 := H.paired.one_nbr (x := (x : Int))
  have z2 := H.paired.two_nbr (x := (x : Int))
  have hAz := H.paired.le_two ((x : Int) - a)
  have hmain := seed_core hnm hl0 hl1 hl2 p1 p2 p3 px (hle3 x) (hle3 (x - (2 * p - a))) hQ hB hAz
    z0 z1 z2 hlock
  rw [hD]
  rcases hmain with ⟨a1, a2, a3, a4⟩ | ⟨b1, b2⟩
  · exact ⟨⟨fun _ => ⟨a1, a2, a3⟩, fun _ => by rw [a4, a3]; decide⟩, fun _ => ⟨a4, a3⟩⟩
  · exact ⟨⟨fun h => absurd b2 h, fun h => absurd h b1⟩, fun h => absurd h b1⟩

end WS2Full.Hand
