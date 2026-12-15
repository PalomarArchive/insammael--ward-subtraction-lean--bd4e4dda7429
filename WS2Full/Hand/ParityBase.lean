module

public import WS2Full.Hand.Capture

@[expose] public section

/-!
# U1b (base): the finite parity window for `S(a,p)` (v0.5 Corollary 2.4, "parity")

Definitions and the local rule (eq. `eq:lock`).  The remaining parts of Corollary 2.4 live in
`ParitySeed`, `ParityWindows`, `ParityMarker` and are assembled in `ParityCapture`.

Notation: `c = 2p - a`, `W = a + p`, `N = M + c`, the window is `I = [M, M + 2p) = [M, N + a)`.
-/

namespace WS2Full.Hand

open WS2Full

/-- Hypotheses of Corollary 2.4: `P` is paired, `p > 2a`, and the actual sequence `g` of
`S(a,p)` has the same parity as `P` on `I = [M, M + 2p)`. -/
structure ParityHyp (a p M : Nat) (P : Int → Nat) : Prop where
  ha : 0 < a
  hp : 2 * a < p
  paired : Paired a p P
  par : ∀ n, M ≤ n → n < M + 2 * p → grundy (S a p) n % 2 = P (n : Int) % 2

/-- The obstruction set `𝓔` of Corollary 2.4 (eq. `eq:obstruction`):
`y ∈ [M, M+a)` with `P y = 0`, `g y = 2`, `P (y - a) = 2`. -/
def Danger (a p M : Nat) (P : Int → Nat) (y : Nat) : Prop :=
  M ≤ y ∧ y < M + a ∧ P (y : Int) = 0 ∧ grundy (S a p) y = 2 ∧ P ((y : Int) - a) = 2

/-- Sprague–Grundy values of `S(a,p)` are at most `3` (a `mex` of at most three values). -/
theorem grundy_S_le_three (a p : Nat) (ha : 0 < a) (hp : a < p) (n : Nat) :
    grundy (S a p) n ≤ 3 := by
  rw [grundy_S_eq a p ha hp n]
  refine Nat.le_trans (mex_le_length _) ?_
  unfold opts3
  by_cases c1 : a ≤ n <;> by_cases c2 : a + p ≤ n <;> by_cases c3 : 2 * p - a ≤ n <;>
    simp [c1, c2, c3]

/-- For `x ≥ c`, all three moves are legal and `g x` is the `mex` of the three source values. -/
theorem grundy_S_mex3 (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (x : Nat) (hx : 2 * p - a ≤ x) :
    grundy (S a p) x =
      mex [grundy (S a p) (x - a), grundy (S a p) (x - (a + p)),
        grundy (S a p) (x - (2 * p - a))] := by
  rw [grundy_S_eq a p ha (by omega) x]
  have c1 : a ≤ x := by omega
  have c2 : a + p ≤ x := by omega
  unfold opts3
  simp [c1, c2, hx]

/-- Pairing for `S(a,p)`: `g n = 1 ↔ a ≤ n ∧ g (n - a) = 0`. -/
theorem pairing_S (a p : Nat) (ha : 0 < a) (hp : a < p) (n : Nat) :
    grundy (S a p) n = 1 ↔ a ≤ n ∧ grundy (S a p) (n - a) = 0 :=
  pairing (S a p) a (S_mem_a a p) ha (S_min a p hp) n

/-- **Local rule (eq. `eq:lock`).** On the parity window, a two of the template is a two of the
actual sequence: `z, z + a ∈ I`, `P z = 2 ⟹ g z = 2`. -/
theorem lock {a p M : Nat} {P : Int → Nat} (H : ParityHyp a p M P) {z : Nat}
    (hz : M ≤ z) (hz' : z + a < M + 2 * p) (h2 : P (z : Int) = 2) :
    grundy (S a p) z = 2 := by
  obtain ⟨_, h0⟩ := H.paired.two_nbr h2
  have hpz := H.par z hz (by omega)
  have hpa := H.par (z + a) (by omega) hz'
  have e : (((z + a : Nat)) : Int) = (z : Int) + a := by omega
  rw [e, h0] at hpa
  rw [h2] at hpz
  have hle := grundy_S_le_three a p H.ha (by have := H.hp; omega) z
  have hne : grundy (S a p) z ≠ 0 := by
    intro hg0
    have := (pairing_S a p H.ha (by have := H.hp; omega) (z + a)).mpr
      ⟨by omega, by rw [Nat.add_sub_cancel]; exact hg0⟩
    omega
  omega

end WS2Full.Hand
