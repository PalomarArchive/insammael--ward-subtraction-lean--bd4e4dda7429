module

public import WS2Full.Hand.ParityBase

@[expose] public section

/-!
# U1b (marker and decoder): last parity defect

v0.5 Corollary 2.4: the decoder `P(n) = 2 - Q(n) - 2Q(n+a)` (eq. `eq:decode`), and the
final assertion "set `y = M - 1`, `x = y + c = N - 1` under (2.8)".
-/

namespace WS2Full.Hand

open WS2Full

/-- The last marker: if `g (M-1) = 1` and `P (M-1)` is even, then `(g (N-1), P (N-1)) = (3, 1)`
where `N - 1 = M + c - 1`. (No capture hypothesis is needed.) -/
theorem marker {a p M : Nat} {P : Int → Nat} (H : ParityHyp a p M P) (hM : 0 < M)
    (hg : grundy (S a p) (M - 1) = 1) (hQ : P ((M - 1 : Nat) : Int) % 2 = 0) :
    grundy (S a p) (M + (2 * p - a) - 1) = 3 ∧
    P (((M + (2 * p - a) - 1 : Nat)) : Int) = 1 := by
  have ha := H.ha
  have hp := H.hp
  have hP := H.paired
  have hxe : M + (2 * p - a) - 1 = M - 1 + (2 * p - a) := by omega
  generalize hxdef : M + (2 * p - a) - 1 = x at *
  have hxM : M ≤ x := by omega
  have hxa : x + a < M + 2 * p := by omega
  have hmex := grundy_S_mex3 a p ha hp x (by omega)
  have e3 : x - (2 * p - a) = M - 1 := by omega
  rw [e3, hg] at hmex
  have hle := grundy_S_le_three a p ha (by omega) x
  have ePx : P ((x : Int) + a) = P (((M - 1 : Nat) : Int)) := by
    have e : (x : Int) + a = ((M - 1 : Nat) : Int) + p * (2 : Int) := by omega
    rw [e]; exact hP.period_mul _ 2
  have hP0 : P (x : Int) ≠ 0 := by
    intro h0
    have := (hP.zero_nbr h0).1
    omega
  have hP2 := hP.le_two (x : Int)
  have hpx := H.par x hxM (by omega)
  by_cases h2 : P (x : Int) = 2
  · exfalso
    have hg2 := lock H hxM hxa h2
    obtain ⟨h1, _⟩ := hP.two_nbr h2
    have pa := H.par (x - a) (by omega) (by omega)
    have pw := H.par (x - (a + p)) (by omega) (by omega)
    have ea : (((x - a : Nat)) : Int) = (x : Int) - a := by omega
    have ew : (((x - (a + p) : Nat)) : Int) = ((x : Int) - a - p) := by omega
    rw [ea, h1] at pa
    rw [ew] at pw
    have hper : P ((x : Int) - a - p) = P ((x : Int) - a) := by
      have := hP.period ((x : Int) - a - p)
      rw [Int.sub_add_cancel] at this
      exact this.symm
    rw [hper, h1] at pw
    have hm := (mex_eq_iff _ 2).mp (hg2 ▸ hmex.symm)
    have h0 := hm.2 0 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    omega
  · have h1 : P (x : Int) = 1 := by omega
    refine ⟨?_, h1⟩
    rw [h1] at hpx
    have hm := (mex_eq_iff _ (grundy (S a p) x)).mp hmex.symm
    have hn := hm.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega

/-- The decoder (eq. `eq:decode`): `P x = 2 - Q x - 2 Q (x + a)` with `Q = P mod 2`. -/
theorem decoder {a p : Nat} {P : Int → Nat} (hP : Paired a p P) (x : Int) :
    P x = 2 - P x % 2 - 2 * (P (x + a) % 2) := by
  have h2 := hP.le_two x
  have h2' := hP.le_two (x + a)
  rcases (by omega : P x = 0 ∨ P x = 1 ∨ P x = 2) with h | h | h
  · have := (hP.zero_nbr h).1
    omega
  · have := (hP.one_nbr h).2
    omega
  · have := (hP.two_nbr h).2
    omega

/-- `P` and `Q = P mod 2` have the same translation periods. -/
theorem transPeriod_parity {a p : Nat} {P : Int → Nat} (hP : Paired a p P) (t : Nat) :
    IsTransPeriod P t ↔ IsTransPeriod (fun x => P x % 2) t := by
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun x => by simp only [h x]⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun x => ?_⟩
    have d1 := decoder hP x
    have d2 := decoder hP (x + t)
    have e : (x + (t : Int)) + a = (x + a) + t := by omega
    rw [e] at d2
    have q1 : P (x + t) % 2 = P x % 2 := h x
    have q2 : P (x + a + t) % 2 = P (x + a) % 2 := h (x + a)
    omega

end WS2Full.Hand
