module

public import WS2Full.Basic

@[expose] public section

/-!
# U1a: general congruence capture (v0.5 §2)

Manuscript (v0.5, `sections/capture.tex`):
* Lemma 2.1 `lem:pair`   — minimum-move pairing: already `WS2Full.pairing` (Basic).
* eq. (2.2) `eq:paired`  — paired `p`-periodic words: `Paired`.
* Theorem 2.2 `thm:capture` — congruence capture, in general form (any finite move
  set `S`, `a = min S`, `p > 2a`, every move `≡ ±a (mod p)`): `congruence_capture`.
* the specialisation to `S(a,p)` with the windows `[N-p,N)`, `[N-2p+2a,N)`:
  `capture_Sap`.
* Lemma 2.3 `lem:period` (parts 1 and 2): eventual periods and the last disagreement:
  `eventual_period_iff`, `least_preperiod_iff`, `least_eventual_period_iff`.

The proof follows the hand proof (H3 `sec2_capture_parity.tex`, Theorem
`thm:general-capture`); it imports only `WS2Full.Basic` (and through it `Spec`).
-/

namespace WS2Full.Hand

open WS2Full

/-! ## Paired periodic words -/

/-- Periodic extension: `P (x + p * t) = P x` for every integer `t`. -/
theorem period_mul_of {P : Int → Nat} {p : Nat} (h : ∀ x, P (x + p) = P x)
    (x t : Int) : P (x + p * t) = P x := by
  have up : ∀ k : Nat, ∀ x : Int, P (x + p * (k : Int)) = P x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      have e : x + (p : Int) * (((i + 1 : Nat) : Int)) = (x + p * (i : Int)) + p := by
        push_cast
        rw [Int.mul_add, Int.mul_one]; omega
      rw [e, h, ih]
  rcases Int.eq_nat_or_neg t with ⟨k, rfl | rfl⟩
  · exact up k x
  · have := up k (x + p * (-(k : Int)))
    have e : x + (p : Int) * -(k : Int) + p * (k : Int) = x := by
      rw [Int.mul_neg]; omega
    rw [e] at this
    exact this.symm

/-- A *paired* `p`-periodic word `P : ℤ → {0,1,2}` (eq. (2.2)):
`P x = mex {P(x-a), P(x+a)}` and `P x = 1 ↔ P(x-a) = 0`. -/
structure Paired (a p : Nat) (P : Int → Nat) : Prop where
  period : ∀ x, P (x + p) = P x
  mex_eq : ∀ x, P x = mex [P (x - a), P (x + a)]
  one_iff : ∀ x, P x = 1 ↔ P (x - a) = 0

namespace Paired

variable {a p : Nat} {P : Int → Nat}

theorem period_mul (h : Paired a p P) (x t : Int) : P (x + p * t) = P x :=
  period_mul_of h.period x t

theorem le_two (h : Paired a p P) (x : Int) : P x ≤ 2 := by
  rw [h.mex_eq x]
  exact Nat.le_trans (mex_le_length _) (by simp)

/-- At a zero: the right neighbour is one and the left neighbour is nonzero. -/
theorem zero_nbr (h : Paired a p P) {x : Int} (hx : P x = 0) :
    P (x + a) = 1 ∧ P (x - a) ≠ 0 := by
  constructor
  · have := (h.one_iff (x + a)).mpr (by rw [Int.add_sub_cancel]; exact hx)
    exact this
  · have hn := mex_not_mem [P (x - a), P (x + a)]
    rw [← h.mex_eq x, hx] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact fun h0 => hn.1 h0.symm

/-- At a one: the left neighbour is zero and the right neighbour is not one. -/
theorem one_nbr (h : Paired a p P) {x : Int} (hx : P x = 1) :
    P (x - a) = 0 ∧ P (x + a) ≠ 1 := by
  refine ⟨(h.one_iff x).mp hx, ?_⟩
  have hn := mex_not_mem [P (x - a), P (x + a)]
  rw [← h.mex_eq x, hx] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  exact fun h1 => hn.2 h1.symm

/-- At a two: the ordered neighbours are `(1, 0)`. -/
theorem two_nbr (h : Paired a p P) {x : Int} (hx : P x = 2) :
    P (x - a) = 1 ∧ P (x + a) = 0 := by
  have hne : P (x - a) ≠ 0 := fun h0 => by
    have := (h.one_iff x).mpr h0
    omega
  have h0 : 0 ∈ [P (x - a), P (x + a)] := by
    apply mem_of_lt_mex
    rw [← h.mex_eq x, hx]; omega
  have h1 : 1 ∈ [P (x - a), P (x + a)] := by
    apply mem_of_lt_mex
    rw [← h.mex_eq x, hx]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
  omega

/-- A source whose move is `≡ a (mod p)`. -/
theorem plus_vals (h : Paired a p P) {s : Nat} (hs : s % p = a) (n : Int) :
    P (n - s) = P (n - a) ∧ P (n - s + a) = P n := by
  have hd := Nat.div_add_mod s p
  have key : ∀ y : Int, P (y - s) = P (y - a) := by
    intro y
    have e : y - (s : Int) = (y - a) + p * (-((s / p : Nat) : Int)) := by
      rw [Int.mul_neg]
      have : ((p * (s / p) + s % p : Nat) : Int) = (s : Int) := by rw [hd]
      push_cast at this
      omega
    rw [e, h.period_mul]
  refine ⟨key n, ?_⟩
  have := key (n + a)
  rw [Int.add_sub_cancel] at this
  have e : n - (s : Int) + a = n + a - s := by omega
  rw [e, this]

/-- A source whose move is `≡ -a (mod p)` (`a < p`). -/
theorem minus_vals (h : Paired a p P) (hap : a < p) {s : Nat} (hs : s % p = p - a) (n : Int) :
    P (n - s) = P (n + a) ∧ P (n - s - a) = P n := by
  have hd := Nat.div_add_mod s p
  have key : ∀ y : Int, P (y - s) = P (y + a) := by
    intro y
    have e : y - (s : Int) = (y + a) + p * (-((s / p : Nat) : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      have : ((p * (s / p) + s % p : Nat) : Int) = (s : Int) := by rw [hd]
      push_cast at this
      have h2 : ((p - a : Nat) : Int) = (p : Int) - a := by omega
      omega
    rw [e, h.period_mul]
  refine ⟨key n, ?_⟩
  have := key (n - a)
  rw [Int.sub_add_cancel] at this
  have e : n - (s : Int) - a = n - a - s := by omega
  rw [e, this]

end Paired

/-! ## Theorem 2.2: congruence capture -/

/-- **Theorem 2.2 (congruence capture, general form).**
`S` is a finite move set, `a = min S ∈ S`, `p > 2a`, and every move is `≡ ±a (mod p)`.
`P` is a paired `p`-periodic word with `g = P` on `[N, K)`, `K ≥ N + a`.
`Mp`, `Mm` bound the moves in the `+a` and `-a` classes (take the largest moves).
If (A) holds on `[K - Mp, N)`, (B) on `[K - Mm, N)`, and the negative class supplies a legal
move at every `n ≥ K` with `P n = 2`, then `g = P` on `[N, ∞)`. -/
theorem congruence_capture (S : List Nat) (a p N K Mp Mm : Nat) (P : Int → Nat)
    (ha : 0 < a) (hp : 2 * a < p) (haS : a ∈ S) (hmin : ∀ s ∈ S, a ≤ s)
    (hcls : ∀ s ∈ S, s % p = a ∨ s % p = p - a)
    (hMp : ∀ s ∈ S, s % p = a → s ≤ Mp) (hMm : ∀ s ∈ S, s % p = p - a → s ≤ Mm)
    (hP : Paired a p P) (hNK : N + a ≤ K)
    (hseed : ∀ n, N ≤ n → n < K → grundy S n = P n)
    (hA : ∀ y : Nat, K - Mp ≤ y → y < N →
      (P ((y : Int) + a) = 0 ∨ P ((y : Int) + a) = 2) → grundy S y ≠ P ((y : Int) + a))
    (hB : ∀ y : Nat, K - Mm ≤ y → y < N →
      ¬ (grundy S y = 0 ↔ P (y : Int) = 0) → P ((y : Int) - a) = 1)
    (havail : ∀ n : Nat, K ≤ n → P (n : Int) = 2 → ∃ s ∈ S, s % p = p - a ∧ s ≤ n) :
    ∀ n : Nat, N ≤ n → grundy S n = P (n : Int) := by
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => Nat.lt_of_lt_of_le ha (hmin s hs)
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro hNn
  by_cases hnK : n < K
  · exact hseed n hNn hnK
  have hKn : K ≤ n := by omega
  -- matched sources
  have match_src : ∀ y : Nat, N ≤ y → y < n → grundy S y = P (y : Int) := by
    intro y h1 h2
    by_cases hyK : y < K
    · exact hseed y h1 hyK
    · exact ih y h2 h1
  have hmem : ∀ k, k ∈ optionValues S (grundy S) n ↔ ∃ s ∈ S, s ≤ n ∧ grundy S (n - s) = k := by
    intro k
    rw [mem_optionValues]
    constructor
    · rintro ⟨s, hs, _, hsn, hv⟩; exact ⟨s, hs, hsn, hv⟩
    · rintro ⟨s, hs, hsn, hv⟩; exact ⟨s, hs, hpos s hs, hsn, hv⟩
  have hgn := grundy_eq S n
  have hcast : ∀ s : Nat, s ≤ n → ((n - s : Nat) : Int) = (n : Int) - s := by
    intro s hs; omega
  -- source facts, positive class
  have plus_src : ∀ s ∈ S, s % p = a → s ≤ n →
      (N ≤ n - s → grundy S (n - s) = P ((n : Int) - a)) ∧
      (n - s < N → (P (n : Int) = 0 ∨ P (n : Int) = 2) → grundy S (n - s) ≠ P (n : Int)) := by
    intro s hs hsa hsn
    obtain ⟨hv1, hv2⟩ := hP.plus_vals hsa (n : Int)
    have e1 : (((n - s : Nat) : Int)) = (n : Int) - s := hcast s hsn
    constructor
    · intro h
      rw [match_src (n - s) h (by have := hpos s hs; omega), e1, hv1]
    · intro hlt h02
      have hMs := hMp s hs hsa
      have := hA (n - s) (by omega) hlt (by rw [e1, hv2]; exact h02)
      rw [e1, hv2] at this
      exact this
  -- source facts, negative class
  have minus_src : ∀ s ∈ S, s % p = p - a → s ≤ n →
      (N ≤ n - s → grundy S (n - s) = P ((n : Int) + a)) ∧
      (n - s < N → ¬ (grundy S (n - s) = 0 ↔ P ((n : Int) + a) = 0) → P (n : Int) = 1) := by
    intro s hs hsm hsn
    obtain ⟨hv1, hv2⟩ := hP.minus_vals (by omega) hsm (n : Int)
    have e1 : (((n - s : Nat) : Int)) = (n : Int) - s := hcast s hsn
    constructor
    · intro h
      rw [match_src (n - s) h (by have := hpos s hs; omega), e1, hv1]
    · intro hlt hne
      have hMs := hMm s hs hsm
      have := hB (n - s) (by omega) hlt (by rw [e1, hv1]; exact hne)
      rw [e1, hv2] at this
      exact this
  have hP2 := hP.le_two (n : Int)
  have hcases : P (n : Int) = 0 ∨ P (n : Int) = 1 ∨ P (n : Int) = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · -- P n = 0
    obtain ⟨hr, hl⟩ := hP.zero_nbr h0
    rw [h0, hgn, mex_eq_iff]
    refine ⟨?_, by intro k hk; omega⟩
    intro hm0
    obtain ⟨s, hs, hsn, hv⟩ := (hmem 0).mp hm0
    rcases hcls s hs with hsa | hsm
    · obtain ⟨m1, m2⟩ := plus_src s hs hsa hsn
      by_cases hy : N ≤ n - s
      · have := m1 hy
        omega
      · exact m2 (by omega) (by omega) (by rw [hv, h0])
    · obtain ⟨m1, m2⟩ := minus_src s hs hsm hsn
      by_cases hy : N ≤ n - s
      · have := m1 hy
        omega
      · have := m2 (by omega) (by
          intro hh
          have := hh.mp hv
          omega)
        omega
  · -- P n = 1
    obtain ⟨hl, _⟩ := hP.one_nbr h1
    have hm := match_src (n - a) (by omega) (by omega)
    have e : (((n - a : Nat) : Int)) = (n : Int) - a := hcast a (by omega)
    rw [e] at hm
    rw [h1]
    exact (pairing S a haS ha hmin n).mpr ⟨by omega, by rw [hm, hl]⟩
  · -- P n = 2
    obtain ⟨hl, hr⟩ := hP.two_nbr h2
    -- every legal negative source is zero
    have neg_zero : ∀ s ∈ S, s % p = p - a → s ≤ n → grundy S (n - s) = 0 := by
      intro s hs hsm hsn
      obtain ⟨m1, m2⟩ := minus_src s hs hsm hsn
      by_cases hy : N ≤ n - s
      · rw [m1 hy, hr]
      · refine Classical.byContradiction fun hne => ?_
        have := m2 (by omega) (by rw [hr]; intro hh; exact hne (hh.mpr rfl))
        omega
    rw [h2, hgn, mex_eq_iff]
    refine ⟨?_, ?_⟩
    · intro hm2
      obtain ⟨s, hs, hsn, hv⟩ := (hmem 2).mp hm2
      rcases hcls s hs with hsa | hsm
      · obtain ⟨m1, m2⟩ := plus_src s hs hsa hsn
        by_cases hy : N ≤ n - s
        · have := m1 hy
          omega
        · exact m2 (by omega) (by omega) (by rw [hv, h2])
      · have := neg_zero s hs hsm hsn
        omega
    · intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · obtain ⟨s, hs, hsm, hsn⟩ := havail n hKn h2
        exact (hmem 0).mpr ⟨s, hs, hsn, neg_zero s hs hsm hsn⟩
      · have hm := match_src (n - a) (by omega) (by omega)
        have e : (((n - a : Nat) : Int)) = (n : Int) - a := hcast a (by omega)
        rw [e] at hm
        exact (hmem 1).mpr ⟨a, haS, by omega, by rw [hm, hl]⟩

/-! ## Specialisation to `S(a,p) = {a, a+p, 2p-a}` -/

/-- **Theorem 2.2 for `S(a,p)`.** With `K = N + a` (so `b = a`), the largest moves are
`a + p` (class `+a`) and `2p - a` (class `-a`); the windows are `[N - p, N)` and
`[N - 2p + 2a, N)` (clipped at zero), and availability is automatic once
`N + a ≥ 2p - a`. -/
theorem capture_Sap (a p N : Nat) (P : Int → Nat) (ha : 0 < a) (hp : 2 * a < p)
    (hP : Paired a p P) (hN : 2 * p ≤ N + 2 * a)
    (hseed : ∀ n, N ≤ n → n < N + a → grundy (S a p) n = P (n : Int))
    (hA : ∀ y : Nat, N ≤ y + p → y < N →
      (P ((y : Int) + a) = 0 ∨ P ((y : Int) + a) = 2) → grundy (S a p) y ≠ P ((y : Int) + a))
    (hB : ∀ y : Nat, N + 2 * a ≤ y + 2 * p → y < N →
      ¬ (grundy (S a p) y = 0 ↔ P (y : Int) = 0) → P ((y : Int) - a) = 1) :
    ∀ n : Nat, N ≤ n → grundy (S a p) n = P (n : Int) := by
  have m1 : a % p = a := Nat.mod_eq_of_lt (by omega)
  have m2 : (a + p) % p = a := by rw [Nat.add_mod_right]; exact m1
  have e3 : 2 * p - a = (p - a) + p := by omega
  have m3 : (2 * p - a) % p = p - a := by
    rw [e3, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hcls : ∀ s ∈ S a p, s % p = a ∨ s % p = p - a := by
    intro s hs
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inl m1
    · exact Or.inl m2
    · exact Or.inr m3
  have hMp : ∀ s ∈ S a p, s % p = a → s ≤ a + p := by
    intro s hs h
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · omega
    · omega
    · rw [m3] at h; omega
  have hMm : ∀ s ∈ S a p, s % p = p - a → s ≤ 2 * p - a := by
    intro s hs h
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  have key := congruence_capture (S a p) a p N (N + a) (a + p) (2 * p - a) P ha hp
    (S_mem_a a p) (S_min a p (by omega)) hcls hMp hMm hP (by omega) hseed
    (fun y h1 h2 h3 => hA y (by omega) h2 h3)
    (fun y h1 h2 h3 => hB y (by omega) h2 h3)
    (fun n hn h2 => ⟨2 * p - a, by simp [S], m3, by omega⟩)
  exact key

/-! ## Lemma 2.3 (parts 1 and 2): periods and the last disagreement -/

/-- `t ≥ 1` is a translation period of `P : ℤ → ℕ`. -/
def IsTransPeriod (P : Int → Nat) (t : Nat) : Prop :=
  0 < t ∧ ∀ x : Int, P (x + t) = P x

/-- If `f` agrees from `N` with a `p`-periodic `P`, the positive eventual periods of `f` are
exactly the positive translation periods of `P`. -/
theorem eventual_period_iff (f : Nat → Nat) (P : Int → Nat) (p N t : Nat) (hp : 0 < p)
    (hper : ∀ x, P (x + p) = P x) (hagree : ∀ n, N ≤ n → f n = P (n : Int)) :
    (∃ N', PeriodicFrom f N' t) ↔ IsTransPeriod P t := by
  constructor
  · rintro ⟨N', ht, hN'⟩
    refine ⟨ht, ?_⟩
    intro x
    -- shift `x` far into the tail by a multiple of `p`
    let k : Nat := x.natAbs + N + N'
    have hk : (k : Int) ≤ (p : Int) * k := by
      have : (1 : Int) ≤ p := by omega
      calc (k : Int) = 1 * (k : Int) := by omega
        _ ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_right this (by omega)
    have hbig : 0 ≤ x + (p : Int) * k := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hbig
    have hmN : N ≤ m := by omega
    have hmN' : N' ≤ m := by omega
    have e1 : P (x + t) = P ((m : Int) + t) := by
      have : (m : Int) + t = (x + t) + (p : Int) * k := by omega
      rw [this, period_mul_of hper]
    have e2 : P x = P (m : Int) := by
      have := period_mul_of hper x (k : Int)
      rw [hm] at this
      exact this.symm
    rw [e1, e2]
    have hf := hN' m hmN'
    have a1 := hagree (m + t) (by omega)
    have a2 := hagree m hmN
    push_cast at a1
    rw [a1, a2] at hf
    exact hf
  · rintro ⟨ht, hx⟩
    refine ⟨N, ht, ?_⟩
    intro n hn
    rw [hagree (n + t) (by omega), hagree n hn]
    have := hx (n : Int)
    simpa using this

/-- Last-disagreement criterion: if `f = P` from `N > 0` with `P` `p`-periodic, then `N` is the
least preperiod of `f` iff `f (N-1) ≠ P (N-1)`. -/
theorem least_preperiod_iff (f : Nat → Nat) (P : Int → Nat) (p N : Nat) (hp : 0 < p)
    (hper : ∀ x, P (x + p) = P x) (hagree : ∀ n, N ≤ n → f n = P (n : Int)) (hN : 0 < N) :
    IsLeastPreperiod f N ↔ f (N - 1) ≠ P ((N - 1 : Nat) : Int) := by
  constructor
  · rintro ⟨_, hmin⟩ heq
    have hper' : PeriodicFrom f (N - 1) p := by
      refine ⟨hp, ?_⟩
      intro n hn
      by_cases hn' : n = N - 1
      · subst hn'
        rw [hagree (N - 1 + p) (by omega), heq]
        have := hper ((N - 1 : Nat) : Int)
        simpa using this
      · rw [hagree (n + p) (by omega), hagree n (by omega)]
        have := hper (n : Int)
        simpa using this
    have := hmin (N - 1) p hper'
    omega
  · intro hne
    refine ⟨⟨p, hp, ?_⟩, ?_⟩
    · intro n hn
      rw [hagree (n + p) (by omega), hagree n hn]
      have := hper (n : Int)
      simpa using this
    · intro M t hMt
      refine Classical.byContradiction fun hlt => ?_
      have hMlt : M < N := by omega
      have htp := (eventual_period_iff f P p N t hp hper hagree).mp ⟨M, hMt⟩
      apply hne
      have h1 := hMt.2 (N - 1) (by omega)
      have h2 := htp.2 ((N - 1 : Nat) : Int)
      rw [← h1, hagree (N - 1 + t) (by have := htp.1; omega)]
      have e : (((N - 1 + t : Nat)) : Int) = ((N - 1 : Nat) : Int) + t := by omega
      rw [e, h2]

/-- The least eventual period of `f` is the least positive translation period of `P`. -/
theorem least_eventual_period_iff (f : Nat → Nat) (P : Int → Nat) (p N t : Nat) (hp : 0 < p)
    (hper : ∀ x, P (x + p) = P x) (hagree : ∀ n, N ≤ n → f n = P (n : Int)) :
    IsLeastEventualPeriod f t ↔ (IsTransPeriod P t ∧ ∀ t', IsTransPeriod P t' → t ≤ t') := by
  have key := fun t' => eventual_period_iff f P p N t' hp hper hagree
  constructor
  · rintro ⟨⟨N', hN'⟩, hmin⟩
    refine ⟨(key t).mp ⟨N', hN'⟩, ?_⟩
    intro t' ht'
    obtain ⟨N'', hN''⟩ := (key t').mpr ht'
    exact hmin t' N'' hN''
  · rintro ⟨ht, hmin⟩
    refine ⟨(key t).mpr ht |>.imp fun N' h => h, ?_⟩
    intro t' N' hN'
    exact hmin t' ((key t').mp ⟨N', hN'⟩)

end WS2Full.Hand
