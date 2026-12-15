module

public import WS2Full.Spec

@[expose] public section

/-!
# M2: general foundations (manuscript §2)

* `mex` facts and small `mex` evaluations;
* the defining equation of `grundy` and its explicit three-move form for `S(a,p)`;
* verification of a candidate by strong induction, with the minimum-move pairing shortcut
  (Lemma 2.1) allowed for proposed values `1`;
* the capture lemma (Lemma 2.2);
* tail bound and minimality criteria for `S(a,p)` (Lemma 2.3 (a)–(c));
* divisor scaling (Lemma 2.4).
-/

namespace WS2Full

private theorem filterMap_congr' {α β : Type _} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self),
      filterMap_congr' l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## mex -/

theorem mex_not_mem (xs : List Nat) : mex xs ∉ xs := (mexResult xs).not_mem

theorem mem_of_lt_mex (xs : List Nat) {k : Nat} (hk : k < mex xs) : k ∈ xs :=
  (mexResult xs).below_mem k hk

theorem mex_eq_iff (xs : List Nat) (v : Nat) :
    mex xs = v ↔ v ∉ xs ∧ ∀ k, k < v → k ∈ xs := by
  constructor
  · intro h
    subst h
    exact ⟨mex_not_mem xs, fun k hk => mem_of_lt_mex xs hk⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy (mex xs) v with hlt | heq | hgt
    · exact absurd (h2 _ hlt) (mex_not_mem xs)
    · exact heq
    · exact absurd (mem_of_lt_mex xs hgt) h1

/-- `mex` only depends on membership. -/
theorem mex_congr {xs ys : List Nat} (h : ∀ k, k ∈ xs ↔ k ∈ ys) : mex xs = mex ys := by
  symm
  rw [mex_eq_iff]
  exact ⟨fun hm => mex_not_mem xs ((h _).mpr hm),
    fun k hk => (h k).mp (mem_of_lt_mex xs hk)⟩

/-- `mex xs ≤ xs.length`. -/
theorem mex_le_length (xs : List Nat) : mex xs ≤ xs.length := by
  have key : ∀ n, ∀ xs : List Nat, xs.length = n → mex xs ≤ xs.length := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro xs hxs
      by_cases h0 : 0 ∈ xs
      · have hlen := shiftDown_length_lt xs h0
        have ih' := ih (shiftDown xs).length (by omega) (shiftDown xs) rfl
        have hm : mex xs = mex (shiftDown xs) + 1 := by
          rw [mex_eq_iff]
          refine ⟨?_, ?_⟩
          · intro hmem
            exact mex_not_mem (shiftDown xs) ((mem_shiftDown_iff xs _).mpr hmem)
          · intro k hk
            cases k with
            | zero => exact h0
            | succ k =>
              have hlt : k < mex (shiftDown xs) := by omega
              exact (mem_shiftDown_iff xs k).mp (mem_of_lt_mex _ hlt)
        omega
      · have : mex xs = 0 := by
          rw [mex_eq_iff]
          exact ⟨h0, by intro k hk; omega⟩
        omega
  exact key _ xs rfl

/-! ## The defining equation of `grundy` -/

/-- Option values of a candidate `x` at `n` for the move list `S`. -/
def optionValues (S : List Nat) (x : Nat → Nat) (n : Nat) : List Nat :=
  S.filterMap fun s => if 0 < s ∧ s ≤ n then some (x (n - s)) else none

theorem mem_optionValues (S : List Nat) (x : Nat → Nat) (n k : Nat) :
    k ∈ optionValues S x n ↔ ∃ s ∈ S, 0 < s ∧ s ≤ n ∧ x (n - s) = k := by
  unfold optionValues
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hc : 0 < s ∧ s ≤ n
    · rw [if_pos hc] at h
      exact ⟨s, hs, hc.1, hc.2, Option.some.inj h⟩
    · rw [if_neg hc] at h
      cases h
  · rintro ⟨s, hs, h0, hn, hv⟩
    exact ⟨s, hs, by rw [if_pos ⟨h0, hn⟩, hv]⟩

theorem grundy_eq (S : List Nat) (n : Nat) :
    grundy S n = mex (optionValues S (grundy S) n) := by
  conv => lhs; rw [grundy]
  unfold optionValues
  congr 1

/-- Option values only depend on values strictly below `n`. -/
theorem optionValues_congr (S : List Nat) (x y : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n → x j = y j) : optionValues S x n = optionValues S y n := by
  unfold optionValues
  apply filterMap_congr'
  intro s _
  by_cases hc : 0 < s ∧ s ≤ n
  · rw [if_pos hc, if_pos hc, h (n - s) (by omega)]
  · rw [if_neg hc, if_neg hc]

/-- Uniqueness: a sequence satisfying the recurrence is `grundy S`. -/
theorem eq_grundy_of_rec (S : List Nat) (x : Nat → Nat)
    (hx : ∀ n, x n = mex (optionValues S x n)) : ∀ n, x n = grundy S n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hx n, grundy_eq S n, optionValues_congr S x (grundy S) n ih]

/-! ## Minimum-move pairing (Lemma 2.1) -/

/-- Lemma 2.1: if `a ∈ S`, `0 < a`, and every move is `≥ a`, then
`g(n) = 1 ↔ a ≤ n ∧ g(n-a) = 0`. -/
theorem pairing (S : List Nat) (a : Nat) (ha : a ∈ S) (ha0 : 0 < a)
    (hmin : ∀ s ∈ S, a ≤ s) (n : Nat) :
    grundy S n = 1 ↔ a ≤ n ∧ grundy S (n - a) = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hg := grundy_eq S n
    constructor
    · intro h1
      have h0 : 0 < mex (optionValues S (grundy S) n) := by omega
      obtain ⟨s, hs, hs0, hsn, hv⟩ :=
        (mem_optionValues _ _ _ _).mp (mem_of_lt_mex _ h0)
      have han : a ≤ n := Nat.le_trans (hmin s hs) hsn
      refine ⟨han, ?_⟩
      refine Classical.byContradiction fun hne => ?_
      have hlt : 0 < grundy S (n - a) := Nat.pos_of_ne_zero hne
      have hlt' : 0 < mex (optionValues S (grundy S) (n - a)) := by
        have := grundy_eq S (n - a)
        omega
      obtain ⟨s', hs', hs'0, hs'n, hv'⟩ :=
        (mem_optionValues _ _ _ _).mp (mem_of_lt_mex _ hlt')
      have hsa := hmin s' hs'
      have e : n - s' - a = n - a - s' := by omega
      have h1' : grundy S (n - s') = 1 :=
        (ih (n - s') (by omega)).mpr ⟨by omega, by rw [e]; exact hv'⟩
      have hmem : 1 ∈ optionValues S (grundy S) n :=
        (mem_optionValues _ _ _ _).mpr ⟨s', hs', hs'0, by omega, h1'⟩
      have hn := mex_not_mem (optionValues S (grundy S) n)
      rw [← hg, h1] at hn
      exact hn hmem
    · rintro ⟨han, h0⟩
      refine hg.trans ?_
      rw [mex_eq_iff]
      constructor
      · intro hmem
        obtain ⟨s, hs, hs0, hsn, hv⟩ := (mem_optionValues _ _ _ _).mp hmem
        have hsa := hmin s hs
        obtain ⟨hle, hz⟩ := (ih (n - s) (by omega)).mp hv
        have e : n - s - a = n - a - s := by omega
        have hmem0 : 0 ∈ optionValues S (grundy S) (n - a) :=
          (mem_optionValues _ _ _ _).mpr ⟨s, hs, hs0, by omega, by rw [← e]; exact hz⟩
        have hn := mex_not_mem (optionValues S (grundy S) (n - a))
        rw [← grundy_eq S (n - a), h0] at hn
        exact hn hmem0
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact (mem_optionValues _ _ _ _).mpr ⟨a, ha, ha0, han, h0⟩

/-! ## Verification of a candidate on an initial segment -/

/-- The local obligation at `n`: either the pairing certificate of a `1`, or the `mex`
recurrence itself. -/
def LocalOK (S : List Nat) (a : Nat) (F : Nat → Nat) (n : Nat) : Prop :=
  (F n = 1 ∧ a ≤ n ∧ F (n - a) = 0) ∨ F n = mex (optionValues S F n)

/-- Strong induction with the pairing shortcut, on an initial segment `[0, L)`. -/
theorem eq_grundy_upto (S : List Nat) (a : Nat) (ha : a ∈ S) (ha0 : 0 < a)
    (hmin : ∀ s ∈ S, a ≤ s) (F : Nat → Nat) (L : Nat)
    (hF : ∀ n, n < L → LocalOK S a F n) : ∀ n, n < L → F n = grundy S n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rcases hF n hn with ⟨h1, han, h0⟩ | hrec
    · have h0' : grundy S (n - a) = 0 := by
        rw [← ih (n - a) (by omega) (by omega)]; exact h0
      rw [h1]
      exact ((pairing S a ha ha0 hmin n).mpr ⟨han, h0'⟩).symm
    · rw [hrec, grundy_eq S n,
        optionValues_congr S F (grundy S) n (fun j hj => ih j hj (by omega))]

/-- Strong induction with the pairing shortcut, on all of `ℕ`. -/
theorem eq_grundy_all (S : List Nat) (a : Nat) (ha : a ∈ S) (ha0 : 0 < a)
    (hmin : ∀ s ∈ S, a ≤ s) (F : Nat → Nat)
    (hF : ∀ n, LocalOK S a F n) : ∀ n, F n = grundy S n := by
  intro n
  exact eq_grundy_upto S a ha ha0 hmin F (n + 1) (fun m _ => hF m) n (by omega)

/-! ## The three-move set `S(a,p)` -/

/-- Explicit option list of `S(a,p)` in the order `(n-a, n-W, n-c)`. -/
def opts3 (a p : Nat) (x : Nat → Nat) (n : Nat) : List Nat :=
  (if a ≤ n then [x (n - a)] else []) ++
  (if a + p ≤ n then [x (n - (a + p))] else []) ++
  (if 2 * p - a ≤ n then [x (n - (2 * p - a))] else [])

theorem optionValues_S (a p : Nat) (ha : 0 < a) (hp : a < p) (x : Nat → Nat) (n : Nat) :
    optionValues (S a p) x n = opts3 a p x n := by
  have h2 : 0 < a + p := by omega
  have h3 : 0 < 2 * p - a := by omega
  unfold optionValues opts3 S
  simp only [List.filterMap_cons, List.filterMap_nil]
  by_cases c1 : a ≤ n <;> by_cases c2 : a + p ≤ n <;> by_cases c3 : 2 * p - a ≤ n <;>
    simp only [c1, c2, c3, ha, h2, h3, true_and, if_true, if_false, and_false,
      List.nil_append, List.append_nil, List.cons_append, List.singleton_append] <;> rfl

theorem S_mem_a (a p : Nat) : a ∈ S a p := by simp [S]

theorem S_min (a p : Nat) (hp : a < p) : ∀ s ∈ S a p, a ≤ s := by
  intro s hs
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
  omega

/-- `LocalOK` for `S(a,p)` in explicit form. -/
def LocalOK3 (a p : Nat) (F : Nat → Nat) (n : Nat) : Prop :=
  (F n = 1 ∧ a ≤ n ∧ F (n - a) = 0) ∨ F n = mex (opts3 a p F n)

theorem eq_grundy_S_upto (a p : Nat) (ha : 0 < a) (hp : a < p) (F : Nat → Nat) (L : Nat)
    (hF : ∀ n, n < L → LocalOK3 a p F n) : ∀ n, n < L → F n = grundy (S a p) n := by
  apply eq_grundy_upto (S a p) a (S_mem_a a p) ha (S_min a p hp) F L
  intro n hn
  have := hF n hn
  unfold LocalOK3 at this
  unfold LocalOK
  rw [optionValues_S a p ha hp]
  exact this

theorem eq_grundy_S_all (a p : Nat) (ha : 0 < a) (hp : a < p) (F : Nat → Nat)
    (hF : ∀ n, LocalOK3 a p F n) : ∀ n, F n = grundy (S a p) n := by
  intro n
  exact eq_grundy_S_upto a p ha hp F (n + 1) (fun m _ => hF m) n (by omega)

/-- Recurrence of `grundy (S a p)` in explicit three-move form. -/
theorem grundy_S_eq (a p : Nat) (ha : 0 < a) (hp : a < p) (n : Nat) :
    grundy (S a p) n = mex (opts3 a p (grundy (S a p)) n) := by
  rw [← optionValues_S a p ha hp]
  exact grundy_eq _ n

/-! ## Capture from a maximum-move window (Lemma 2.2) -/

/-- Lemma 2.2: if every move is positive and `≤ c`, and `g(n) = g(n-P)` on
`[N+P, N+P+c)`, then `g(n+P) = g(n)` for all `n ≥ N`. -/
theorem capture (S : List Nat) (c N P : Nat) (hpos : ∀ s ∈ S, 0 < s) (hmax : ∀ s ∈ S, s ≤ c)
    (hP : 0 < P)
    (hwin : ∀ n, N + P ≤ n → n < N + P + c → grundy S n = grundy S (n - P)) :
    PeriodicFrom (grundy S) N P := by
  refine ⟨hP, ?_⟩
  have key : ∀ n, N + P ≤ n → grundy S n = grundy S (n - P) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases hlt : n < N + P + c
      · exact hwin n hn hlt
      · rw [grundy_eq S n, grundy_eq S (n - P)]
        congr 1
        unfold optionValues
        apply filterMap_congr'
        intro s hs
        have h0 := hpos s hs
        have hc := hmax s hs
        have l1 : 0 < s ∧ s ≤ n := ⟨h0, by omega⟩
        have l2 : 0 < s ∧ s ≤ n - P := ⟨h0, by omega⟩
        rw [if_pos l1, if_pos l2]
        have := ih (n - s) (by omega) (by omega)
        have e : n - s - P = n - P - s := by omega
        rw [e] at this
        rw [this]
  intro n hn
  have := key (n + P) (by omega)
  simpa using this

theorem S_pos (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) : ∀ s ∈ S a p, 0 < s := by
  intro s hs
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
  omega

theorem S_max (a p : Nat) (hp : 2 * a < p) : ∀ s ∈ S a p, s ≤ 2 * p - a := by
  intro s hs
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
  omega

/-! ## Tail bound and minimality criteria (Lemma 2.3) -/

/-- Iterating a period. -/
theorem periodicFrom_iter {x : Nat → Nat} {N t : Nat} (h : PeriodicFrom x N t) :
    ∀ j n, N ≤ n → x (n + j * t) = x n := by
  intro j
  induction j with
  | zero => intro n _; simp
  | succ j ih =>
    intro n hn
    have e : n + (j + 1) * t = (n + j * t) + t := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e, h.2 (n + j * t) (by omega), ih n hn]

private theorem mex_le_two_of_two (xs : List Nat) (u v : Nat)
    (h : ∀ x ∈ xs, x = u ∨ x = v) : mex xs ≤ 2 := by
  refine Classical.byContradiction fun hc => ?_
  have h0 := h _ (mem_of_lt_mex xs (show 0 < mex xs by omega))
  have h1 := h _ (mem_of_lt_mex xs (show 1 < mex xs by omega))
  have h2 := h _ (mem_of_lt_mex xs (show 2 < mex xs by omega))
  omega

/-- Lemma 2.3 (a): a `p`-periodic tail of `g_{S(a,p)}` takes values `≤ 2`. -/
theorem tail_le_two (a p N : Nat) (ha : 0 < a) (hp : 2 * a < p)
    (hper : PeriodicFrom (grundy (S a p)) N p) : ∀ n, N ≤ n → grundy (S a p) n ≤ 2 := by
  intro n hn
  have hit := periodicFrom_iter hper 3 n hn
  have key : grundy (S a p) (n + 3 * p) ≤ 2 := by
    rw [grundy_S_eq a p ha (by omega)]
    have c1 : a ≤ n + 3 * p := by omega
    have c2 : a + p ≤ n + 3 * p := by omega
    have c3 : 2 * p - a ≤ n + 3 * p := by omega
    unfold opts3
    rw [if_pos c1, if_pos c2, if_pos c3]
    apply mex_le_two_of_two _ (grundy (S a p) (n + 3 * p - a))
      (grundy (S a p) (n + 3 * p - (2 * p - a)))
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · left; exact hx
    · left
      rw [hx]
      have := hper.2 (n + 3 * p - (a + p)) (by omega)
      have e : n + 3 * p - (a + p) + p = n + 3 * p - a := by omega
      rw [e] at this
      exact this.symm
    · right; exact hx
  omega

/-- Lemma 2.3 (b): a `3` just before a `p`-periodic tail fixes the least preperiod. -/
theorem least_preperiod_of_three (a p N : Nat) (ha : 0 < a) (hp : 2 * a < p)
    (hper : PeriodicFrom (grundy (S a p)) N p) (hN : 1 ≤ N)
    (h3 : grundy (S a p) (N - 1) = 3) : IsLeastPreperiod (grundy (S a p)) N := by
  refine ⟨⟨p, hper⟩, ?_⟩
  intro M t ht
  refine Classical.byContradiction fun hlt => ?_
  have hM : M ≤ N - 1 := by omega
  have h1 := periodicFrom_iter ht 1 (N - 1) hM
  have h2 := tail_le_two a p N ha hp hper (N - 1 + 1 * t) (by have := ht.1; omega)
  omega

/-- Lemma 2.3 (c), abstract form: if `x` is `P`-periodic from `N` and the rising edges into
`2` (`x(n-1) ≠ 2 = x(n)`) on `[N+1, N+P]` occur exactly at one residue class `z0 mod P`,
then `P` is the least eventual period. -/
theorem least_period_of_unique_edge (x : Nat → Nat) (N P z0 : Nat)
    (hper : PeriodicFrom x N P)
    (hedge : ∀ n, N + 1 ≤ n → n ≤ N + P → ((x (n - 1) ≠ 2 ∧ x n = 2) ↔ n % P = z0 % P)) :
    IsLeastEventualPeriod x P := by
  have hP := hper.1
  refine ⟨⟨N, hper⟩, ?_⟩
  -- extend the edge characterization to all `n ≥ N+1`
  have hall : ∀ n, N + 1 ≤ n → ((x (n - 1) ≠ 2 ∧ x n = 2) ↔ n % P = z0 % P) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases hle : n ≤ N + P
      · exact hedge n hn hle
      · have h1 := ih (n - P) (by omega) (by omega)
        have e1 : x (n - 1) = x (n - P - 1) := by
          have := hper.2 (n - P - 1) (by omega)
          have e : n - P - 1 + P = n - 1 := by omega
          rw [e] at this; exact this
        have e2 : x n = x (n - P) := by
          have := hper.2 (n - P) (by omega)
          have e : n - P + P = n := by omega
          rw [e] at this; exact this
        have e3 : (n - P) % P = n % P := by
            calc (n - P) % P = ((n - P) + P) % P := (Nat.add_mod_right _ _).symm
            _ = n % P := by rw [Nat.sub_add_cancel (by omega)]
        rw [e1, e2, ← e3]
        exact h1
  intro t M ht
  have ht0 := ht.1
  have hmod : t % P = 0 := by
    obtain ⟨n, hnd⟩ : ∃ n, n = z0 % P + P * (N + M + 1) := ⟨_, rfl⟩
    have hn1 : n % P = z0 % P := by
      rw [hnd, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hn2 : N + M + 1 ≤ n := by
      have : N + M + 1 ≤ P * (N + M + 1) := Nat.le_mul_of_pos_left _ hP
      omega
    have hz : P > 0 := hP
    have hedge_n := (hall n (by omega)).mpr hn1
    have e1 : x (n + t - 1) = x (n - 1) := by
      have := ht.2 (n - 1) (by omega)
      have e : n - 1 + t = n + t - 1 := by omega
      rw [e] at this; exact this
    have e2 : x (n + t) = x n := ht.2 n (by omega)
    have hedge_nt : (x (n + t - 1) ≠ 2 ∧ x (n + t) = 2) := by
      rw [e1, e2]; exact hedge_n
    have hmodeq := (hall (n + t) (by omega)).mp hedge_nt
    have := Nat.sub_mod_eq_zero_of_mod_eq (hmodeq.trans hn1.symm)
    simpa using this
  exact Nat.le_of_dvd ht0 (Nat.dvd_of_mod_eq_zero hmod)

/-- A least eventual period/preperiod is unique. -/
theorem leastEventualPeriod_unique {x : Nat → Nat} {P Q : Nat}
    (hP : IsLeastEventualPeriod x P) (hQ : IsLeastEventualPeriod x Q) : P = Q := by
  obtain ⟨N, hN⟩ := hP.1
  obtain ⟨N', hN'⟩ := hQ.1
  exact Nat.le_antisymm (hP.2 Q N' hN') (hQ.2 P N hN)

theorem leastPreperiod_unique {x : Nat → Nat} {N M : Nat}
    (hN : IsLeastPreperiod x N) (hM : IsLeastPreperiod x M) : N = M := by
  obtain ⟨t, ht⟩ := hN.1
  obtain ⟨t', ht'⟩ := hM.1
  exact Nat.le_antisymm (hN.2 M t' ht') (hM.2 N t ht)

/-- Period 2 of a parity tail: if `x n = n % 2` for `n ≥ N`, then `2` is the least eventual
period. -/
theorem least_period_two_of_parity (x : Nat → Nat) (N : Nat)
    (h : ∀ n, N ≤ n → x n = n % 2) : IsLeastEventualPeriod x 2 := by
  refine ⟨⟨N, by omega, ?_⟩, ?_⟩
  · intro n hn
    rw [h (n + 2) (by omega), h n hn]
    omega
  · intro t M ht
    refine Classical.byContradiction fun hlt => ?_
    have ht1 : t = 1 := by have := ht.1; omega
    subst ht1
    have h1 := ht.2 (max N M) (by omega)
    rw [h (max N M + 1) (by omega), h (max N M) (by omega)] at h1
    omega

/-! ## Divisor scaling (Lemma 2.4) -/

/-- Scaling of the sequence: `g_{eS}(n) = g_S(⌊n/e⌋)`. -/
theorem grundy_scale (S : List Nat) (e : Nat) (he : 0 < e) (hpos : ∀ s ∈ S, 0 < s) (n : Nat) :
    grundy (S.map (e * ·)) n = grundy S (n / e) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [grundy_eq, grundy_eq]
    apply mex_congr
    intro k
    rw [mem_optionValues, mem_optionValues]
    constructor
    · rintro ⟨s', hs', h0, hn, hv⟩
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp hs'
      have hse' : s' = e * s := hse.symm
      subst hse'
      have hs0 := hpos s hs
      have hle : s * e ≤ n := by rw [Nat.mul_comm]; exact hn
      refine ⟨s, hs, hs0, (Nat.le_div_iff_mul_le he).mpr hle, ?_⟩
      rw [ih (n - e * s) (by omega), Nat.sub_mul_div _ _ _] at hv
      exact hv
    · rintro ⟨s, hs, h0, hn, hv⟩
      have hle : s * e ≤ n := (Nat.le_div_iff_mul_le he).mp hn
      have hle' : e * s ≤ n := by rw [Nat.mul_comm]; exact hle
      have hpos' : 0 < e * s := Nat.mul_pos he h0
      refine ⟨e * s, List.mem_map.mpr ⟨s, hs, rfl⟩, hpos', hle', ?_⟩
      rw [ih (n - e * s) (by omega), Nat.sub_mul_div _ _ _]
      exact hv

/-- `grundy S` is not eventually constant when `S` is nonempty and positive. -/
private theorem grundy_not_eventually_const (S : List Nat) (hpos : ∀ s ∈ S, 0 < s)
    (hne : S ≠ []) : ¬ ∃ M1, ∀ m, M1 ≤ m → grundy S (m + 1) = grundy S m := by
  rintro ⟨M1, hM1⟩
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hne
  have hs0 := hpos s hs
  have hconst : ∀ k, grundy S (M1 + k) = grundy S M1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hM1 (M1 + k) (by omega)
      rw [← Nat.add_assoc, this, ih]
  have hmem : grundy S M1 ∈ optionValues S (grundy S) (M1 + s) :=
    (mem_optionValues _ _ _ _).mpr ⟨s, hs, hs0, by omega, by
      have e : M1 + s - s = M1 := by omega
      rw [e]⟩
  have hn := mex_not_mem (optionValues S (grundy S) (M1 + s))
  rw [← grundy_eq S (M1 + s), hconst s] at hn
  exact hn hmem

/-- Periods of the stretched sequence `n ↦ g0 (n / e)` come from periods of `g0`. -/
private theorem scale_period_back (g0 : Nat → Nat) (e : Nat) (he : 0 < e)
    (hnc : ¬ ∃ M1, ∀ m, M1 ≤ m → g0 (m + 1) = g0 m) (M t : Nat)
    (hper : PeriodicFrom (fun n => g0 (n / e)) M t) :
    ∃ t0, t = e * t0 ∧ PeriodicFrom g0 (M / e) t0 := by
  have ht0 := hper.1
  have hdm := Nat.div_add_mod t e
  have hr : t % e < e := Nat.mod_lt _ he
  have hdiv : ∀ m x, x < e → (e * m + x) / e = m := by
    intro m x hx
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hx, Nat.zero_add]
  generalize hq : t / e = q at hdm
  generalize hr' : t % e = r at hdm hr
  have hr0 : r = 0 := by
    refine Classical.byContradiction fun hrne => ?_
    have hA : ∀ m', M ≤ m' → g0 (m' + q) = g0 m' := by
      intro m' hm'
      have hge : m' ≤ e * m' := Nat.le_mul_of_pos_left _ he
      have := hper.2 (e * m') (by omega)
      simp only at this
      have e1 : e * m' + t = e * (m' + q) + r := by
        rw [Nat.mul_add]; omega
      rw [e1, hdiv _ _ hr, Nat.mul_div_cancel_left _ he] at this
      exact this
    have hB : ∀ m', M ≤ m' → g0 (m' + q + 1) = g0 m' := by
      intro m' hm'
      have hge : m' ≤ e * m' := Nat.le_mul_of_pos_left _ he
      have := hper.2 (e * m' + (e - 1)) (by omega)
      simp only at this
      have e1 : e * m' + (e - 1) + t = e * (m' + q + 1) + (r - 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have e2 : (e * m' + (e - 1)) / e = m' := hdiv _ _ (by omega)
      rw [e1, hdiv _ _ (by omega), e2] at this
      exact this
    apply hnc
    refine ⟨M + q, fun m hm => ?_⟩
    have h1 := hB (m - q) (by omega)
    have h2 := hA (m - q) (by omega)
    have e : m - q + q = m := by omega
    rw [e] at h1 h2
    rw [h1, h2]
  subst hr0
  have ht : t = e * q := by omega
  refine ⟨q, ht, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0; simp at ht; omega
    · exact hq0
  · intro m' hm'
    by_cases hle : M ≤ e * m'
    · have := hper.2 (e * m') hle
      simp only at this
      rw [ht, ← Nat.mul_add, Nat.mul_div_cancel_left _ he, Nat.mul_div_cancel_left _ he] at this
      exact this
    · have hm'2 : m' ≤ M / e := (Nat.le_div_iff_mul_le he).mpr (by rw [Nat.mul_comm]; omega)
      have hm'3 : m' = M / e := by omega
      subst hm'3
      have := hper.2 M (Nat.le_refl _)
      simp only at this
      rw [ht, Nat.add_mul_div_left _ _ he] at this
      exact this

/-- Scaling of least eventual period and least preperiod (Lemma 2.4, second part). -/
theorem scale_least (S : List Nat) (e : Nat) (he : 0 < e) (hpos : ∀ s ∈ S, 0 < s)
    (hne : S ≠ []) :
    (∀ N0, IsLeastPreperiod (grundy S) N0 →
        IsLeastPreperiod (grundy (S.map (e * ·))) (e * N0)) ∧
    (∀ P0, IsLeastEventualPeriod (grundy S) P0 →
        IsLeastEventualPeriod (grundy (S.map (e * ·))) (e * P0)) := by
  have hfun : grundy (S.map (e * ·)) = fun n => grundy S (n / e) :=
    funext (grundy_scale S e he hpos)
  have hnc := grundy_not_eventually_const S hpos hne
  -- forward direction of periodicity
  have fwd : ∀ N0 t0, PeriodicFrom (grundy S) N0 t0 →
      PeriodicFrom (fun n => grundy S (n / e)) (e * N0) (e * t0) := by
    intro N0 t0 h
    refine ⟨Nat.mul_pos he h.1, ?_⟩
    intro n hn
    simp only
    have e1 : (n + e * t0) / e = n / e + t0 := by
      rw [Nat.add_mul_div_left _ _ he]
    rw [e1]
    apply h.2
    exact (Nat.le_div_iff_mul_le he).mpr (by rw [Nat.mul_comm]; exact hn)
  rw [hfun]
  constructor
  · intro N0 hN0
    refine ⟨?_, ?_⟩
    · obtain ⟨t0, ht0⟩ := hN0.1
      exact ⟨e * t0, fwd N0 t0 ht0⟩
    · intro M t ht
      obtain ⟨t0, _, hper0⟩ := scale_period_back _ e he hnc M t ht
      have := hN0.2 (M / e) t0 hper0
      have h2 : N0 * e ≤ M := (Nat.le_div_iff_mul_le he).mp this
      rw [Nat.mul_comm]; exact h2
  · intro P0 hP0
    refine ⟨?_, ?_⟩
    · obtain ⟨N0, hN0⟩ := hP0.1
      exact ⟨e * N0, fwd N0 P0 hN0⟩
    · intro t M ht
      obtain ⟨t0, ht0, hper0⟩ := scale_period_back _ e he hnc M t ht
      have := hP0.2 t0 (M / e) hper0
      rw [ht0]
      exact Nat.mul_le_mul_left e this

end WS2Full
