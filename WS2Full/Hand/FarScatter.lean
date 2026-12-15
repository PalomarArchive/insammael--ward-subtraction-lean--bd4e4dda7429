module

public import WS2Full.Out.Orbit
public import WS2Full.Hand.ParityBase

@[expose] public section

/-!
# U3b: the first three halfrows after `c` (v0.5 Lemma 3.2 `lem:slide`, Lemma 3.3 `lem:scatter`)

Out of band (`2d ≥ a`, i.e. `e ≤ d`).  `g = g_{S(a,p)}`, `H = hh` (`h(n) = t(n-2a)`), `c = 2p - a`,
`L = [ℓ, ℓ+e)`.  The manuscript computes `g` on `[0,2a)` (`WS2Full.Out.Orbit: hh_initial`,
`grundy_S_initial`), on `[2a,c)` (`slide`) and on the three halfrows `[c, c+3a)` by the three-source
`mex` (eqs. `eq:first-opts`, `eq:next-opts`, `eq:third`).  Here the candidate `Fout`
(`H` with `0,1` on `L, a+L` and `2,3` on `c+L, c+a+L`) is shown to equal `g` on `[0, c+3a)` by strong
induction (`scatter_prefix`); the case analysis of the induction step is the case analysis of
Lemma 3.3 (the pieces `sc_S1*`, `sc_R1`, `sc_none3`).  The statements of Lemma 3.3 in the
manuscript's form are `scatter_lemma`, and the exact discrepancy set is `finite_defects`
(eq. `eq:finite-defects` with `L_2 = ∅`).

Existing modules used (recorded in `STATEMENT_DIFFS_KO.md`): `Out.Orbit` (`slide`, `hh_initial`,
`four_orbit`, `six_orbit`, `H_three`, `grundy_S_initial`) — the same lemmas as the manuscript's
Lemma 3.2 and eq. (`eq:orbit`); `Out.Defs` (`Fout`, `hh`, `inL`).  `Out.Support` is **not** used:
the `sc_*` lemmas below are re-proved here.
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

theorem sc_mex (xs : List Nat) (v : Nat) (h : v ∉ xs ∧ ∀ k, k < v → k ∈ xs) :
    mex xs = v := (mex_eq_iff xs v).2 h

theorem sc_hh_eq (a p y z k : Nat) (hp : 0 < p) (h : y = z + k * p) :
    hh a p y = hh a p z := by
  subst h
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z + (k + 1) * p = (z + k * p) + p := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e, hh_add_p a p _ hp, ih]

theorem sc_F0 (a p y : Nat) (h : inL a p y) : Fout a p y = 0 := by
  unfold Fout; rw [if_pos h]

theorem sc_F1 (a p x y : Nat) (hLE : ell a p + ee a p ≤ a) (hy : y = a + x)
    (hx : inL a p x) : Fout a p y = 1 := by
  subst hy
  have hn : ¬ inL a p (a + x) := by
    intro hy; unfold inL at hy; omega
  unfold Fout
  rw [if_neg hn, if_pos ⟨by omega, by simpa using hx⟩]

theorem sc_F2 (a p x y : Nat) (hLE : ell a p + ee a p ≤ a) (hp : 2 * a < p)
    (hy : y = 2 * p - a + x) (hx : inL a p x) : Fout a p y = 2 := by
  subst hy
  have h0 : ¬ inL a p (2 * p - a + x) := by
    intro hy; unfold inL at hy; omega
  have h1 : ¬ (a ≤ 2 * p - a + x ∧ inL a p (2 * p - a + x - a)) := by
    intro ⟨_, hy⟩; unfold inL at hy; omega
  unfold Fout
  rw [if_neg h0, if_neg h1, if_pos ⟨by omega, by simpa using hx⟩]

theorem sc_F3 (a p x y : Nat) (hLE : ell a p + ee a p ≤ a) (hp : 2 * a < p)
    (hy : y = 2 * p + x) (hx : inL a p x) : Fout a p y = 3 := by
  subst hy
  have h0 : ¬ inL a p (2 * p + x) := by
    intro hy; unfold inL at hy; omega
  have h1 : ¬ (a ≤ 2 * p + x ∧ inL a p (2 * p + x - a)) := by
    intro ⟨_, hy⟩; unfold inL at hy; omega
  have h2 : ¬ (2 * p - a ≤ 2 * p + x ∧ inL a p (2 * p + x - (2 * p - a))) := by
    intro ⟨_, hy⟩; unfold inL at hy; omega
  unfold Fout
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos ⟨by omega, by simpa using hx⟩]

theorem sc_Fh (a p y : Nat) (h0 : ¬ inL a p y) (h1 : ¬ (a ≤ y ∧ inL a p (y - a)))
    (h2 : ¬ (2 * p - a ≤ y ∧ inL a p (y - (2 * p - a))))
    (h3 : ¬ (2 * p ≤ y ∧ inL a p (y - 2 * p))) : Fout a p y = hh a p y := by
  unfold Fout
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]

theorem sc_facts (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    ∃ r M : Nat, p = 2 * M + r ∧ r < 2 * a ∧ a ≤ M ∧ (M = a ∨ 2 * a ≤ M) ∧
      ell a p = a - r ∧ ee a p = min r (2 * a - r) ∧ (7 * a ≤ 2 * p ∨ 2 * p ≤ 5 * a) := by
  have h1 := Nat.div_add_mod p (2 * a)
  have h2 : p % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
  have hm : 1 ≤ p / (2 * a) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hob : 7 * a ≤ 2 * p ∨ 2 * p ≤ 5 * a := by
    unfold OutBandCond dist3 at hout; omega
  refine ⟨p % (2 * a), a * (p / (2 * a)), ?_, h2, ?_, ?_, rfl, rfl, hob⟩
  · have e : 2 * a * (p / (2 * a)) = 2 * (a * (p / (2 * a))) := Nat.mul_assoc 2 a _
    omega
  · exact Nat.le_mul_of_pos_right a hm
  · generalize p / (2 * a) = m at *
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this; left; simp
    · right
      have := Nat.mul_le_mul_left a h
      omega

local macro "oi" : tactic => `(tactic| ((try simp only [inL] at *) <;> omega))

theorem sc_lt (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    ∀ n, n < 2 * p - a → Fout a p n = grundy (S a p) n := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  intro n hn
  by_cases h2 : 2 * a ≤ n
  · rw [slide a p ha hp n h2 hn]
    exact sc_Fh a p n (by oi) (by oi) (by oi) (by oi)
  · have hn2 : n < 2 * a := by omega
    rw [grundy_S_initial a p ha hp n hn2]
    by_cases h1 : n < a
    · have hq : n / a = 0 := Nat.div_eq_of_lt h1
      rw [hq]
      show Fout a p n = 0
      by_cases hL : inL a p n
      · exact sc_F0 a p n hL
      · rw [sc_Fh a p n hL (by oi) (by oi) (by oi), (hh_initial a p ha hp n h1).1, if_neg hL]
    · have hq : n / a = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hq]
      show Fout a p n = 1
      obtain ⟨x, rfl⟩ : ∃ x, n = a + x := ⟨n - a, by omega⟩
      have hx : x < a := by omega
      by_cases hL : inL a p x
      · exact sc_F1 a p x _ hLE rfl hL
      · rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), (hh_initial a p ha hp x hx).2, if_neg hL]

theorem sc_R1 (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hbig : 2 * p + a ≤ n) (hR : inL a p (n - (2 * p + a))) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  have o := four_orbit a p ha hp _ hR
  have hFn : Fout a p n = 2 := by
    rw [sc_Fh a p n (by oi) (by oi) (by oi) (by oi), sc_hh_eq a p n (n - (2 * p + a) + a) 2 hp0 (by omega)]
    exact o.2.2.1
  have hy1 : Fout a p (n - a) = 3 := sc_F3 a p _ _ hLE hp (by omega) hR
  have hy2 : Fout a p (n - (a + p)) = 1 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), sc_hh_eq a p _ (n - (2 * p + a)) 1 hp0 (by omega)]
    exact o.2.1
  have hy3 : Fout a p (n - (2 * p - a)) = 0 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), sc_hh_eq a p _ (n - (2 * p + a) + 2 * a) 0 hp0 (by omega)]
    exact o.2.2.2
  rw [hFn, hy1, hy2, hy3]; exact (sc_mex _ _ (by decide)).symm

theorem sc_none3 (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hbig : 2 * p + a ≤ n)
    (hR1 : ¬ (2 * p + a ≤ n ∧ inL a p (n - (2 * p + a))))
    (hR2 : ¬ (3 * p ≤ n ∧ inL a p (n - 3 * p)))
    (hR3 : ¬ (3 * p + a ≤ n ∧ inL a p (n - (3 * p + a))))
    (hR4 : ¬ (4 * p - 2 * a ≤ n ∧ inL a p (n - (4 * p - 2 * a))))
    (hR5 : ¬ (4 * p - a ≤ n ∧ inL a p (n - (4 * p - a)))) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  rw [sc_Fh a p n (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi),
    sc_Fh a p (n - a) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR2 hR3 hR4 hR5; oi),
    sc_Fh a p (n - (a + p)) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR4 hR5; oi),
    sc_Fh a p (n - (2 * p - a)) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR4 hR5; oi) (by clear hR1 hR2 hR3 hR5; oi) (by clear hR1 hR2 hR3 hR4; oi)]
  exact H_three a p ha hp n hn

theorem sc_S1a (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hv : n < 2 * p + a) (ha1 : inL a p (n - (2 * p - a))) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  have six := six_orbit a p ha hp hout _ ha1
  have hFn : Fout a p n = 2 := sc_F2 a p _ n hLE hp (by omega) ha1
  have hy1 : Fout a p (n - a) = 1 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), sc_hh_eq a p _ (n - (2 * p - a) + (p - 2 * a)) 1 hp0 (by omega)]
    exact six.2
  have hy2 : Fout a p (n - (a + p)) = 1 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), sc_hh_eq a p _ (n - (2 * p - a) + (p - 2 * a)) 0 hp0 (by omega)]
    exact six.2
  have hy3 : Fout a p (n - (2 * p - a)) = 0 := sc_F0 a p _ ha1
  rw [hFn, hy1, hy2, hy3]; exact (sc_mex _ _ (by decide)).symm

theorem sc_S1b (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hv : n < 2 * p + a) (hb : inL a p (n - (2 * p - a) - a)) (hba : a ≤ n - (2 * p - a)) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  have o := four_orbit a p ha hp _ hb
  have hFn : Fout a p n = 3 := sc_F3 a p _ n hLE hp (by omega) hb
  have hy1 : Fout a p (n - a) = 2 := sc_F2 a p _ _ hLE hp (by omega) hb
  have hy2 : Fout a p (n - (a + p)) = 0 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), sc_hh_eq a p _ (n - (2 * p - a) - a + (p - a)) 0 hp0 (by omega)]
    exact o.1
  have hy3 : Fout a p (n - (2 * p - a)) = 1 := sc_F1 a p _ _ hLE (by omega) hb
  rw [hFn, hy1, hy2, hy3]; exact (sc_mex _ _ (by decide)).symm

theorem sc_S1c1 (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hv : n < 2 * p + a) (ha1 : ¬ inL a p (n - (2 * p - a)))
    (hb1 : ¬ (a ≤ n - (2 * p - a) ∧ inL a p (n - (2 * p - a) - a))) (hw1 : inL a p (n - (a + p))) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  have hFn := sc_Fh a p n (by oi) (by oi) (by oi) (by oi)
  have o := four_orbit a p ha hp _ hw1
  have hv_lt : n - (2 * p - a) < a := by oi
  have hFw : Fout a p (n - (a + p)) = 0 := sc_F0 a p _ hw1
  have hhy3 : hh a p (n - (2 * p - a)) = 0 := by
    rw [(hh_initial a p ha hp _ hv_lt).1, if_neg ha1]
  have hF3 : Fout a p (n - (2 * p - a)) = 0 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), hhy3]
  have hhy1 : hh a p (n - a) = 1 := by
    rw [sc_hh_eq a p _ (n - (a + p)) 1 hp0 (by omega)]
    exact o.2.1
  have hF1 : Fout a p (n - a) = 1 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), hhy1]
  rw [hFn, H_three a p ha hp n hn, hhy1, hhy3, hF1, hFw, hF3,
    o.2.1, sc_mex [1, 1, 0] 2 (by decide), sc_mex [1, 0, 0] 2 (by decide)]

theorem sc_S1c2 (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hv : n < 2 * p + a) (ha1 : ¬ inL a p (n - (2 * p - a)))
    (hb1 : ¬ (a ≤ n - (2 * p - a) ∧ inL a p (n - (2 * p - a) - a)))
    (hw1 : ¬ inL a p (n - (a + p)))
    (hw : inL a p (n - (a + p) - a)) (hwa : a ≤ n - (a + p)) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  have hFn := sc_Fh a p n (by oi) (by oi) (by oi) (by oi)
  have hva : a ≤ n - (2 * p - a) := by oi
  have hvl : n - (2 * p - a) - a < a := by oi
  have hFw : Fout a p (n - (a + p)) = 1 := sc_F1 a p _ _ hLE (by omega) hw
  have hhw : hh a p (n - (a + p)) = 2 := by
    rw [sc_hh_eq a p _ (a + (n - (a + p) - a)) 0 hp0 (by omega),
      (hh_initial a p ha hp _ (by oi)).2, if_pos hw]
  have hhy3 : hh a p (n - (2 * p - a)) = 1 := by
    rw [sc_hh_eq a p _ (a + (n - (2 * p - a) - a)) 0 hp0 (by omega),
      (hh_initial a p ha hp _ hvl).2, if_neg (fun h => hb1 ⟨hva, h⟩)]
  have hF3 : Fout a p (n - (2 * p - a)) = 1 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), hhy3]
  have hhy1 : hh a p (n - a) = 2 := by
    rw [sc_hh_eq a p _ (n - (a + p)) 1 hp0 (by omega)]
    exact hhw
  have hF1 : Fout a p (n - a) = 2 := by
    rw [sc_Fh a p _ (by oi) (by oi) (by oi) (by oi), hhy1]
  rw [hFn, H_three a p ha hp n hn, hhy1, hhw, hhy3, hF1, hFw, hF3,
    sc_mex [2, 2, 1] 0 (by decide), sc_mex [2, 1, 1] 0 (by decide)]

theorem sc_S1c3 (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) (n : Nat) (hn : 2 * p - a ≤ n)
    (hv : n < 2 * p + a) (ha1 : ¬ inL a p (n - (2 * p - a)))
    (hb1 : ¬ (a ≤ n - (2 * p - a) ∧ inL a p (n - (2 * p - a) - a)))
    (hw1 : ¬ inL a p (n - (a + p)))
    (hw2 : ¬ (a ≤ n - (a + p) ∧ inL a p (n - (a + p) - a))) :
    Fout a p n = mex [Fout a p (n - a), Fout a p (n - (a + p)), Fout a p (n - (2 * p - a))] := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  have hp0 : 0 < p := by omega
  rw [sc_Fh a p n (by clear ha1 hb1 hw1 hw2; oi) (by clear ha1 hb1 hw1 hw2; oi) (by clear hb1 hw1 hw2; oi) (by clear ha1 hw1 hw2; oi),
    sc_Fh a p (n - a) (by clear ha1 hb1 hw1 hw2; oi) (by clear ha1 hb1 hw1 hw2; oi) (by clear ha1 hw1 hw2; oi) (by clear ha1 hb1 hw1 hw2; oi),
    sc_Fh a p (n - (a + p)) (by clear ha1 hb1 hw2; oi) (by clear ha1 hb1 hw1; oi) (by clear ha1 hb1 hw1 hw2; oi) (by clear ha1 hb1 hw1 hw2; oi),
    sc_Fh a p (n - (2 * p - a)) (by clear hb1 hw1 hw2; oi) (by clear ha1 hw1 hw2; oi) (by clear ha1 hb1 hw1 hw2; oi) (by clear ha1 hb1 hw1 hw2; oi)]
  exact H_three a p ha hp n hn

/-- Lemma 3.2 + Lemma 3.3: for `n < c + 3a = 2p + 2a` the candidate `F` equals `g`. -/
theorem scatter_prefix (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    ∀ n, n < 2 * p + 2 * a → Fout a p n = grundy (S a p) n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn3
    by_cases hnc : n < 2 * p - a
    · exact sc_lt a p ha hp hout n hnc
    · have hn : 2 * p - a ≤ n := by omega
      rw [grundy_S_mex3 a p ha hp n hn,
        ← ih (n - a) (by omega) (by omega), ← ih (n - (a + p)) (by omega) (by omega),
        ← ih (n - (2 * p - a)) (by omega) (by omega)]
      by_cases hbig : 2 * p + a ≤ n
      · by_cases hR1 : 2 * p + a ≤ n ∧ inL a p (n - (2 * p + a))
        · exact sc_R1 a p ha hp hout n hn hR1.1 hR1.2
        · exact sc_none3 a p ha hp hout n hn hbig hR1
            (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
      · have hv : n < 2 * p + a := by omega
        by_cases ha1 : inL a p (n - (2 * p - a))
        · exact sc_S1a a p ha hp hout n hn hv ha1
        by_cases hb1 : a ≤ n - (2 * p - a) ∧ inL a p (n - (2 * p - a) - a)
        · exact sc_S1b a p ha hp hout n hn hv hb1.2 hb1.1
        by_cases hw1 : inL a p (n - (a + p))
        · exact sc_S1c1 a p ha hp hout n hn hv ha1 hb1 hw1
        by_cases hw2 : a ≤ n - (a + p) ∧ inL a p (n - (a + p) - a)
        · exact sc_S1c2 a p ha hp hout n hn hv ha1 hb1 hw1 hw2.2 hw2.1
        exact sc_S1c3 a p ha hp hout n hn hv ha1 hb1 hw1 hw2

/-- **Lemma 3.3** (`lem:scatter`, eqs. `eq:scatter`, `eq:third`) in the out-of-band regime `2d ≥ a`
(`L_2 = ∅`, `η ≡ 1`).  With `η(x) = H(x - 2a) = hh (x + (p - 2a))`, `c = 2p - a`:
(1) `η = 1` on `L`; (2) `(g(c+x), g(c+a+x)) = (1+η, 4-η) = (2,3)` on `L`;
(3) both positions agree with `H` for `x ∈ [0,a) ∖ L`; (4) `g(c+2a+x) = H(c+2a+x)` (`[x ∈ L_2] = 0`). -/
theorem scatter_lemma (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (hout : OutBandCond a p) :
    (∀ x, inL a p x → hh a p (x + (p - 2 * a)) = 1) ∧
    (∀ x, inL a p x →
      grundy (S a p) (2 * p - a + x) = 2 ∧ grundy (S a p) (2 * p - a + a + x) = 3) ∧
    (∀ x, x < a → ¬ inL a p x →
      grundy (S a p) (2 * p - a + x) = hh a p (2 * p - a + x) ∧
      grundy (S a p) (2 * p - a + a + x) = hh a p (2 * p - a + a + x)) ∧
    (∀ x, x < a → grundy (S a p) (2 * p - a + 2 * a + x) = hh a p (2 * p - a + 2 * a + x)) := by
  obtain ⟨r, M, hpM, hr, hMa, hM, hℓ, he, hob⟩ := sc_facts a p ha hp hout
  have hLE : ell a p + ee a p ≤ a := by omega
  refine ⟨fun x hx => (six_orbit a p ha hp hout x hx).2, ?_, ?_, ?_⟩
  · intro x hx
    have hxa := inL_lt a p x ha hx
    constructor
    · rw [← scatter_prefix a p ha hp hout _ (by omega)]
      exact sc_F2 a p x _ hLE hp rfl hx
    · rw [← scatter_prefix a p ha hp hout _ (by omega)]
      exact sc_F3 a p x _ hLE hp (by omega) hx
  · intro x hxa hx
    constructor
    · rw [← scatter_prefix a p ha hp hout _ (by omega)]
      exact sc_Fh a p _ (by oi) (by oi) (by oi) (by oi)
    · rw [← scatter_prefix a p ha hp hout _ (by omega)]
      exact sc_Fh a p _ (by oi) (by oi) (by oi) (by oi)
  · intro x hxa
    rw [← scatter_prefix a p ha hp hout _ (by omega)]
    exact sc_Fh a p _ (by oi) (by oi) (by oi) (by oi)

end WS2Full.Hand
