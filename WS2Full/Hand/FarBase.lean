module

public import WS2Full.Out.Orbit
public import WS2Full.Hand.Capture

@[expose] public section

/-!
# U3a: the two-move baseline is a paired word (v0.5 Lemma 3.1, `lem:baseline`)

Manuscript (`sections/scattering.tex`): for `l > 2a` the game `{a, l-a}` has sequence `B_l^∞` and its
periodic extension is paired with modulus `l` (eq. `eq:paired`).  The word and the cyclic `mex`
equation are `WS2Full.Out.TwoMove` (`Qc`, `Qc_cyclic`, `grundy_Tp`); the new content here is the
other half of "paired": the ones are exactly the zeros translated by `a` (`Qc_one_iff`), and the
packaging of the extension to `ℤ` as `Hbi`, with `Hbi_paired : Paired a p (Hbi a p)`.
-/

namespace WS2Full.Hand

open WS2Full WS2Full.Out

private theorem fb_mul_swap (a m : Nat) : a * (2 * m) = 2 * a * m := by
  rw [Nat.mul_left_comm, Nat.mul_assoc]

private theorem fb_blk_le (a m B : Nat) (hB : B < 2 * m) : a * B + a ≤ 2 * a * m := by
  have h : a * (B + 1) ≤ a * (2 * m) := Nat.mul_le_mul_left a hB
  rw [Nat.mul_add, Nat.mul_one, fb_mul_swap] at h
  exact h

private theorem fb_blk_eq (a m B : Nat) (hB : B + 1 = 2 * m) : a * B + a = 2 * a * m := by
  rw [← fb_mul_swap, ← hB, Nat.mul_add, Nat.mul_one]

private theorem fb_blk_decomp (a m x : Nat) (ha : 0 < a) (hx : x < 2 * a * m) :
    ∃ B u, x = a * B + u ∧ u < a ∧ B < 2 * m := by
  refine ⟨x / a, x % a, (Nat.div_add_mod x a).symm, Nat.mod_lt _ ha, ?_⟩
  rw [Nat.div_lt_iff_lt_mul ha]
  rw [Nat.mul_comm (2 * m) a, fb_mul_swap]
  exact hx

private theorem fb_Qw_blk (a m r B u : Nat) (ha : 0 < a) (hu : u < a) (hB : B < 2 * m) :
    Qw a m r (a * B + u) = B % 2 := by
  have h1 : a * B + u < 2 * a * m := by have := fb_blk_le a m B hB; omega
  have h2 : (a * B + u) / a = B := by
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hu]; rfl
  unfold Qw
  rw [if_pos h1, h2]

private theorem fb_Qw_tail (a m r t : Nat) :
    Qw a m r (2 * a * m + t) =
      if r < a then 2 else if t < r - a then 0 else if t < a then 2 else 1 := by
  unfold Qw
  have h : ¬ (2 * a * m + t < 2 * a * m) := by omega
  rw [if_neg h, Nat.add_sub_cancel_left]

/-- Lemma 3.1 (proof): in `Q`, the ones are exactly the zeros translated by `a`
(on the cyclic positions `x`, `y1 = x - a` mod the length). -/
theorem Qw_one_iff (a m r x y1 : Nat) (ha : 0 < a) (hm : 1 ≤ m) (hr : r < 2 * a)
    (hx : x < 2 * a * m + r)
    (h1 : (a ≤ x ∧ y1 = x - a) ∨ (x < a ∧ y1 = x + (2 * a * m + r) - a)) :
    Qw a m r x = 1 ↔ Qw a m r y1 = 0 := by
  have hP2 : 2 * a ≤ 2 * a * m := by
    have := Nat.mul_le_mul_left (2 * a) hm
    simpa using this
  by_cases hxP : x < 2 * a * m
  · obtain ⟨B, u, hxe, hu, hB⟩ := fb_blk_decomp a m x ha hxP
    have hBa := fb_blk_le a m B hB
    subst hxe
    rw [fb_Qw_blk a m r B u ha hu hB]
    by_cases hB0 : B = 0
    · subst hB0
      have hCe := fb_blk_eq a m (2 * m - 1) (by omega)
      have hx0 : a * 0 + u = u := by simp
      rw [hx0] at *
      have : (0 : Nat) % 2 = 0 := rfl
      rw [this]
      constructor
      · intro h; omega
      · intro h
        exfalso
        by_cases hur : u + r < a
        · have e1 : y1 = a * (2 * m - 1) + (u + r) := by
            rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
          rw [e1, fb_Qw_blk a m r (2 * m - 1) (u + r) ha hur (by omega)] at h
          omega
        · have e1 : y1 = 2 * a * m + (u + r - a) := by
            rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
          rw [e1, fb_Qw_tail] at h
          by_cases hra : r < a
          · rw [if_pos hra] at h; omega
          · rw [if_neg hra, if_neg (by omega)] at h
            by_cases hh : u + r - a < a
            · rw [if_pos hh] at h; omega
            · rw [if_neg hh] at h; omega
    · have hmul : a * (B - 1) + a = a * B := by
        have h3 : a * (B - 1 + 1) = a * B := by congr 1; omega
        rw [Nat.mul_add, Nat.mul_one] at h3; exact h3
      have e1 : y1 = a * (B - 1) + u := by rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
      rw [e1, fb_Qw_blk a m r (B - 1) u ha hu (by omega)]
      omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = 2 * a * m + t := ⟨x - 2 * a * m, by omega⟩
    rw [fb_Qw_tail]
    have hCe := fb_blk_eq a m (2 * m - 1) (by omega)
    by_cases hta : t < a
    · have e1 : y1 = a * (2 * m - 1) + t := by
        rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
      rw [e1, fb_Qw_blk a m r (2 * m - 1) t ha hta (by omega)]
      have : (2 * m - 1) % 2 = 1 := by omega
      rw [this]
      by_cases hra : r < a
      · rw [if_pos hra]; omega
      · rw [if_neg hra]
        by_cases hs : t < r - a
        · rw [if_pos hs]; omega
        · rw [if_neg hs, if_pos hta]; omega
    · have e1 : y1 = 2 * a * m + (t - a) := by
        rcases h1 with ⟨h, e⟩ | ⟨h, e⟩ <;> omega
      rw [e1, fb_Qw_tail]
      by_cases hra : r < a
      · exfalso; omega
      · by_cases hs : t - a < r - a
        · have hst : ¬ t < r - a := by omega
          simp only [if_neg hra, if_neg hta, if_pos hs, if_neg hst]
        · exfalso; omega

private theorem fb_Qc_mod (a p z : Nat) : Qc a p (z % p) = Qc a p z := by
  unfold Qc; rw [Nat.mod_mod]

private theorem fb_Qc_lt (a p z : Nat) (h : z < p) : Qc a p z = Qw a (mOf a p) (rOf a p) z := by
  unfold Qc; rw [Nat.mod_eq_of_lt h]

private theorem fb_Qc_add_mod (a p z k : Nat) : Qc a p (z % p + k) = Qc a p (z + k) := by
  unfold Qc; rw [Nat.mod_add_mod]

private theorem fb_Qc_add_p (a p z : Nat) : Qc a p (z + p) = Qc a p z := by
  unfold Qc; rw [Nat.add_mod_right]

/-- Lemma 3.1: `Q_z = 1 ↔ Q_{z-a} = 0` (cyclically; `z - a` written `z + (p - a)`). -/
theorem Qc_one_iff (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) (z : Nat) :
    Qc a p z = 1 ↔ Qc a p (z + (p - a)) = 0 := by
  have hpe : 2 * a * mOf a p + rOf a p = p := Nat.div_add_mod p (2 * a)
  have hr : rOf a p < 2 * a := Nat.mod_lt _ (by omega)
  have hm : 1 ≤ mOf a p := by
    unfold mOf; rw [Nat.le_div_iff_mul_le (by omega)]; omega
  rw [← fb_Qc_mod a p z, ← fb_Qc_add_mod a p z (p - a)]
  have hx : z % p < p := Nat.mod_lt _ (by omega)
  generalize z % p = x at hx ⊢
  obtain ⟨y1, e1, h1⟩ : ∃ y1, Qc a p (x + (p - a)) = Qw a (mOf a p) (rOf a p) y1 ∧
      ((a ≤ x ∧ y1 = x - a) ∨ (x < a ∧ y1 = x + (2 * a * mOf a p + rOf a p) - a)) := by
    by_cases hxa : a ≤ x
    · refine ⟨x - a, ?_, Or.inl ⟨hxa, rfl⟩⟩
      have : x + (p - a) = (x - a) + p := by omega
      rw [this, fb_Qc_add_p a p _, fb_Qc_lt a p (x - a) (by omega)]
    · refine ⟨x + (p - a), fb_Qc_lt a p _ (by omega), Or.inr ⟨by omega, by omega⟩⟩
  rw [e1, fb_Qc_lt a p x hx]
  exact Qw_one_iff a (mOf a p) (rOf a p) x y1 ha hm hr (by omega) h1

/-! ## The extension to `ℤ` -/

/-- The periodic extension of `h(n) = t(n - 2a)` (eq. `eq:packet`) to `ℤ`. -/
def Hbi (a p : Nat) (x : Int) : Nat := hh a p (x % (p : Int)).toNat

theorem hh_congr (a p n n' : Nat) (hp : 2 * a < p) (h : n % p = n' % p) : hh a p n = hh a p n' := by
  unfold hh Qc
  have e : (n + (p - 2 * a)) % p = (n' + (p - 2 * a)) % p := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  rw [e]

/-- `Hbi` at a point written as `n + p t`. -/
theorem Hbi_of (a p : Nat) (hp : 2 * a < p) (x : Int) (n : Nat) (q : Int)
    (h : x = (n : Int) + (p : Int) * q) : Hbi a p x = hh a p n := by
  unfold Hbi
  have hp0 : 0 < p := by omega
  have e1 : x % (p : Int) = (n : Int) % (p : Int) := by
    rw [h]; exact Int.add_mul_emod_self_left _ _ _
  have e2 : (n : Int) % (p : Int) = ((n % p : Nat) : Int) := by
    exact (Int.natCast_emod n p).symm
  rw [e1, e2, Int.toNat_natCast]
  exact hh_congr a p _ _ hp (by rw [Nat.mod_mod])

theorem Hbi_nat (a p : Nat) (hp : 2 * a < p) (n : Nat) : Hbi a p (n : Int) = hh a p n :=
  Hbi_of a p hp _ n 0 (by simp)

/-- A representative `n0 < p` of `x`. -/
theorem Hbi_rep (a p : Nat) (hp : 2 * a < p) (x : Int) :
    ∃ n0 : Nat, n0 < p ∧ ∃ q : Int, x = (n0 : Int) + (p : Int) * q := by
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast (show 0 < p by omega)
  refine ⟨(x % (p : Int)).toNat, ?_, x / (p : Int), ?_⟩
  · have h1 := Int.emod_nonneg x (Int.ne_of_gt hpI)
    have h2 := Int.emod_lt_of_pos x hpI
    omega
  · have h1 := Int.emod_nonneg x (Int.ne_of_gt hpI)
    have h2 := Int.emod_add_mul_ediv x (p : Int)
    rw [Int.toNat_of_nonneg h1]
    omega

/-- **Lemma 3.1** (`lem:baseline`), second statement: the periodic extension of the two-move
sequence `t = g_{a,p-a}`, shifted by `2a` (the word `H` of eq. `eq:packet`), is paired with modulus `p`. -/
theorem Hbi_paired (a p : Nat) (ha : 0 < a) (hp : 2 * a < p) : Paired a p (Hbi a p) := by
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨n0, hn0, q, hq⟩ := Hbi_rep a p hp x
    rw [Hbi_of a p hp x n0 q hq, Hbi_of a p hp (x + p) n0 (q + 1) (by rw [hq, Int.mul_add]; omega)]
  · intro x
    obtain ⟨n0, hn0, q, hq⟩ := Hbi_rep a p hp x
    have e0 := Hbi_of a p hp x n0 q hq
    have e1 : Hbi a p (x - a) = hh a p (n0 + (p - a)) :=
      Hbi_of a p hp _ _ (q - 1) (by rw [hq, Int.mul_sub]; omega)
    have e2 : Hbi a p (x + a) = hh a p (n0 + a) :=
      Hbi_of a p hp _ _ q (by rw [hq]; omega)
    rw [e0, e1, e2]
    have key := Qc_cyclic a p ha hp (n0 + (p - 2 * a))
    have c1 : hh a p (n0 + (p - a)) = Qc a p (n0 + (p - 2 * a) + (p - a)) := by
      unfold hh; congr 1; omega
    have c2 : hh a p (n0 + a) = Qc a p (n0 + (p - 2 * a) + a) := by
      unfold hh; congr 1; omega
    rw [c1, c2]
    exact key
  · intro x
    obtain ⟨n0, hn0, q, hq⟩ := Hbi_rep a p hp x
    have e0 := Hbi_of a p hp x n0 q hq
    have e1 : Hbi a p (x - a) = hh a p (n0 + (p - a)) :=
      Hbi_of a p hp _ _ (q - 1) (by rw [hq, Int.mul_sub]; omega)
    rw [e0, e1]
    have key := Qc_one_iff a p ha hp (n0 + (p - 2 * a))
    have c0 : hh a p n0 = Qc a p (n0 + (p - 2 * a)) := rfl
    have c1 : hh a p (n0 + (p - a)) = Qc a p (n0 + (p - 2 * a) + (p - a)) := by
      unfold hh; congr 1; omega
    rw [c0, c1]
    exact key

end WS2Full.Hand
