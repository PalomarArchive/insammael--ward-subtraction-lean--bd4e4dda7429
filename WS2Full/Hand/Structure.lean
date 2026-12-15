module

public import WS2Full.Hand.ZeroMask
public import WS2Full.Hand.ZeroOne

@[expose] public section

/-!
# U2i: zero exclusion and the treatment of the value one (v0.5 Thm 4.1 proof)

* `zero_product_L/U/C` — "we exclude zero at the other legal inputs by multiplying zero
  indicators": for a source `s` of the cell `c`, `Z(c) Z(s) = 0` (the products of the target and
  source zero indicators vanish);
* `zero_exclusion` — at a proposed zero no legal source is zero (positions `n`, moves `a, W, c`);
* `leftone_pos` — eq. `eq:leftone`: `[Φ(n) = 1] = [n ≥ a] Z(n - a)`;
* `one_treatment` — "if `Φ(n) = 1`, `eq:leftone` gives a zero at `n - a`; a legal input
  `y = n - s` of value 1 would give `y ≥ a` and a zero at `y - a = (n - a) - s`, a legal input of
  that zero, contradicting the exclusion": a general argument from the two statements above.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-- The three moves `a`, `W`, `c` of `S(a, p)` in the coordinates of this section. -/
def IsMove (neg : Bool) (k h d s : Nat) : Prop :=
  s = aOf k h d ∨ s = Wof neg k h d ∨ s = cOf neg k h d

/-! ### Cell level -/

theorem zero_product_L (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (s : Cell) (hs : srcL neg k h d c = some s) : Zind neg k h d c * Zind neg k h d s = 0 := by
  unfold Zind
  by_cases h0 : phi neg k h d c = 0
  · have := phi_ne_L H c hc hi 0 h0
    rw [hs] at this
    simp only [Option.map_some, ne_eq, Option.some.injEq] at this
    simp [this]
  · simp [h0]

theorem zero_product_U (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (s : Cell) (hs : srcU c = some s) : Zind neg k h d c * Zind neg k h d s = 0 := by
  unfold Zind
  by_cases h0 : phi neg k h d c = 0
  · have := phi_ne_U H c hc hi 0 h0
    rw [hs] at this
    simp only [Option.map_some, ne_eq, Option.some.injEq] at this
    simp [this]
  · simp [h0]

theorem zero_product_C (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (s : Cell) (hs : srcC neg k h d c = some s) : Zind neg k h d c * Zind neg k h d s = 0 := by
  unfold Zind
  by_cases h0 : phi neg k h d c = 0
  · have := phi_ne_C H c hc hi 0 h0
    rw [hs] at this
    simp only [Option.map_some, ne_eq, Option.some.injEq] at this
    simp [this]
  · simp [h0]

/-! ### From moves to cells -/

private theorem cell_of_move (H : ParH k h d) (n : Nat) (m : Nat) (hm : IsMove neg k h d m)
    (hmn : m ≤ n) :
    ∃ s, Phys neg k h d s ∧ enc neg k h d s = n - m ∧
      ((m = aOf k h d ∧ srcL neg k h d (decode neg k h d n) = some s) ∨
       (m = Wof neg k h d ∧ srcU (decode neg k h d n) = some s) ∨
       (m = cOf neg k h d ∧ srcC neg k h d (decode neg k h d n) = some s)) := by
  have hc := phys_decode (neg := neg) H n
  have he := enc_decode (neg := neg) H n
  generalize decode neg k h d n = c at hc he ⊢
  have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
  have hW := Wof_eq (neg := neg) H
  have hpg := pOf_gt (neg := neg) H
  have hcpos : 0 < cOf neg k h d := by unfold cOf; omega
  rcases hm with rfl | rfl | rfl
  · cases hL : srcL neg k h d c with
    | none => have := (srcL_none H c hc).mp hL; omega
    | some s =>
      obtain ⟨hs, he2⟩ := srcL_some H c hc s hL
      exact ⟨s, hs, by omega, Or.inl ⟨rfl, rfl⟩⟩
  · cases hU : srcU c with
    | none => have := (srcU_none H c hc).mp hU; omega
    | some s =>
      obtain ⟨hs, he2⟩ := srcU_some H c hc s hU
      exact ⟨s, hs, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · cases hC : srcC neg k h d c with
    | none => have := (srcC_none H c hc).mp hC; omega
    | some s =>
      obtain ⟨hs, he2⟩ := srcC_some H c hc s hC
      exact ⟨s, hs, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private theorem ci_le (H : ParH k h d) (n : Nat) (hn : n < (2 * k + 2) * Wof neg k h d) :
    (decode neg k h d n).i ≤ 2 * k + 1 := by
  have hW := Wof_eq (neg := neg) H
  have hpg := pOf_gt (neg := neg) H
  have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
  have hWpos : 0 < Wof neg k h d := by omega
  have : (decode neg k h d n).i = n / Wof neg k h d := by simp [decode]
  rw [this]
  have : n / Wof neg k h d < 2 * k + 2 := (Nat.div_lt_iff_lt_mul hWpos).mpr hn
  omega

/-! ### Position level -/

/-- **Zero exclusion.** At a proposed zero no legal source (move `a`, `W` or `c`) is zero. -/
theorem zero_exclusion (H : ParH k h d) (n : Nat) (hn : n < (2 * k + 2) * Wof neg k h d)
    (h0 : Phi neg k h d n = 0) (m : Nat) (hm : IsMove neg k h d m) (hmn : m ≤ n) :
    Phi neg k h d (n - m) ≠ 0 := by
  obtain ⟨s, hs, he, hsrc⟩ := cell_of_move H n m hm hmn
  have hc := phys_decode (neg := neg) H n
  have hi := ci_le (neg := neg) H n hn
  have hz : Zind neg k h d (decode neg k h d n) = 1 := by
    unfold Zind; unfold Phi at h0; simp [h0]
  have hPhi : Phi neg k h d (n - m) = phi neg k h d s := by rw [← he]; exact Phi_enc H s hs
  rw [hPhi]
  intro hs0
  have hzs : Zind neg k h d s = 1 := by unfold Zind; simp [hs0]
  have hprod : Zind neg k h d (decode neg k h d n) * Zind neg k h d s = 0 := by
    rcases hsrc with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact zero_product_L H _ hc hi s e
    · exact zero_product_U H _ hc hi s e
    · exact zero_product_C H _ hc hi s e
  rw [hz, hzs] at hprod
  omega

/-- **Eq. `eq:leftone`**: `[Φ(n) = 1] = [n ≥ a] Z(n - a)`. -/
theorem leftone_pos (H : ParH k h d) (n : Nat) (hn : n < (2 * k + 2) * Wof neg k h d) :
    (if Phi neg k h d n = 1 then 1 else 0) =
      (if aOf k h d ≤ n then (if Phi neg k h d (n - aOf k h d) = 0 then 1 else 0) else 0) := by
  have hc := phys_decode (neg := neg) H n
  have hi := ci_le (neg := neg) H n hn
  have key := leftone_cell H _ hc hi
  have he := enc_decode (neg := neg) H n
  unfold Phi
  rw [key]
  by_cases hle : aOf k h d ≤ n
  · obtain ⟨s, hs, hen, hsrc⟩ := cell_of_move (neg := neg) H n (aOf k h d) (Or.inl rfl) hle
    rcases hsrc with ⟨_, e⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · rw [e]
      simp only [Zind, hle, if_true]
      have : Phi neg k h d (n - aOf k h d) = phi neg k h d s := by
        rw [← hen]; exact Phi_enc H s hs
      unfold Phi at this
      rw [this]
    · have hW := Wof_eq (neg := neg) H
      have hpg := pOf_gt (neg := neg) H
      unfold pOf at hpg; omega
    · have hpg := pOf_gt (neg := neg) H
      unfold cOf pOf at e1; unfold pOf at hpg; omega
  · have hnone : srcL neg k h d (decode neg k h d n) = none := by
      rw [srcL_none H _ hc, he]; omega
    rw [hnone]
    simp [hle]

/-- **Treatment of the value one** (a general argument from `leftone_pos` and `zero_exclusion`):
a proposed one has a zero at `n - a` and no legal source of value one. -/
theorem one_treatment (H : ParH k h d) (n : Nat) (hn : n < (2 * k + 2) * Wof neg k h d)
    (h1 : Phi neg k h d n = 1) :
    aOf k h d ≤ n ∧ Phi neg k h d (n - aOf k h d) = 0 ∧
      ∀ m, IsMove neg k h d m → m ≤ n → Phi neg k h d (n - m) ≠ 1 := by
  have hl := leftone_pos H n hn
  rw [h1] at hl
  simp only [if_true] at hl
  have hle : aOf k h d ≤ n := by
    refine Classical.byContradiction fun hne => ?_; rw [if_neg hne] at hl; omega
  rw [if_pos hle] at hl
  have hz : Phi neg k h d (n - aOf k h d) = 0 := by
    refine Classical.byContradiction fun hne => ?_; rw [if_neg hne] at hl; omega
  refine ⟨hle, hz, ?_⟩
  intro m hm hmn hPm
  have hy : n - m < (2 * k + 2) * Wof neg k h d := by omega
  have hly := leftone_pos H (n - m) hy
  rw [hPm] at hly
  simp only [if_true] at hly
  have hay : aOf k h d ≤ n - m := by
    refine Classical.byContradiction fun hne => ?_; rw [if_neg hne] at hly; omega
  rw [if_pos hay] at hly
  have hzy : Phi neg k h d (n - m - aOf k h d) = 0 := by
    refine Classical.byContradiction fun hne => ?_; rw [if_neg hne] at hly; omega
  -- `y - a = (n - a) - m` is a legal source of the zero `n - a`
  have hex := zero_exclusion H (n - aOf k h d) (by omega) hz m hm (by omega)
  have : n - aOf k h d - m = n - m - aOf k h d := by omega
  rw [this] at hex
  exact hex hzy

end WS2Full.Hand
