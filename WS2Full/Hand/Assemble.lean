module

public import WS2Full.Hand.HighCases

@[expose] public section

/-!
# U2k: `Φ = mex` assembled from the manuscript's statements (v0.5 Thm 4.1 proof)

Values `0` and `1` come from `zero_exclusion` and `one_treatment` (the same statements as the
manuscript's zero exclusion and its treatment of the value one), values `2` and `3` from the eight
witness theorems of `HighCases` and `high_exhaust`.  Cell-level `omega` lemmas (`zero_product_*`,
`leftone_cell`, `witness_*`, `high_exhaust_*`) are internal steps of those statements.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem optList_mem_iff (c : Cell) (x : Nat) :
    x ∈ optList neg k h d c ↔ (srcL neg k h d c).map (phi neg k h d) = some x ∨
      (srcU c).map (phi neg k h d) = some x ∨ (srcC neg k h d c).map (phi neg k h d) = some x :=
  mem_optList c x

private theorem mem_of_srcVals (c : Cell) (a b e : Nat)
    (hs : srcVals neg k h d c = (some a, some b, some e)) (x : Nat) :
    x ∈ optList neg k h d c ↔ x = a ∨ x = b ∨ x = e := by
  rw [mem_optList]
  unfold srcVals at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  rw [h1, h2, h3]
  simp only [Option.some.injEq]
  constructor <;> intro h <;> omega

private theorem Jbit_cases (k h q r : Nat) : Jbit k h q r = 0 ∨ Jbit k h q r = 1 := by
  unfold Jbit; by_cases hj : JC k h q r <;> simp [hj]

/-- Zero exclusion at the cell level (from the products `Z(c) Z(s) = 0`). -/
theorem zero_excl_cell (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (h0 : phi neg k h d c = 0) : 0 ∉ optList neg k h d c := by
  rw [mem_optList]
  have hz : Zind neg k h d c = 1 := by unfold Zind; simp [h0]
  rintro (e | e | e)
  · obtain ⟨s, hs, hs0⟩ : ∃ s, srcL neg k h d c = some s ∧ phi neg k h d s = 0 := by
      cases hL : srcL neg k h d c with
      | none => rw [hL] at e; simp at e
      | some s => rw [hL] at e; simp only [Option.map_some, Option.some.injEq] at e; exact ⟨s, rfl, e⟩
    have := zero_product_L H c hc hi s hs
    unfold Zind at this; simp [h0, hs0] at this
  · obtain ⟨s, hs, hs0⟩ : ∃ s, srcU c = some s ∧ phi neg k h d s = 0 := by
      cases hL : srcU c with
      | none => rw [hL] at e; simp at e
      | some s => rw [hL] at e; simp only [Option.map_some, Option.some.injEq] at e; exact ⟨s, rfl, e⟩
    have := zero_product_U H c hc hi s hs
    unfold Zind at this; simp [h0, hs0] at this
  · obtain ⟨s, hs, hs0⟩ : ∃ s, srcC neg k h d c = some s ∧ phi neg k h d s = 0 := by
      cases hL : srcC neg k h d c with
      | none => rw [hL] at e; simp at e
      | some s => rw [hL] at e; simp only [Option.map_some, Option.some.injEq] at e; exact ⟨s, rfl, e⟩
    have := zero_product_C H c hc hi s hs
    unfold Zind at this; simp [h0, hs0] at this

private theorem enc_lt (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1) :
    enc neg k h d c < (2 * k + 2) * Wof neg k h d := by
  have hW : 0 < Wof neg k h d := by
    have := Wof_eq (neg := neg) H; have := pOf_gt (neg := neg) H; omega
  have e := congrArg Cell.i (decode_enc H c hc)
  simp only [decode] at e
  exact (Nat.div_lt_iff_lt_mul hW).mp (by rw [e]; omega)

/-- The value one at the cell level: a zero source (`eq:leftone`) and no source of value one
(`one_treatment`, the move-exchange argument). -/
theorem one_cell (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1)
    (h1 : phi neg k h d c = 1) : 0 ∈ optList neg k h d c ∧ 1 ∉ optList neg k h d c := by
  constructor
  · have hl := leftone_cell H c hc hi
    rw [h1] at hl
    simp only [if_true] at hl
    rw [mem_optList]
    left
    cases hL : srcL neg k h d c with
    | none => rw [hL] at hl; simp at hl
    | some s =>
      rw [hL] at hl
      unfold Zind at hl
      have : phi neg k h d s = 0 := by
        by_cases hz : phi neg k h d s = 0
        · exact hz
        · simp [hz] at hl
      simp [this]
  · have hn := enc_lt H c hc hi
    have hP : Phi neg k h d (enc neg k h d c) = 1 := by rw [Phi_enc H c hc, h1]
    obtain ⟨_, _, hno⟩ := one_treatment H _ hn hP
    rw [mem_optList]
    rintro (e | e | e)
    · cases hL : srcL neg k h d c with
      | none => rw [hL] at e; simp at e
      | some s =>
        rw [hL] at e
        simp only [Option.map_some, Option.some.injEq] at e
        obtain ⟨hs, hen⟩ := srcL_some H c hc s hL
        have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
        apply hno (aOf k h d) (Or.inl rfl) (by omega)
        rw [show enc neg k h d c - aOf k h d = enc neg k h d s by omega, Phi_enc H s hs, e]
    · cases hL : srcU c with
      | none => rw [hL] at e; simp at e
      | some s =>
        rw [hL] at e
        simp only [Option.map_some, Option.some.injEq] at e
        obtain ⟨hs, hen⟩ := srcU_some H c hc s hL
        have hW := Wof_eq (neg := neg) H
        have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
        apply hno (Wof neg k h d) (Or.inr (Or.inl rfl)) (by omega)
        rw [show enc neg k h d c - Wof neg k h d = enc neg k h d s by omega, Phi_enc H s hs, e]
    · cases hL : srcC neg k h d c with
      | none => rw [hL] at e; simp at e
      | some s =>
        rw [hL] at e
        simp only [Option.map_some, Option.some.injEq] at e
        obtain ⟨hs, hen⟩ := srcC_some H c hc s hL
        apply hno (cOf neg k h d) (Or.inr (Or.inr rfl)) (by omega)
        rw [show enc neg k h d c - cOf neg k h d = enc neg k h d s by omega, Phi_enc H s hs, e]

/-- `eq:partitions` and the return conditions turn the atomic classes into the bit form. -/
theorem highA_to_high (c : Cell) (hA : HighClassA neg k h d c) : HighClass neg k h d c := by
  unfold HighClassA at hA
  unfold HighClass
  rcases hA with ⟨a, b, c1, d1⟩ | ⟨a, b, c1, d1⟩ | ⟨a, b, c1⟩ | ⟨a, b, c1⟩ | ⟨a, b, c1⟩ |
    ⟨a, b, c1, d1, e1⟩ | ⟨a, b, c1⟩ | ⟨a, b, c1⟩
  · exact Or.inl ⟨a, b, by bitauto⟩
  · refine Or.inr (Or.inl ⟨a, b, ?_, d1⟩)
    simp only [JC] at c1
    bitauto
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, by bitauto⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by bitauto⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by bitauto⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, ?_⟩)))))
    simp only [JC] at c1
    bitauto
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, ?_⟩))))))
    simp only [EP] at c1
    bitauto
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, ?_⟩))))))
    simp only [EP] at c1
    bitauto

/-- **The cell recurrence `Φ = mex` (v0.5 Thm 4.1).**  `0`: zero exclusion; `1`: `eq:leftone` and
the move exchange; `2, 3`: the eight witnesses with their three source values. -/
theorem phi_mex (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i ≤ 2 * k + 1) :
    phi neg k h d c = mex (optList neg k h d c) := by
  symm
  rw [mex_eq_iff]
  by_cases hv : 2 ≤ phi neg k h d c
  · have hJ := Jbit_cases k h c.q c.r
    have hcls := highA_to_high c (high_exhaust_A H c hc hi hv)
    unfold HighClass at hcls
    rcases hcls with hcl | hcl | hcl | hcl | hcl | hcl | hcl | hcl
    · obtain ⟨hp, hs⟩ := witness_even_q2 H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
    · obtain ⟨hp, h1, h2, h3⟩ := witness_odd_q0 H c hc hi hcl
      rw [hp]
      constructor
      · rw [mem_optList]
        rintro (e | e | e)
        · rw [h1] at e; simp at e
        · rw [h2] at e; simp at e
        · have := h3 2 e; omega
      · intro x hx
        rw [mem_optList]
        have : x = 0 ∨ x = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
    · obtain ⟨hp, hs⟩ := witness_odd_q1 H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
    · obtain ⟨hp, hs⟩ := witness_odd_q2 H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
    · obtain ⟨hp, hs⟩ := witness_odd_q3 H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
    · obtain ⟨hp, hs⟩ := return_Jz H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
    · obtain ⟨hp, hs⟩ := return_E_even H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
    · obtain ⟨hp, hs⟩ := return_E_odd H c hc hi hcl
      have hm := mem_of_srcVals c _ _ _ hs
      rw [hp]; constructor
      · rw [hm]; omega
      · intro x hx; rw [hm]; omega
  · have : phi neg k h d c = 0 ∨ phi neg k h d c = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]
      exact ⟨zero_excl_cell H c hc hi h0, fun x hx => by omega⟩
    · obtain ⟨x0, x1⟩ := one_cell H c hc hi h1
      rw [h1]
      exact ⟨x1, fun x hx => by have : x = 0 := by omega
                                subst this; exact x0⟩

end WS2Full.Hand
