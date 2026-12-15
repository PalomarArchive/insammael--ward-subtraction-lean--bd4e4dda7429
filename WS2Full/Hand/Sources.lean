module

public import WS2Full.Hand.ProfileDefs

@[expose] public section

/-!
# U2b: coordinates of positions and the legal sources (manuscript §4.1, eq. `eq:operator` and the
paragraph "To check `L`")

Pure coordinate arithmetic: `decode`/`enc` are mutually inverse on physical cells, and the three
source maps `srcL, srcU, srcC` of `ProfileDefs` are exactly the moves `a`, `W`, `c = 2p - a`.
-/

namespace WS2Full.Hand

/-- Standing hypotheses: `a = k d + h`, `k ≥ 1`, `1 ≤ h ≤ d` (so `0 < d < a`). -/
def ParH (k h d : Nat) : Prop := 1 ≤ k ∧ 1 ≤ h ∧ h ≤ d

/-- The third move `c = 2p - a`. -/
def cOf (neg : Bool) (k h d : Nat) : Nat := 2 * pOf neg k h d - aOf k h d

set_option hygiene false in
macro "negcase" : tactic => `(tactic| (cases neg <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, eq_self, true_implies, false_implies, if_true, if_false, and_true, true_and] at hWv hc' ⊢ <;> omega))

variable {neg : Bool} {k h d : Nat}

private theorem dm (i W s : Nat) (hs : s < W) : (i * W + s) / W = i ∧ (i * W + s) % W = s := by
  have h1 : (s + i * W) / W = s / W + i := Nat.add_mul_div_right s i (by omega)
  have h2 := Nat.add_mul_mod_self_right s i W
  rw [Nat.add_comm (i * W) s]
  rw [Nat.div_eq_of_lt hs] at h1
  rw [Nat.mod_eq_of_lt hs] at h2
  omega

theorem kd_ge (H : ParH k h d) : d ≤ k * d := Nat.le_mul_of_pos_left d (by have := H.1; omega)

theorem vlt (H : ParH k h d) (q r : Nat) (hr : r < d) (hq : q ≤ k) (hqr : q = k → r < h) :
    q * d + r < aOf k h d := by
  unfold aOf
  by_cases e : q = k
  · subst e; have := hqr rfl; omega
  · have h1 : (q + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.succ_mul] at h1
    omega

theorem physv (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    c.q * d + c.r < aOf k h d := vlt H c.q c.r hc.1 hc.2.1 hc.2.2.1


theorem Wof_eq (H : ParH k h d) : Wof neg k h d = aOf k h d + pOf neg k h d := by
  have := kd_ge H
  have := H.1
  have := H.2.1
  have := H.2.2
  cases neg <;> simp only [Wof, pOf, aOf, ite_true, Bool.false_eq_true, ite_false] <;> omega

theorem pOf_gt (H : ParH k h d) : 2 * aOf k h d < pOf neg k h d := by
  have := kd_ge H
  have := H.1
  have := H.2.1
  have := H.2.2
  cases neg <;> simp only [Wof, pOf, aOf, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- Every position is the encoding of its decoded cell, which is physical. -/
theorem enc_decode (H : ParH k h d) (n : Nat) : enc neg k h d (decode neg k h d n) = n := by
  have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
  have hW : 0 < Wof neg k h d := by
    have := Wof_eq (neg := neg) H; have := pOf_gt (neg := neg) H; omega
  have f1 := Nat.div_add_mod' n (Wof neg k h d)
  have f2 := Nat.div_add_mod' (n % Wof neg k h d) (aOf k h d)
  have f3 := Nat.mod_lt (n % Wof neg k h d) ha
  cases neg
  · simp only [enc, decode, ite_false, Bool.false_eq_true]
    rw [Nat.div_add_mod' (n % Wof false k h d % aOf k h d) d]
    omega
  · simp only [enc, decode, ite_true]
    rw [Nat.div_add_mod' (aOf k h d - 1 - n % Wof true k h d % aOf k h d) d]
    omega

private theorem vdec (H : ParH k h d) (v : Nat) (hv : v < aOf k h d) :
    v / d ≤ k ∧ (v / d = k → v % d < h) := by
  have hd : 0 < d := by have := H.2.1; have := H.2.2; omega
  have f4 := Nat.div_add_mod' v d
  have f5 := Nat.mod_lt v hd
  have := H.2.2
  unfold aOf at hv
  constructor
  · refine Classical.byContradiction fun hc => ?_
    have h1 : (k + 1) * d ≤ v / d * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.succ_mul] at h1
    omega
  · intro e
    rw [e] at f4
    omega

theorem phys_decode (H : ParH k h d) (n : Nat) : Phys neg k h d (decode neg k h d n) := by
  have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
  have hd : 0 < d := by have := H.2.1; have := H.2.2; omega
  have hW : 0 < Wof neg k h d := by
    have := Wof_eq (neg := neg) H; have := pOf_gt (neg := neg) H; omega
  have hWa : aOf k h d ≥ d + 1 := by unfold aOf; have := kd_ge H; have := H.2.1; omega
  have f2 := Nat.div_add_mod' (n % Wof neg k h d) (aOf k h d)
  have f3 := Nat.mod_lt (n % Wof neg k h d) ha
  have f6 := Nat.mod_lt n hW
  obtain ⟨m, hm⟩ : ∃ m, m = n % Wof neg k h d / aOf k h d := ⟨_, rfl⟩
  rw [← hm] at f2
  cases neg
  · have hWv : Wof false k h d = 4 * aOf k h d + d := by simp [Wof]
    have hv := vdec H (n % Wof false k h d % aOf k h d) f3
    have f4 := Nat.div_add_mod' (n % Wof false k h d % aOf k h d) d
    have f5 := Nat.mod_lt (n % Wof false k h d % aOf k h d) hd
    simp only [decode, Phys, ← hm, ite_false, Bool.false_eq_true]
    refine ⟨f5, hv.1, hv.2, ?_, by simp⟩
    by_cases m3 : m ≤ 3
    · exact Or.inl m3
    · have m5 : m ≤ 4 := by
        refine Classical.byContradiction fun hc => ?_
        have h1 : 5 * aOf k h d ≤ m * aOf k h d := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain rfl : m = 4 := by omega
      exact Or.inr ⟨trivial, rfl, Nat.div_eq_of_lt (by omega)⟩
  · have hWv : Wof true k h d = 4 * aOf k h d - d := by simp [Wof]
    have hy : aOf k h d - 1 - n % Wof true k h d % aOf k h d < aOf k h d := by omega
    have hv := vdec H _ hy
    have f4 := Nat.div_add_mod' (aOf k h d - 1 - n % Wof true k h d % aOf k h d) d
    have f5 := Nat.mod_lt (aOf k h d - 1 - n % Wof true k h d % aOf k h d) hd
    have m4 : m ≤ 3 := by
      refine Classical.byContradiction fun hc => ?_
      have h1 : 4 * aOf k h d ≤ m * aOf k h d := Nat.mul_le_mul_right _ (by omega)
      omega
    simp only [decode, Phys, ← hm, ite_true]
    refine ⟨f5, hv.1, hv.2, Or.inl m4, ?_⟩
    intro _ m3
    subst m3
    exact (Nat.le_div_iff_mul_le hd).2 (by omega)

theorem decode_enc (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    decode neg k h d (enc neg k h d c) = c := by
  obtain ⟨i, m, q, r⟩ := c
  obtain ⟨hr, hq, hqk, hm, hneg⟩ := hc
  dsimp only at hr hq hqk hm hneg
  have hv := vlt H q r hr hq hqk
  have hd : 0 < d := by have := H.2.1; have := H.2.2; omega
  have hWa : aOf k h d ≥ d + 1 := by unfold aOf; have := kd_ge H; have := H.2.1; omega
  have hmq : m ≤ 4 := by
    rcases hm with m3 | ⟨_, m4, _⟩ <;> omega
  cases neg
  · have hWv : Wof false k h d = 4 * aOf k h d + d := by simp [Wof]
    have hs : m * aOf k h d + (q * d + r) < Wof false k h d := by
      rcases hm with m3 | ⟨_, rfl, rfl⟩
      · have := Nat.mul_le_mul_right (aOf k h d) m3
        omega
      · omega
    have e1 := dm i _ _ hs
    have e2 := dm m _ _ hv
    have e3 := dm q d r hr
    have hn : i * Wof false k h d + m * aOf k h d + (q * d + r)
        = i * Wof false k h d + (m * aOf k h d + (q * d + r)) := Nat.add_assoc _ _ _
    simp only [decode, enc, ite_false, Bool.false_eq_true, hn, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  · have hWv : Wof true k h d = 4 * aOf k h d - d := by simp [Wof]
    have hm3 : m ≤ 3 := by
      rcases hm with m3 | ⟨hf, _, _⟩
      · exact m3
      · exact absurd hf (by decide)
    have hy : aOf k h d - 1 - (q * d + r) < aOf k h d := by omega
    have hs : m * aOf k h d + (aOf k h d - 1 - (q * d + r)) < Wof true k h d := by
      by_cases e : m = 3
      · subst e
        have hq1 := hneg rfl rfl
        have := Nat.mul_le_mul_right d hq1
        omega
      · have := Nat.mul_le_mul_right (aOf k h d) (show m ≤ 2 by omega)
        omega
    have e1 := dm i _ _ hs
    have e2 := dm m _ _ hy
    have e3 := dm q d r hr
    have hn : i * Wof true k h d + m * aOf k h d + (aOf k h d - 1 - (q * d + r))
        = i * Wof true k h d + (m * aOf k h d + (aOf k h d - 1 - (q * d + r))) := Nat.add_assoc _ _ _
    have hw : aOf k h d - 1 - (aOf k h d - 1 - (q * d + r)) = q * d + r := by omega
    simp only [decode, enc, ite_true, hn, e1.1, e1.2, e2.1, e2.2, hw, e3.1, e3.2]

theorem Phi_enc (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    Phi neg k h d (enc neg k h d c) = phi neg k h d c := by
  unfold Phi
  rw [decode_enc H c hc]

/-- `L` is legal iff `n ≥ a`, and then it is the cell of `n - a`. -/
private theorem physU_iff (neg : Bool) (k h d i m q r : Nat) :
    Phys neg k h d ⟨i, m, q, r⟩ ↔ r < d ∧ q ≤ k ∧ (q = k → r < h) ∧ m ≤ 4 ∧
      (neg = true → m ≤ 3 ∧ (m = 3 → 1 ≤ q)) ∧ (neg = false → (m = 4 → q = 0)) := by
  cases neg <;> simp only [Phys] <;> simp <;> omega

private theorem Wv (neg : Bool) (k h d : Nat) :
    Wof neg k h d = if neg then 4 * aOf k h d - d else 4 * aOf k h d + d := rfl

private theorem prelude_facts (H : ParH k h d) (q r : Nat) (hr : r < d) (hq : q ≤ k)
    (hqk : q = k → r < h) :
    aOf k h d = k * d + h ∧ q * d + r < aOf k h d ∧ (q + 1 = k → k * d = q * d + d) ∧
    (q = k → q * d = k * d) ∧ (q + 1 < k → q * d + d + r < aOf k h d) ∧ d + 1 ≤ aOf k h d := by
  refine ⟨rfl, vlt H q r hr hq hqk, ?_, ?_, ?_, ?_⟩
  · intro e; subst e; exact Nat.add_mul q 1 d ▸ (by rw [Nat.one_mul])
  · intro e; rw [e]
  · intro e
    have := vlt H (q + 1) r hr (by omega) (fun e' => by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · unfold aOf; have := kd_ge H; have := H.2.1; omega

private theorem srcL_some_aux (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hs : srcL neg k h d c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + aOf k h d = enc neg k h d c := by
  obtain ⟨i, m, q, r⟩ := c
  rw [physU_iff] at hc
  obtain ⟨hr, hq, hqk, -⟩ := id hc
  have hWv := Wv neg k h d
  have hH := H.2.2
  have hk1 := H.1
  obtain ⟨hav, hv, hq1, hq2, hq3, hda⟩ := prelude_facts H q r hr hq hqk
  have hc' := hc
  simp only [srcL] at hs
  by_cases m1 : 1 ≤ m
  · rw [if_pos m1] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, enc, Nat.add_mul, Nat.one_mul, physU_iff, Nat.zero_mul]
    negcase
  · rw [if_neg m1] at hs
    obtain rfl : m = 0 := by omega
    by_cases i0 : i = 0
    · rw [if_pos i0] at hs; cases hs
    · rw [if_neg i0] at hs
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      by_cases c1 : q + 1 < k
      · rw [if_pos c1] at hs
        obtain rfl := Option.some.inj hs
        simp only [Nat.add_sub_cancel, enc, Nat.add_mul, Nat.one_mul, physU_iff, Nat.zero_mul]
        negcase
      · rw [if_neg c1] at hs
        by_cases c2 : q + 1 = k
        · rw [if_pos c2] at hs
          by_cases c3 : r < h
          · rw [if_pos c3] at hs
            obtain rfl := Option.some.inj hs
            simp only [Nat.add_sub_cancel, enc, Nat.add_mul, Nat.one_mul, physU_iff, Nat.zero_mul]
            negcase
          · rw [if_neg c3] at hs
            obtain rfl := Option.some.inj hs
            simp only [Nat.add_sub_cancel, enc, Nat.add_mul, Nat.one_mul, physU_iff, Nat.zero_mul]
            negcase
        · rw [if_neg c2] at hs
          obtain rfl := Option.some.inj hs
          simp only [Nat.add_sub_cancel, enc, Nat.add_mul, Nat.one_mul, physU_iff, Nat.zero_mul]
          negcase

theorem srcL_none (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    srcL neg k h d c = none ↔ enc neg k h d c < aOf k h d := by
  constructor
  · intro hs
    obtain ⟨i, m, q, r⟩ := c
    rw [physU_iff] at hc
    obtain ⟨hr, hq, hqk, -⟩ := id hc
    have hv := vlt H q r hr hq hqk
    have mi : m = 0 ∧ i = 0 := by
      simp only [srcL] at hs
      by_cases m1 : 1 ≤ m
      · rw [if_pos m1] at hs; cases hs
      · by_cases i0 : i = 0
        · omega
        · rw [if_neg m1, if_neg i0] at hs
          repeat' split at hs
          all_goals cases hs
    obtain ⟨rfl, rfl⟩ := mi
    cases neg <;> simp only [enc, Nat.zero_mul, ite_true, ite_false, Bool.false_eq_true] <;> omega
  · intro hlt
    cases e : srcL neg k h d c with
    | none => rfl
    | some s =>
      have := (srcL_some_aux H c hc s e).2
      omega

theorem srcL_some (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hs : srcL neg k h d c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + aOf k h d = enc neg k h d c :=
  srcL_some_aux H c hc s hs

private theorem encbd (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    c.i * Wof neg k h d ≤ enc neg k h d c ∧ enc neg k h d c < c.i * Wof neg k h d + Wof neg k h d := by
  have hW : 0 < Wof neg k h d := by
    have := Wof_eq (neg := neg) H; have := pOf_gt (neg := neg) H; omega
  have e := congrArg Cell.i (decode_enc H c hc)
  simp only [decode] at e
  have f1 := Nat.div_add_mod' (enc neg k h d c) (Wof neg k h d)
  have f2 := Nat.mod_lt (enc neg k h d c) hW
  rw [e] at f1
  omega

private theorem sm1 (x y : Nat) (h : 1 ≤ x) : (x - 1) * y + y = x * y := by
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]

private theorem sm2 (x y : Nat) (h : 2 ≤ x) : (x - 2) * y + y + y = x * y := by
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 2 := ⟨x - 2, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul]
  omega

theorem srcU_none (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    srcU c = none ↔ enc neg k h d c < Wof neg k h d := by
  have b := encbd H c hc
  unfold srcU
  by_cases i0 : c.i = 0
  · rw [if_pos i0]
    rw [i0] at b
    constructor
    · intro _; omega
    · intro _; rfl
  · rw [if_neg i0]
    have := Nat.mul_le_mul_right (Wof neg k h d) (show 1 ≤ c.i by omega)
    constructor
    · intro hh; cases hh
    · intro hh; omega

theorem srcU_some (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hs : srcU c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + Wof neg k h d = enc neg k h d c := by
  obtain ⟨i, m, q, r⟩ := c
  simp only [srcU] at hs
  by_cases i0 : i = 0
  · rw [if_pos i0] at hs; cases hs
  · rw [if_neg i0] at hs
    obtain rfl := Option.some.inj hs
    have h1 := sm1 i (Wof neg k h d) (by omega)
    refine ⟨hc, ?_⟩
    cases neg <;> simp only [enc, ite_true, ite_false, Bool.false_eq_true] <;> omega

private theorem mmul (m j a : Nat) (e : m = j) : m * a = j * a := by rw [e]

theorem qd_ge (q d : Nat) (hh : 1 ≤ q) : d ≤ q * d := by
  have := Nat.mul_le_mul_right d hh; omega

theorem q0 (q d : Nat) (hh : q < 1) : q * d = 0 := by
  obtain rfl : q = 0 := by omega
  exact Nat.zero_mul d

set_option hygiene false in
macro "leaf " b:term : tactic => `(tactic| (
  try have f1 := sm1 i (Wof $b k h d) (by omega)
  try have f2 := sm2 i (Wof $b k h d) (by omega)
  try have f3 := sm1 q d (by omega)
  try have f4 := sm1 m (aOf k h d) (by omega)
  try have f5 := sm2 m (aOf k h d) (by omega)
  try have f6 := qd_ge q d (by omega)
  try have f7 := q0 q d (by omega)
  try have g0 := mmul m 0 (aOf k h d) (by omega)
  try have g1 := mmul m 1 (aOf k h d) (by omega)
  try have g2 := mmul m 2 (aOf k h d) (by omega)
  try have g3 := mmul m 3 (aOf k h d) (by omega)
  try have g4 := mmul m 4 (aOf k h d) (by omega)
  try have mb4 := Nat.mul_le_mul_right (aOf k h d) (show m ≤ 4 by omega)
  try have mb3 := Nat.mul_le_mul_right (aOf k h d) (show m ≤ 3 by omega)
  try have mb2 := Nat.mul_le_mul_right (aOf k h d) (show m ≤ 2 by omega)
  try have j0 := mmul i 0 (Wof $b k h d) (by omega)
  try have j1 := mmul i 1 (Wof $b k h d) (by omega)
  try have j2 := Nat.mul_le_mul_right (Wof $b k h d) (show i ≤ 1 by omega)))

set_option hygiene false in
macro "csetup" : tactic => `(tactic| (
  obtain ⟨i, m, q, r⟩ := c
  rw [physU_iff] at hc
  obtain ⟨hr, hq, hqk, -⟩ := id hc
  have hWv := Wv neg k h d
  have hH := H.2.2
  have hk1 := H.1
  have hav : aOf k h d = k * d + h := rfl
  have hv := vlt H q r hr hq hqk
  have hkk := sm1 k d hk1
  have hc' := hc
  first | subst hn | cases neg
  all_goals (simp only [srcC, srcT, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, eq_self, true_implies, false_implies, if_true, if_false, and_true, true_and] at hs hWv hc'; repeat' split at hs)))

private theorem srcC_some_pos (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hn : neg = false) (hs : srcC neg k h d c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + cOf neg k h d = enc neg k h d c := by
  csetup
  all_goals first
    | (cases hs; done)
    | (cases hs
       simp only [enc, cOf, pOf, physU_iff, Nat.zero_mul, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, eq_self, true_implies, false_implies, if_true, if_false, and_true, true_and]
       and_intros <;> (leaf false; omega))

private theorem srcC_some_neg (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hn : neg = true) (hs : srcC neg k h d c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + cOf neg k h d = enc neg k h d c := by
  csetup
  all_goals first
    | (cases hs; done)
    | (cases hs
       simp only [enc, cOf, pOf, physU_iff, Nat.zero_mul, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, eq_self, true_implies, false_implies, if_true, if_false, and_true, true_and]
       and_intros <;> (leaf true; omega))

private theorem srcC_some_aux (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hs : srcC neg k h d c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + cOf neg k h d = enc neg k h d c := by
  cases hn : neg
  · exact srcC_some_pos H c (hn ▸ hc) s hn (hn ▸ hs) |> fun x => hn ▸ x
  · exact srcC_some_neg H c (hn ▸ hc) s hn (hn ▸ hs) |> fun x => hn ▸ x

private theorem srcC_none_pos (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c)
    (hn : neg = false) (hs : srcC neg k h d c = none) : enc neg k h d c < cOf neg k h d := by
  csetup
  all_goals first
    | (cases hs; done)
    | (simp only [enc, cOf, pOf, Nat.zero_mul, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, eq_self, true_implies, false_implies, if_true, if_false, and_true, true_and]
       leaf false
       omega)

private theorem srcC_none_neg (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c)
    (hn : neg = true) (hs : srcC neg k h d c = none) : enc neg k h d c < cOf neg k h d := by
  csetup
  all_goals first
    | (cases hs; done)
    | (simp only [enc, cOf, pOf, Nat.zero_mul, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, eq_self, true_implies, false_implies, if_true, if_false, and_true, true_and]
       leaf true
       omega)

theorem srcC_none (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) :
    srcC neg k h d c = none ↔ enc neg k h d c < cOf neg k h d := by
  constructor
  · intro hs
    cases hn : neg
    · exact srcC_none_pos H c (hn ▸ hc) hn (hn ▸ hs) |> fun x => hn ▸ x
    · exact srcC_none_neg H c (hn ▸ hc) hn (hn ▸ hs) |> fun x => hn ▸ x
  · intro hlt
    cases e : srcC neg k h d c with
    | none => rfl
    | some s =>
      have := (srcC_some_aux H c hc s e).2
      omega

theorem srcC_some (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (s : Cell)
    (hs : srcC neg k h d c = some s) :
    Phys neg k h d s ∧ enc neg k h d s + cOf neg k h d = enc neg k h d c :=
  srcC_some_aux H c hc s hs

end WS2Full.Hand
