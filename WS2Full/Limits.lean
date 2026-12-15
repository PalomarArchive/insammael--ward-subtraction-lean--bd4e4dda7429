module

public import WS2Full.PaperDefs

@[expose] public section

/-! Rational Cauchy representatives of real numbers. We quantify over all
representatives, without assuming a limit is rational. -/
namespace WS2Full.Paper
abbrev Seq := Nat → Rat
def Near (x y : Seq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ n ≥ M, x n < y n + ε ∧ y n < x n + ε
def Cauchy (x : Seq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ n ≥ M, ∀ m ≥ M, x n < x m + ε
def constQ (r : Rat) : Seq := fun _ => r
def Grows (f : Nat → Nat) : Prop := ∀ k, ∃ M, ∀ n ≥ M, k ≤ f n
def EventuallyEq (f : Nat → Nat) (j : Nat) : Prop := ∃ M, ∀ n ≥ M, f n = j
def level (j : Nat) : Rat := if j = 0 then 0 else 8 / (25 * (j : Rat))
def Escapes (d : Nat → Nat) : Prop :=
  ∀ k, ∃ M, ∀ n ≥ M, d n = 0 ∨ k ≤ d n

theorem Near.symm {x y : Seq} (h : Near x y) : Near y x := by
  intro ε he
  obtain ⟨M,H⟩ := h ε he
  exact ⟨M,fun n hn => (H n hn).symm⟩

theorem Near.trans {x y z : Seq} (h : Near x y) (g : Near y z) : Near x z := by
  intro ε he
  obtain ⟨M,H⟩ := h (ε/2) (by grind)
  obtain ⟨K,G⟩ := g (ε/2) (by grind)
  refine ⟨max M K, fun n hn => ?_⟩
  have := H n (by omega)
  have := G n (by omega)
  grind

theorem Near.cauchy {x y : Seq} (h : Near x y) (g : Cauchy y) : Cauchy x := by
  intro ε he
  obtain ⟨M,H⟩ := h (ε/3) (by grind)
  obtain ⟨K,G⟩ := g (ε/3) (by grind)
  refine ⟨max M K, fun n hn m hm => ?_⟩
  have := H n (by omega)
  have := H m (by omega)
  have := G n (by omega) m (by omega)
  grind

theorem const_cauchy (r : Rat) : Cauchy (constQ r) := by
  intro ε he
  exact ⟨0,fun _ _ _ _ => by unfold constQ; grind⟩

theorem cancel_right {a b c : Rat} (hc : 0 < c) (h : a*c < b*c) : a < b := by
  by_cases l : b ≤ a
  · have := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt hc)
    grind
  · grind

theorem exists_nat_above (x : Rat) : ∃ n : Nat, x < n := by
  refine ⟨x.ceil.toNat+1, ?_⟩
  have h := Rat.le_ceil (x:=x)
  have h' := Rat.intCast_lt_intCast.mpr (show x.ceil < ((x.ceil.toNat+1 : Nat) : Int) by omega)
  rw [Rat.intCast_natCast] at h'
  grind

theorem threshold (ε : Rat) (he : 0 < ε) : ∃ K : Nat, ∀ k ≥ K, 500 < ε * (k : Rat) := by
  obtain ⟨K,hK⟩ := exists_nat_above (500 / ε)
  refine ⟨K,fun k hk => ?_⟩
  have := Rat.natCast_le_natCast.mpr hk
  have h := Rat.mul_lt_mul_of_pos_right (show 500 / ε < (k : Rat) by grind) he
  grind

@[simp] theorem level_zero : level 0 = 0 := by simp [level]

theorem level_mul (j : Nat) (hj : 0 < j) : level j * (25 * (j : Rat)) = 8 := by
  have := Rat.natCast_pos.mpr hj
  rw [level,if_neg (by omega)]
  exact Rat.div_mul_cancel (by grind)

theorem level_pos (j : Nat) (hj : 0 < j) : 0 < level j := by
  have := Rat.natCast_pos.mpr hj
  apply cancel_right (show 0 < 25 * (j : Rat) by grind)
  rw [level_mul j hj]
  grind

theorem level_strict {i j : Nat} (hi : 0 < i) (hij : i < j) : level j < level i := by
  have hj : 0 < j := by omega
  have := Rat.natCast_pos.mpr hj
  have h := Rat.natCast_lt_natCast.mpr hij
  have g := Rat.mul_lt_mul_of_pos_left (show 25 * (i : Rat) < 25 * j by grind) (level_pos i hi)
  rw [level_mul i hi] at g
  apply cancel_right (show 0 < 25 * (j : Rat) by grind)
  rwa [level_mul j hj]

theorem escapes_limit {d : Nat → Nat} (hd : Escapes d) :
    Near (fun n => level (d n)) (constQ 0) := by
  intro ε he
  obtain ⟨K,hK⟩ := threshold ε he
  obtain ⟨M,hM⟩ := hd K
  refine ⟨M,fun n hn => ?_⟩
  unfold constQ
  by_cases h : d n = 0
  · simp [h]; grind
  have hp : 0 < d n := by omega
  have h1 := Rat.natCast_pos.mpr hp
  have h2 := hK (d n) ((hM n hn).resolve_left h)
  have h3 := level_pos (d n) hp
  constructor
  · apply cancel_right (show 0 < 25 * (d n : Rat) by grind)
    rw [level_mul _ hp]
    grind
  · grind


/-- Every positive value in the model is isolated on both sides. -/
theorem isolated (j : Nat) (hj : 0 < j) :
    ∃ ε : Rat, 0 < ε ∧ ∀ i, level i < level j + ε → level j < level i + ε → i = j := by
  have a := level_pos j hj
  have b := level_strict hj (show j < j+1 by omega)
  let upper := if j=1 then level j + 1 else level (j-1)
  have u : level j < upper := by
    unfold upper
    split
    · grind
    · exact level_strict (by omega) (by omega)
  let lo := level j - level (j+1)
  let hi := upper - level j
  have hl : 0 < lo := by unfold lo; grind
  have hh : 0 < hi := by unfold hi; grind
  have hl' : lo < level j := by
    have := level_pos (j+1) (by omega)
    unfold lo
    grind
  refine ⟨if lo ≤ hi then lo else hi, by split <;> grind, ?_⟩
  intro i h1 h2
  have hlb : level (j+1) < level i := by
    unfold lo hi at h2
    split at h2 <;> grind
  have hub : level i < upper := by
    unfold lo hi at h1
    split at h1 <;> grind
  have ip : 0 < i := by
    by_cases h : i = 0
    · rw [h,level_zero] at hlb
      have := level_pos (j+1) (by omega)
      grind
    · omega
  by_cases h : j < i
  · by_cases he : j+1 = i
    · rw [he] at hlb
      exact False.elim (Rat.lt_irrefl hlb)
    · have := level_strict (show 0 < j+1 by omega) (show j+1 < i by omega)
      grind
  by_cases h' : i < j
  · unfold upper at hub
    rw [if_neg (show j ≠ 1 by omega)] at hub
    by_cases he : i = j-1
    · rw [he] at hub
      exact False.elim (Rat.lt_irrefl hub)
    · have := level_strict ip (show i < j-1 by omega)
      grind
  omega

theorem fixed_iff (d : Nat → Nat) (j : Nat) (hj : 0 < j) :
    Near (fun n => level (d n)) (constQ (level j)) ↔ EventuallyEq d j := by
  constructor
  · intro h
    obtain ⟨ε,he,hiso⟩ := isolated j hj
    obtain ⟨M,H⟩ := h ε he
    exact ⟨M,fun n hn => hiso (d n) (H n hn).1 (H n hn).2⟩
  · rintro ⟨M,H⟩ ε he
    refine ⟨M,fun n hn => ?_⟩
    dsimp only
    rw [H n hn]
    unfold constQ
    grind

theorem escape_if_avoids (d : Nat → Nat)
    (h : ∀ j, 0 < j → ∃ M, ∀ n ≥ M, d n ≠ j) : Escapes d := by
  intro k
  induction k with
  | zero => exact ⟨0,fun _ _ => Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases hk : k = 0
    · exact ⟨0,fun n _ => by omega⟩
    obtain ⟨M,H⟩ := ih
    obtain ⟨K,G⟩ := h k (by omega)
    refine ⟨max M K,fun n hn => ?_⟩
    have := H n (by omega)
    have := G n (by omega)
    omega

theorem cauchy_cases (d : Nat → Nat) (h : Cauchy (fun n => level (d n))) :
    Escapes d ∨ ∃ j, 0 < j ∧ EventuallyEq d j := by
  by_cases hx : ∀ j, 0 < j → ∃ M, ∀ n ≥ M, d n ≠ j
  · exact Or.inl (escape_if_avoids d hx)
  apply Or.inr
  apply Classical.byContradiction
  intro hn
  apply hx
  intro j hj
  obtain ⟨ε,he,hiso⟩ := isolated j hj
  obtain ⟨M,H⟩ := h ε he
  refine ⟨M,fun n hn' heq => ?_⟩
  apply hn
  refine ⟨j,hj,M, fun m hm => ?_⟩
  have h1 := H m hm n hn'
  have h2 := H n hn' m hm
  dsimp only at h1 h2
  rw [heq] at h1 h2
  exact hiso _ h1 h2

theorem zero_iff (d : Nat → Nat) :
    Near (fun n => level (d n)) (constQ 0) ↔ Escapes d := by
  refine ⟨fun h => escape_if_avoids d ?_, escapes_limit⟩
  intro j hj
  obtain ⟨M,H⟩ := h (level j) (level_pos _ hj)
  refine ⟨M,fun n hn he => ?_⟩
  have h1 := (H n hn).1
  dsimp only at h1
  rw [he] at h1
  unfold constQ at h1
  grind

end WS2Full.Paper
