module

public import WS2Full.Hand.Sources

@[expose] public section

/-!
# U2c: from the cell recurrence to `g = Φ` (end of the proof of Theorem 4.1 of v0.5)

"If the preceding two rows equal `Φ`, uniqueness of (eq:operator) forces the current row": here the
cell recurrence `phi c = mex (optList c)` for all physical cells with `i ≤ 2k+1` gives, by strong
induction on `n`, `grundy (S a p) n = Φ n` for `n < (2k+2) W`.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

private theorem term_eq (neg : Bool) (k h d : Nat) (H : ParH k h d) (g : Nat → Nat) (X : Option Cell) (m n : Nat)
    (hm : 0 < m)
    (hnone : X = none ↔ n < m)
    (hsome : ∀ s, X = some s → Phys neg k h d s ∧ enc neg k h d s + m = n)
    (IH : ∀ j, j < n → g j = Phi neg k h d j) :
    (if m ≤ n then [g (n - m)] else []) = (X.map (phi neg k h d)).toList := by
  cases hX : X with
  | none =>
    have : n < m := hnone.mp hX
    simp [show ¬ m ≤ n by omega]
  | some s =>
    obtain ⟨hs, he⟩ := hsome s hX
    have h1 : ¬ n < m := fun h => by
      have := hnone.mpr h
      rw [hX] at this; cases this
    have h2 : m ≤ n := by omega
    have h3 : n - m = enc neg k h d s := by omega
    simp only [h2, if_true, Option.map_some, Option.toList_some]
    rw [IH (n - m) (by omega), h3, Phi_enc H s hs]

/-- The cell recurrence implies agreement with the Grundy sequence of `S(a,p) = {a, W, c}`. -/
theorem prefix_of_recurrence (H : ParH k h d)
    (hrec : ∀ c : Cell, Phys neg k h d c → c.i ≤ 2 * k + 1 →
      phi neg k h d c = mex (optList neg k h d c)) :
    ∀ n, n < (2 * k + 2) * Wof neg k h d →
      grundy (S (aOf k h d) (pOf neg k h d)) n = Phi neg k h d n := by
  have ha : 0 < aOf k h d := by unfold aOf; have := H.2.1; omega
  have hpg := pOf_gt (neg := neg) H
  have hW := Wof_eq (neg := neg) H
  have hp : aOf k h d < pOf neg k h d := by omega
  have hc2 : 0 < cOf neg k h d := by unfold cOf; omega
  intro n
  refine Nat.strongRecOn n ?_
  clear n
  intro n ih hn
  have IH : ∀ j, j < n → grundy (S (aOf k h d) (pOf neg k h d)) j = Phi neg k h d j :=
    fun j hj => ih j hj (by omega)
  have hphys := phys_decode (neg := neg) H n
  have henc := enc_decode (neg := neg) H n
  obtain ⟨c, hcdef⟩ : ∃ c, c = decode neg k h d n := ⟨_, rfl⟩
  rw [← hcdef] at hphys henc
  have hWpos : 0 < Wof neg k h d := by omega
  have hci : c.i ≤ 2 * k + 1 := by
    have : c.i = n / Wof neg k h d := by rw [hcdef]; simp [decode]
    rw [this]
    have : n / Wof neg k h d < 2 * k + 2 := (Nat.div_lt_iff_lt_mul hWpos).mpr hn
    omega
  rw [grundy_S_eq _ _ ha hp n]
  have hL := term_eq neg k h d H (grundy (S (aOf k h d) (pOf neg k h d))) (srcL neg k h d c)
    (aOf k h d) n ha (by rw [srcL_none H c hphys, henc]) (by
      intro s hs; have := srcL_some H c hphys s hs; rw [henc] at this; exact this) IH
  have hU := term_eq neg k h d H (grundy (S (aOf k h d) (pOf neg k h d))) (srcU c)
    (aOf k h d + pOf neg k h d) n (by omega)
    (by rw [srcU_none H c hphys, henc, ← hW])
    (by
      intro s hs; have := srcU_some H c hphys s hs; rw [henc, hW] at this; exact this) IH
  have hC := term_eq neg k h d H (grundy (S (aOf k h d) (pOf neg k h d))) (srcC neg k h d c)
    (2 * pOf neg k h d - aOf k h d) n (by unfold cOf at hc2; exact hc2)
    (by have := srcC_none H c hphys; unfold cOf at this; rw [this, henc])
    (by
      intro s hs; have := srcC_some H c hphys s hs; unfold cOf at this; rw [henc] at this
      exact this) IH
  unfold opts3
  rw [hL, hU, hC]
  have hopt : ((srcL neg k h d c).map (phi neg k h d)).toList ++
      ((srcU c).map (phi neg k h d)).toList ++ ((srcC neg k h d c).map (phi neg k h d)).toList
      = optList neg k h d c := by
    unfold optList
    cases srcL neg k h d c <;> cases srcU c <;> cases srcC neg k h d c <;> simp
  rw [hopt, ← hrec c hphys hci]
  unfold Phi
  rw [← hcdef]

end WS2Full.Hand
