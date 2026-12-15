module

public import WS2Full.Hand.NearRun
public import WS2Full.Hand.Prefix
public import WS2Full.Hand.ParityCapture

@[expose] public section

/-!
# U4g: Proposition 4.4 (near regime) — window agreement and capture

Steps of the manuscript proof:
(i) cuts `M = N - c`, `N + a`, and the range `R - W ≤ M - 1`, `N + a ≤ R + W` (eq. `eq:cuts`);
(ii) parity agreement of `g = Φ` and `P` on `[M, N+a)` and zero-set agreement on `[M, M+a)`
     (Lemma 4.2 via `NearWindow`; on later odd rows the values differ by an even amount — the
     finding S1 of the independent audit);
(iii) the marker `(g, P)(M-1) = (1, 2θ)`;
(iv) Corollary 2.4 / Theorem 2.2 (`ParityCapture`).
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

theorem cuts (H : ParH k h d) :
    Nof neg k h d = Mof neg k h d + (2 * pOf neg k h d - aOf k h d) ∧ 0 < Mof neg k h d ∧
    Rof neg k h d ≤ Mof neg k h d - 1 + Wof neg k h d ∧
    Nof neg k h d + aOf k h d ≤ Rof neg k h d + Wof neg k h d := by
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have hkd1 := kd_ge H
  have hpg := pOf_gt (neg := neg) H
  have hRW := Wof_eq (neg := neg) H
  have hRn : Wof neg k h d ≤ Rof neg k h d := by
    unfold Rof
    calc Wof neg k h d = 1 * Wof neg k h d := (Nat.one_mul _).symm
      _ ≤ (2 * k - 1) * Wof neg k h d := Nat.mul_le_mul_right _ (by omega)
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    have hMN := MN_neg H
    omega
  · have hw := Wp_pos H hn
    subst hn
    have hMN := MN_pos H
    omega

theorem decode_row_even (H : ParH k h d) (n : Nat)
    (h1 : Rof neg k h d ≤ n + Wof neg k h d) (h2 : n < Rof neg k h d) :
    (decode neg k h d n).i = 2 * k - 2 := by
  have hk := H.1
  have hW : 0 < Wof neg k h d := by
    have := Wof_eq (neg := neg) H; have := pOf_gt (neg := neg) H; omega
  show n / Wof neg k h d = 2 * k - 2
  have e := row_even_add (neg := neg) H
  have e2 : (2 * k - 2 + 1) * Wof neg k h d = Rof neg k h d := by
    rw [Nat.add_mul, Nat.one_mul]; exact e
  exact Nat.div_eq_of_lt_le (by omega) (by rw [e2]; exact h2)

/-- Steps (i)–(ii): parity agreement on `[M, N+a)` and zero-set agreement on `[M, M+a)`. -/
theorem window_pos (H : ParH k h d) (n : Nat) (h1 : Mof neg k h d ≤ n)
    (h2 : n < Nof neg k h d + aOf k h d) :
    grundy (S (aOf k h d) (pOf neg k h d)) n % 2 = Pn neg k h d (n : Int) % 2 ∧
    (n < Mof neg k h d + aOf k h d →
      (grundy (S (aOf k h d) (pOf neg k h d)) n = 0 ↔ Pn neg k h d (n : Int) = 0)) := by
  obtain ⟨c1, c2, c3, c4⟩ := cuts (neg := neg) H
  have hk := H.1
  have hR := Rof_add_W (neg := neg) H
  have hpre := prefix_theorem (neg := neg) H n (by
    have : 2 * k * Wof neg k h d ≤ (2 * k + 2) * Wof neg k h d := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hph := phys_decode (neg := neg) H n
  have hen := enc_decode (neg := neg) H n
  have hg : grundy (S (aOf k h d) (pOf neg k h d)) n = phi neg k h d (decode neg k h d n) := hpre
  rw [hg]
  by_cases hlt : n < Rof neg k h d
  · have hrow := decode_row_even (neg := neg) H n (by omega) hlt
    have := window_even H _ hph hrow (by rw [hen]; exact h1)
    rw [hen] at this
    exact this
  · have hrow := decode_row_odd (neg := neg) H n (by omega) (by omega)
    have := window_odd H _ hph hrow
    rw [hen] at this
    refine ⟨this.1, fun hh => by omega⟩

/-- Step (iii): the marker `(g, P)(M-1) = (1, 2θ)`, via the `ξ_0`-cell of component 1, row `2k-2`. -/
theorem marker_cell (H : ParH k h d) (c : Cell) (hc : Phys neg k h d c) (hi : c.i = 2 * k - 2)
    (hm : c.m = 1) (hx : xi0 k h c.q c.r = 1) (he : enc neg k h d c + 1 = Mof neg k h d) :
    grundy (S (aOf k h d) (pOf neg k h d)) (Mof neg k h d - 1) = 1 ∧
    Pn neg k h d ((Mof neg k h d - 1 : Nat) : Int) % 2 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := cuts (neg := neg) H
  have hk := H.1
  have hR := Rof_add_W (neg := neg) H
  have hM1 : Mof neg k h d - 1 = enc neg k h d c := by omega
  have hF := cmp_F1 H c hc hi hm
  obtain ⟨hphi, hc0⟩ := hF.2.2 hx
  have hpre := prefix_theorem (neg := neg) H (Mof neg k h d - 1) (by
    have : 2 * k * Wof neg k h d ≤ (2 * k + 2) * Wof neg k h d := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hg : grundy (S (aOf k h d) (pOf neg k h d)) (Mof neg k h d - 1) = phi neg k h d c := by
    rw [hpre]; unfold Phi; rw [hM1, decode_enc H c hc]
  have hP := Pn_enc_even H c hc hi (by omega)
  refine ⟨hg.trans hphi, ?_⟩
  rw [hM1, hP, hm]
  simp only [Nat.sub_self, wordX, ↓reduceIte]
  rw [hc0]; omega

theorem near_marker (H : ParH k h d) :
    grundy (S (aOf k h d) (pOf neg k h d)) (Mof neg k h d - 1) = 1 ∧
    Pn neg k h d ((Mof neg k h d - 1 : Nat) : Int) % 2 = 0 := by
  have hk := H.1
  have hh1 := H.2.1
  have hh2 := H.2.2
  have haO : aOf k h d = k * d + h := rfl
  have hkd : (k - 1) * d + d = k * d := by
    have : (k - 1 + 1) * d = (k - 1) * d + d := Nat.succ_mul _ _
    rw [← this]; congr 1; omega
  have hkd1 := kd_ge H
  have hpg := pOf_gt (neg := neg) H
  have hRW := Wof_eq (neg := neg) H
  rcases Bool.eq_false_or_eq_true neg with hn | hn
  · have hw := Wp_neg H hn
    subst hn
    have hMN := MN_neg H
    have hR := Rof_add_W (neg := true) H
    have hRn : Wof true k h d ≤ Rof true k h d := by
      unfold Rof
      calc Wof true k h d = 1 * Wof true k h d := (Nat.one_mul _).symm
        _ ≤ (2 * k - 1) * Wof true k h d := Nat.mul_le_mul_right _ (by omega)
    have hc : Phys true k h d ⟨2 * k - 2, 1, k - 1, 0⟩ :=
      phys_of (by omega) (by omega) (fun e => by omega) (Or.inl (by decide)) (fun _ h' => absurd h' (by decide))
    refine marker_cell H _ hc rfl rfl ?_ ?_
    · simp only [xi0]; rw [if_pos ⟨by omega, by omega⟩]
    · have e := enc_even_row (neg := true) (k := k) (h := h) (d := d) H ⟨2 * k - 2, 1, k - 1, 0⟩ rfl
      simp only [↓reduceIte] at e
      omega
  · have hw := Wp_pos H hn
    subst hn
    have hMN := MN_pos H
    have hR := Rof_add_W (neg := false) H
    have hRn : Wof false k h d ≤ Rof false k h d := by
      unfold Rof
      calc Wof false k h d = 1 * Wof false k h d := (Nat.one_mul _).symm
        _ ≤ (2 * k - 1) * Wof false k h d := Nat.mul_le_mul_right _ (by omega)
    have hc : Phys false k h d ⟨2 * k - 2, 1, k - 1, h - 1⟩ :=
      phys_of (by omega) (by omega) (fun e => by omega) (Or.inl (by decide)) (fun h' => by simp at h')
    refine marker_cell H _ hc rfl rfl ?_ ?_
    · simp only [xi0]; rw [if_pos ⟨by omega, by omega⟩]
    · have e := enc_even_row (neg := false) (k := k) (h := h) (d := d) H ⟨2 * k - 2, 1, k - 1, h - 1⟩ rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      omega

end WS2Full.Hand
