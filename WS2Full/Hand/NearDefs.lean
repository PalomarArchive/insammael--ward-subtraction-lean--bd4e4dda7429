module

public import WS2Full.Hand.Bits
public import WS2Full.Hand.Sources

@[expose] public section

/-!
# U4a: the near regime, definitions (v0.5 §4.2, eqs. `eq:origins`, `eq:bands`, `eq:pieces`,
`eq:near-word`, `eq:cutoff`)

`a = k d + h`, `1 ≤ h ≤ d`, `T = (k-1) d + h = a - d`, `θ = k mod 2`.
Origins: `R = (2k-1) W`, `R' = R - W`, `A_* = R + a`, `A_* + p = 2 k W`.
Oriented indicators (cells `(i, m, q, r)`, `v = q d + r`, `s = q` the block index):
`B = b [s < k]`, `ξ_0 = [(k-1) d ≤ v < T]`, `ξ_1 = [k d ≤ v < a]`;
`Y = B + (1-θ) [T ≤ v < k d]`, `Z = 1 - B`, `G = B + 2 θ ξ_1`,
`C_0(v) = G(v + d)` for `v < T`, `1` for `v ≥ T`.
-/

namespace WS2Full.Hand

variable {neg : Bool} {k h d : Nat}

/-- `R = (2k-1) W`. -/
def Rof (neg : Bool) (k h d : Nat) : Nat := (2 * k - 1) * Wof neg k h d
/-- `A_* = R + a`. -/
def Astar (neg : Bool) (k h d : Nat) : Nat := Rof neg k h d + aOf k h d
/-- The cut `N` (eq. `eq:cutoff`): `N_- = R + 2a + h`, `N_+ = R + 3a`. -/
def Nof (neg : Bool) (k h d : Nat) : Nat :=
  if neg then Rof neg k h d + 2 * aOf k h d + h else Rof neg k h d + 3 * aOf k h d
/-- `M = N - c`. -/
def Mof (neg : Bool) (k h d : Nat) : Nat := Nof neg k h d - cOf neg k h d
/-- `δ = h` for odd `k`, `d - h` for even `k`. -/
def deltaOf (k h d : Nat) : Nat := if k % 2 = 1 then h else d - h
/-- `ρ = a - h` (`k` odd), `2a - σ d` (`k` even), `σ = [p < 3a]`. -/
def rhoOf (neg : Bool) (k h d : Nat) : Nat :=
  if k % 2 = 1 then aOf k h d - h else (if neg then 2 * aOf k h d - d else 2 * aOf k h d)

/-! ### The letters (eq. `eq:pieces`) as functions of `(q, r)` -/

/-- `B = b [s < k]` with `s = q`. -/
def lB (k q : Nat) : Nat := if q % 2 = 1 ∧ q < k then 1 else 0
/-- `Y = B + (1-θ)[T ≤ v < kd]`. -/
def lY (k h q r : Nat) : Nat := lB k q + (if k % 2 = 0 ∧ q + 1 = k ∧ h ≤ r then 1 else 0)
/-- `Z = 1 - B`. -/
def lZ (k q : Nat) : Nat := 1 - lB k q
/-- `G = B + 2θ ξ_1`. -/
def lG (k q : Nat) : Nat := lB k q + (if k % 2 = 1 ∧ q = k then 2 else 0)
/-- `C_0 = G(v+d)` for `v < T`, `1` for `v ≥ T`. -/
def lC0 (k h q r : Nat) : Nat := if JC k h q r then lG k (q + 1) else 1
/-- `ξ_0 = [(k-1) d ≤ v < T]`. -/
def xi0 (k h q r : Nat) : Nat := if q + 1 = k ∧ r < h then 1 else 0
/-- `ξ_1 = [k d ≤ v < a]`. -/
def xi1 (k q : Nat) : Nat := if q = k then 1 else 0

/-- Letter of component `m` of row `2k-1` (`m = 0` is `C_0`, `m = 4` the positive extra ones). -/
def wordX (k h m q r : Nat) : Nat :=
  if m = 0 then lC0 k h q r else if m = 1 then lY k h q r else if m = 2 then lZ k q
  else if m = 3 then lG k q else 1

/-! ### The static word `P` (eq. `eq:near-word`) -/

/-- The letter at offset `t` of the word on `[A_*, A_* + p)`: components `1, 2, 3, (4)` of row `2k-1`. -/
def wordAt (neg : Bool) (k h d t : Nat) : Nat :=
  let c := decode neg k h d (Astar neg k h d + t)
  wordX k h c.m c.q c.r

/-- The `p`-periodic word `P` on `ℤ` with `P[A_*, A_*+p) = Word_ε`. -/
def Pn (neg : Bool) (k h d : Nat) (x : Int) : Nat :=
  wordAt neg k h d (((x - (Astar neg k h d : Int)) % (pOf neg k h d : Int)).toNat)

/-! ### Arithmetic of the origins -/

theorem pOf_pos (H : ParH k h d) : 0 < pOf neg k h d := by
  have := pOf_gt (neg := neg) H; omega

theorem Rof_add_W (H : ParH k h d) : Rof neg k h d + Wof neg k h d = 2 * k * Wof neg k h d := by
  unfold Rof
  have hk := H.1
  have : (2 * k - 1) * Wof neg k h d + Wof neg k h d = (2 * k - 1 + 1) * Wof neg k h d := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [this]; congr 1; omega

theorem Astar_add_p (H : ParH k h d) : Astar neg k h d + pOf neg k h d = 2 * k * Wof neg k h d := by
  have := Rof_add_W (neg := neg) H
  have hW := Wof_eq (neg := neg) H
  unfold Astar; omega

/-- A cell of row `i` with component `m` and coordinates `(q,r)` has position `i W + m a + y`:
all positions below used are `enc` of explicit cells. -/
theorem enc_odd_row (c : Cell) (hi : c.i = 2 * k - 1) :
    enc neg k h d c = Rof neg k h d + c.m * aOf k h d +
      (if neg then aOf k h d - 1 - (c.q * d + c.r) else c.q * d + c.r) := by
  unfold enc Rof; rw [hi]

end WS2Full.Hand
