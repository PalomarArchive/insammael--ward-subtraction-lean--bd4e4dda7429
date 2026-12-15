module

public import WS2Full.Basic

@[expose] public section

/-!
# U2a: the single-index profile `Φ` and the guarded row operator in cell coordinates

Manuscript: H2 `prefix_definitions.tex` (eqs. `eq:operator`, `eq:bits`, `eq:profile`) = v0.5
`sections/profile.tex` (§4, eqs. `eq:operator`, `eq:bits`, `eq:profile`).  Fully general in
`0 < d < a`, `a = k d + h`, `1 ≤ h ≤ d`, no `2d < a`, no coprimality.

A *cell* is `(i, m, q, r)`: row `i`, component `m`, oriented coordinate `v = q d + r`, `r < d`.
`neg = true` is `ε = -1` (reversed order, `W = 4a - d`), `neg = false` is `ε = +1` (`W = 4a + d`,
extra component `m = 4`).  `T = a - d = (k-1) d + h`.
No module of `In/*` or `Out/Support` is imported or copied; the definitions below transcribe the
manuscript formulas (checked numerically by `scripts/check_phi.py` and `scripts/check_cells.py`).
-/

namespace WS2Full.Hand

/-! ## The four bits, `J`, and the head pulse `E` as atomic conditions

For the cell `(i, m, q, r)` with `j = i / 2`, `b = q mod 2`, `v = q d + r`:
* `z = b [q < j]`, `w = b [q ≤ j]`, `u = (1-b)[q ≤ j]`, `ν = (1-b)[q ≤ j+1]`  (eq. `eq:bits`);
* `J = [v ≥ T]`; its complement `jc` is `v < T`, i.e. `q + 1 < k ∨ (q + 1 = k ∧ r < h)`;
* `E = [q = 0] z_j(T + r)`; `T + r` has quotient `k-1` if `h + r < d`, else `k`.
The profile below is eq. `eq:profile` with every indicator and product written out as an `if` on
an atomic linear condition (`1-z-u = [q+b>j]`, `w-z = [j odd, q = j]`, `1-w-u = [q>j]`,
`1-w-ν = [q+b>j+1]` are eq. `eq:partitions`).  The numerical agreement with the sparse
formulas and with `grundy` is checked by `scripts/check_phi.py`. -/

/-- `v < T`. -/
def JC (k h q r : Nat) : Prop := q + 1 < k ∨ (q + 1 = k ∧ r < h)
/-- `E = 1`. -/
def EP (k h d j q r : Nat) : Prop :=
  q = 0 ∧ ((h + r < d ∧ (k - 1) % 2 = 1 ∧ k - 1 < j) ∨ (¬ h + r < d ∧ k % 2 = 1 ∧ k < j))

instance (k h q r : Nat) : Decidable (JC k h q r) := by unfold JC; infer_instance
instance (k h d j q r : Nat) : Decidable (EP k h d j q r) := by unfold EP; infer_instance

/-- Even rows `i = 2j`. -/
def phiEven (neg : Bool) (k h d j m q r : Nat) : Nat :=
  if m = 0 then (if q % 2 = 1 ∧ q < j then (if JC k h q r then 1 else 2) else 0)
  else if m = 1 then (if q % 2 = 1 ∧ q < j then 0 else 1)
  else if m = 2 then
    (if q % 2 = 1 ∧ q < j then 1 else 0)
      + (if q % 2 = 1 ∧ q = j then (if JC k h q r then 3 else 2) else 0)
      + (if neg ∧ EP k h d j q r then 2 else 0)
  else if m = 3 then (if q % 2 = 1 ∧ q ≤ j then 0 else 1)
  else if m = 4 then (if EP k h d j q r then 2 else 0)
  else 0

/-- Odd rows `i = 2j + 1`. -/
def phiOdd (neg : Bool) (k h d j m q r : Nat) : Nat :=
  if m = 0 then (if q % 2 = 1 ∧ q < j then 0 else 1) + (if JC k h q r ∧ j ≤ q then 1 else 0)
  else if m = 1 then
    (if q % 2 = 1 ∧ q < j then 1 else 0)
      + (if ¬ (q % 2 = 1 ∧ q < j) ∧ ¬ (q % 2 = 0 ∧ q ≤ j) then (if JC k h q r then 3 else 2) else 0)
      + (if neg ∧ EP k h d j q r then 2 else 0)
  else if m = 2 then
    ((if q % 2 = 0 ∧ q ≤ j then 1 else 0)
      + (if ¬ (q % 2 = 1 ∧ q ≤ j) ∧ ¬ (q % 2 = 0 ∧ q ≤ j) then (if JC k h q r then 2 else 3) else 0))
      - (if neg ∧ EP k h d j q r then 1 else 0)
  else if m = 3 then
    (if q % 2 = 1 ∧ q ≤ j then 1 else 0)
      + (if ¬ (q % 2 = 1 ∧ q ≤ j) ∧ ¬ (q % 2 = 0 ∧ q ≤ j + 1) then (if JC k h q r then 3 else 2) else 0)
      + (if ¬ neg ∧ EP k h d j q r then 2 else 0)
  else if m = 4 then (if EP k h d j q r then 0 else 1)
  else 0

/-- A cell. -/
structure Cell where
  i : Nat
  m : Nat
  q : Nat
  r : Nat

/-- The profile at a cell. -/
def phi (neg : Bool) (k h d : Nat) (c : Cell) : Nat :=
  if c.i % 2 = 0 then phiEven neg k h d (c.i / 2) c.m c.q c.r
  else phiOdd neg k h d (c.i / 2) c.m c.q c.r

/-- Physical cells: `r < d`, `v < a`, negative quarter 3 has `v ≥ d`, extra cells `m = 4`, `q = 0`
only for the positive sign. -/
def Phys (neg : Bool) (k h d : Nat) (c : Cell) : Prop :=
  c.r < d ∧ c.q ≤ k ∧ (c.q = k → c.r < h) ∧ (c.m ≤ 3 ∨ (neg = false ∧ c.m = 4 ∧ c.q = 0)) ∧
    (neg = true → c.m = 3 → 1 ≤ c.q)

/-! ## The sources `L, U, C` (eq. `eq:operator`), `none` = illegal / negative row -/

/-- `L` (subtract `a`). -/
def srcL (neg : Bool) (k h d : Nat) (c : Cell) : Option Cell :=
  if 1 ≤ c.m then some ⟨c.i, c.m - 1, c.q, c.r⟩
  else if c.i = 0 then none
  else if c.q + 1 < k then some ⟨c.i - 1, 3, c.q + 1, c.r⟩
  else if c.q + 1 = k then
    (if c.r < h then some ⟨c.i - 1, 3, c.q + 1, c.r⟩
     else some ⟨c.i - 1, if neg then 2 else 4, 0, c.r - h⟩)
  else some ⟨c.i - 1, if neg then 2 else 4, 0, c.r + d - h⟩

/-- `U` (subtract `W`). -/
def srcU (c : Cell) : Option Cell :=
  if c.i = 0 then none else some ⟨c.i - 1, c.m, c.q, c.r⟩

/-- Previous-row source at component `l` and coordinate `T + r`. -/
def srcT (k h d : Nat) (c : Cell) (l : Nat) : Option Cell :=
  if c.i = 0 then none
  else if h + c.r < d then some ⟨c.i - 1, l, k - 1, h + c.r⟩
  else some ⟨c.i - 1, l, k, h + c.r - d⟩

/-- `C` (subtract `c = 2W - 3a`). -/
def srcC (neg : Bool) (k h d : Nat) (c : Cell) : Option Cell :=
  if c.m = 4 then srcT k h d c 2
  else if 1 ≤ c.q then
    (if 1 ≤ c.m then (if c.i = 0 then none else some ⟨c.i - 1, c.m - 1, c.q - 1, c.r⟩)
     else (if c.i ≤ 1 then none else some ⟨c.i - 2, 3, c.q, c.r⟩))
  else if neg then srcT k h d c c.m
  else if 2 ≤ c.m then srcT k h d c (c.m - 2)
  else if c.m = 1 then (if c.i ≤ 1 then none else some ⟨c.i - 2, 4, 0, c.r⟩)
  else (if c.i ≤ 1 then none else some ⟨c.i - 2, 3, 0, c.r⟩)

/-- The values of the legal sources, in the order `L, U, C`. -/
def optList (neg : Bool) (k h d : Nat) (c : Cell) : List Nat :=
  [(srcL neg k h d c).map (phi neg k h d), (srcU c).map (phi neg k h d),
   (srcC neg k h d c).map (phi neg k h d)].filterMap id

/-! ## Positions and decoding -/

def aOf (k h d : Nat) : Nat := k * d + h
def Wof (neg : Bool) (k h d : Nat) : Nat :=
  if neg then 4 * aOf k h d - d else 4 * aOf k h d + d
/-- `p = W - a`. -/
def pOf (neg : Bool) (k h d : Nat) : Nat := Wof neg k h d - aOf k h d
/-- The position `n = i W + m a + y` of a cell, `y = v` (`ε = +1`) or `a - 1 - v` (`ε = -1`). -/
def enc (neg : Bool) (k h d : Nat) (c : Cell) : Nat :=
  c.i * Wof neg k h d + c.m * aOf k h d +
    (if neg then aOf k h d - 1 - (c.q * d + c.r) else c.q * d + c.r)

/-- The cell of a position. -/
def decode (neg : Bool) (k h d n : Nat) : Cell :=
  let a := aOf k h d
  let W := Wof neg k h d
  let y := n % W % a
  let v := if neg then a - 1 - y else y
  ⟨n / W, n % W / a, v / d, v % d⟩

/-- The profile as a function of the position. -/
def Phi (neg : Bool) (k h d n : Nat) : Nat := phi neg k h d (decode neg k h d n)

end WS2Full.Hand
