module

public import WS2Full.Basic

@[expose] public section

/-!
# M4: interior band — block-coordinate candidate (manuscript §4.1–4.2, App. A.1)

Positions of halfrow `i` are written as cells `(i, m, q, r)`:
* `m ∈ {0,1,2,3}` is the quarter; for `ε = +1` the extra interval `x = 4a + t` is `m = 4`,
  `q = 0`, `r = t`;
* the oriented coordinate (eq. (30)) is `v = q * d + r` with `r < d`.

With `a = k d + h` (`1 ≤ h ≤ d`) and `T = a - d = (k-1) d + h`, every comparison of `v` used by
the manuscript (with `T`, `a`, the frontiers `A = 2d⌊j/2⌋`, `B`, `C_m`, and the table intervals of
App. A.1) is a linear condition on `(q, r)` against `(k, h, d)`.  The background
`D(i,m,v) = (i + m + ⌊v/d⌋) mod 2` (eq. (31)) is `par (i + m + q)`.

The candidate below transcribes §4.1 (initial rows `i ≤ 2k-3`) and Tables A.2–A.3 of App. A.1
(terminal rows `r = i - (2k-2) ∈ {0,1,2,3}`) into these coordinates.  The predecessor maps
transcribe §4.2 (with legality recomputed from `n ≥ s`).
-/

namespace WS2Full
namespace In

/-- Parity bit `x mod 2`, written as an `if` so that case splits produce literal values. -/
def par (x : Nat) : Nat := if x % 2 = 0 then 0 else 1

/-! ## Structural mex (agrees with `mex` everywhere) -/

/-- `mex` evaluated by a fixed chain of membership tests; equal to `mex` (`smex_eq_mex`).
Closed instances reduce by `decide`. -/
def smex (xs : List Nat) : Nat :=
  if 0 ∉ xs then 0 else if 1 ∉ xs then 1 else if 2 ∉ xs then 2 else if 3 ∉ xs then 3
  else mex xs

/-- Local Grundy check at a cell, with the three predecessor values (`none` = illegal move),
in the order `L` (`-a`), `U` (`-W`), `UL` (`-c`). The first disjunct is Lemma 2.1 (pairing). -/
def LocalB (F0 : Nat) (L U UL : Option Nat) : Prop :=
  (F0 = 1 ∧ L = some 0) ∨ F0 = smex ([L, U, UL].filterMap id)

instance (F0 : Nat) (L U UL : Option Nat) : Decidable (LocalB F0 L U UL) := by
  unfold LocalB; infer_instance

/-! ## Initial rows `0 ≤ i ≤ 2k-3` (§4.1, eqs. (32)–(36))

All `if` conditions below are atomic linear comparisons (nested instead of `∧`/`∨`), so that
case splits produce hypotheses `omega` reads without disjunctions.  Here `j = i / 2`,
`η = j % 2`, `α = 2⌊j/2⌋` (`A = α d`), `β = α + 2η` (`B = β d`). -/

/-- Even initial halfrow `i = 2j`, `S = (A, A, B, B)`: `K` region `v ≥ S_m ↦ m mod 2`,
kink `η = 1, m = 2, v ∈ [B-d, B) ↦ 3`, else `D`; extra cells (`ε = +1`) `↦ 0`. -/
def initEven (i m q : Nat) : Nat :=
  if m = 4 then 0
  else if m ≤ 1 then (if 2 * (i / 2 / 2) ≤ q then par m else par (i + m + q))
  else if 2 * (i / 2 / 2) + 2 * (i / 2 % 2) ≤ q then par m
  else if m = 2 then
    (if i / 2 % 2 = 1 then (if q + 1 = 2 * (i / 2 / 2) + 2 then 3 else par (i + m + q))
     else par (i + m + q))
  else par (i + m + q)

/-- Odd initial halfrow `i = 2j+1` on `v < T`, with `C = (A+ηd, A+d, A+(η+1)d, B+d)`:
ordinary `D` on `v < C_m`, high block `[C_m, T) ↦ 2 + (m mod 2)`. -/
def initOddLow (i m q : Nat) : Nat :=
  if m = 0 then (if q < 2 * (i / 2 / 2) + i / 2 % 2 then par (i + m + q) else 2 + par m)
  else if m = 1 then (if q < 2 * (i / 2 / 2) + 1 then par (i + m + q) else 2 + par m)
  else if m = 2 then
    (if q < 2 * (i / 2 / 2) + i / 2 % 2 + 1 then par (i + m + q) else 2 + par m)
  else (if q < 2 * (i / 2 / 2) + 2 * (i / 2 % 2) + 1 then par (i + m + q) else 2 + par m)

/-- Odd initial halfrow on `v ≥ T`: quarter-0 end `1`, carries `2, 3`, quarter-3 carry `2` on
`v ≥ B + d` and `N`-region `0` on `[T, B+d)`. -/
def initOddHigh (i m q : Nat) : Nat :=
  if m = 0 then 1 else if m = 1 then 2 else if m = 2 then 3
  else if 2 * (i / 2 / 2) + 2 * (i / 2 % 2) + 1 ≤ q then 2 else 0

/-- Odd initial halfrow; `v < T` iff `q + 1 < k ∨ (q + 1 = k ∧ r < h)`; extra cells `↦ 1`. -/
def initOdd (k h i m q r : Nat) : Nat :=
  if m = 4 then 1
  else if q + 1 < k then initOddLow i m q
  else if q + 1 = k then (if r < h then initOddLow i m q else initOddHigh i m q)
  else initOddHigh i m q

/-- Initial-row candidate (both signs; `m = 4` occurs only for `ε = +1`). -/
def initF (k h i m q r : Nat) : Nat :=
  if i % 2 = 0 then initEven i m q else initOdd k h i m q r

/-! ## Terminal rows `2k-2 ≤ i ≤ 2k+1` (App. A.1, Tables A.2–A.3)

Interval dictionary (`ε = -1`, native `u`, oriented `v = a-1-u`):
`u ∈ [0,h) ↔ q = k`, `[h,d) ↔ q = k-1 ∧ r ≥ h`, `[d,d+h) ↔ q = k-1 ∧ r < h`,
`[h,h+d) ↔ q = k-1`, `[0,d) ↔ v ≥ T`, `[a-δ,a) ↔ q = 0 ∧ r < δ` (even `k`, `δ = d-h`).
(`ε = +1`, `v = u`): `[a-h,a) ↔ q = k`, `[a-d-h,a-d) ↔ q = k-1 ∧ r < h`,
`[a-d,a-h) ↔ q = k-1 ∧ r ≥ h`, `[a-d-h,a-h) ↔ q = k-1`, `[a-d,a) ↔ v ≥ T`,
`e:[d-h,d) ↔ r + h ≥ d`, `e:[0,δ) ↔ r < δ`, `3:[0,δ) ↔ q = 0 ∧ r < δ`.
In these coordinates the regular-cell rows of Tables A.2 and A.3 coincide for odd `k` and for even
`k`, `r ∈ {0,1}`; they differ at even `k`, `r ∈ {2,3}` and in the extra cells.  Nesting
`q + 1 = k` before `q = 0` is exact because `k ≥ 2`. -/

/-- odd `k`, `r = 0`: `m:[0,h) ↦ m mod 2` (Table A.2) = `m:[a-h,a) ↦ m mod 2` (Table A.3). -/
def tMo0 (k i m q : Nat) : Nat := if q = k then par m else par (i + m + q)

/-- odd `k`, `r = 1`: `0:[0,h)↦1, 1:[0,h)↦2, 2:[0,h)↦3, 3:[0,h)↦2, 0:[d,d+h)↦2` (Table A.2)
= `0:[a-h,a)↦1, 1:…↦2, 2:…↦3, 3:…↦2, 0:[a-d-h,a-d)↦2` (Table A.3). -/
def tMo1 (k h i m q r : Nat) : Nat :=
  if q = k then (if m = 0 then 1 else if m = 2 then 3 else 2)
  else if q + 1 = k then
    (if m = 0 then (if r < h then 2 else par (i + m + q)) else par (i + m + q))
  else par (i + m + q)

/-- odd `k`, `r = 2`: `0:[0,h)↦0, 1:[0,h)↦1, 2:[0,h)↦2` (both tables). -/
def tMo2 (k i m q : Nat) : Nat :=
  if q = k then (if m ≤ 2 then m else par (i + m + q)) else par (i + m + q)

/-- odd `k`, `r = 3`: `0:[0,h)↦1, 1:[0,h)↦2` (both tables). -/
def tMo3 (k i m q : Nat) : Nat :=
  if q = k then (if m ≤ 1 then m + 1 else par (i + m + q)) else par (i + m + q)

/-- even `k`, `r = 0`: `0:[h,h+d)↦0, 1:[h,h+d)↦1, 2:[h,d)↦2, 2:[d,d+h)↦3` (Table A.2)
= `0,1:[a-d-h,a-h)↦0,1, 2:[a-d-h,a-d)↦3, 2:[a-d,a-h)↦2` (Table A.3). -/
def tMe0 (k h i m q r : Nat) : Nat :=
  if q + 1 = k then
    (if m ≤ 1 then m else if m = 2 then (if h ≤ r then 2 else 3) else par (i + m + q))
  else par (i + m + q)

/-- even `k`, `r = 1`: `0:[h,d)↦1, 0:[d,d+h)↦2, 1:[0,d)↦2, 1:[d,d+h)↦3, 2:[0,h)↦3` (Table A.2)
= `0:[a-d-h,a-d)↦2, 0:[a-d,a-h)↦1, 1:[a-d-h,a-d)↦3, 1:[a-d,a)↦2, 2:[a-h,a)↦3` (Table A.3). -/
def tMe1 (k h i m q r : Nat) : Nat :=
  if q + 1 = k then
    (if m = 0 then (if h ≤ r then 1 else 2) else if m = 1 then (if h ≤ r then 2 else 3)
     else par (i + m + q))
  else if q = k then (if m = 1 then 2 else if m = 2 then 3 else par (i + m + q))
  else par (i + m + q)

/-- even `k`, `r = 2`, `ε = -1`: `0:[h,d)↦2; 2:[a-δ,a)↦2`. -/
def tMe2 (k h d i m q r : Nat) : Nat :=
  if q + 1 = k then
    (if m = 0 then (if h ≤ r then 2 else par (i + m + q)) else par (i + m + q))
  else if q = 0 then
    (if m = 2 then (if r + h < d then 2 else par (i + m + q)) else par (i + m + q))
  else par (i + m + q)

/-- even `k`, `r = 3`, `ε = -1`: `1:[a-δ,a)↦2; 2:[a-δ,a)↦0`. -/
def tMe3 (h d i m q r : Nat) : Nat :=
  if q = 0 then
    (if m = 1 then (if r + h < d then 2 else par (i + m + q))
     else if m = 2 then (if r + h < d then 0 else par (i + m + q)) else par (i + m + q))
  else par (i + m + q)

/-- even `k`, `r = 2`, `ε = +1` (regular cells): `0:[a-d,a-h)↦2`. -/
def tPe2 (k h i m q r : Nat) : Nat :=
  if q + 1 = k then
    (if m = 0 then (if h ≤ r then 2 else par (i + m + q)) else par (i + m + q))
  else par (i + m + q)

/-- even `k`, `r = 3`, `ε = +1` (regular cells): `3:[0,δ)↦2`. -/
def tPe3 (h d i m q r : Nat) : Nat :=
  if q = 0 then (if m = 3 then (if r + h < d then 2 else par (i + m + q)) else par (i + m + q))
  else par (i + m + q)

/-! Extra cells `x = 4a + t` (`t = r`), `ε = +1`.  Default `D_+(i,3,a+t) =
(i + 3 + ⌊(a+t)/d⌋) mod 2 = (i + 3 + k + [t + h ≥ d]) mod 2`. -/

/-- odd `k`, row offset `s ∈ {0,1,2,3}`: `e:[d-h,d) ↦ s mod 2`. -/
def tPxo (s k h d i r : Nat) : Nat := if d ≤ r + h then par s else par (i + 3 + k)

/-- even `k`, `r = 0, 1, 2`: `e:[0,δ) ↦ 0, 1, 2`. -/
def tPxe (s k h d i r : Nat) : Nat := if r + h < d then s else par (i + 3 + k + 1)

/-- even `k`, `r = 3`: no override. -/
def tPxe3 (k h d i r : Nat) : Nat := if r + h < d then par (i + 3 + k) else par (i + 3 + k + 1)

/-- Terminal candidate, `ε = -1` (Table A.2). -/
def termMinus (k h d i m q r : Nat) : Nat :=
  if k % 2 = 1 then
    (if i + 2 = 2 * k then tMo0 k i m q
     else if i + 1 = 2 * k then tMo1 k h i m q r
     else if i = 2 * k then tMo2 k i m q
     else tMo3 k i m q)
  else
    (if i + 2 = 2 * k then tMe0 k h i m q r
     else if i + 1 = 2 * k then tMe1 k h i m q r
     else if i = 2 * k then tMe2 k h d i m q r
     else tMe3 h d i m q r)

/-- Terminal candidate, `ε = +1` (Table A.3). -/
def termPlus (k h d i m q r : Nat) : Nat :=
  if m = 4 then
    (if k % 2 = 1 then
       (if i + 2 = 2 * k then tPxo 0 k h d i r
        else if i + 1 = 2 * k then tPxo 1 k h d i r
        else if i = 2 * k then tPxo 2 k h d i r
        else tPxo 3 k h d i r)
     else
       (if i + 2 = 2 * k then tPxe 0 k h d i r
        else if i + 1 = 2 * k then tPxe 1 k h d i r
        else if i = 2 * k then tPxe 2 k h d i r
        else tPxe3 k h d i r))
  else if k % 2 = 1 then
    (if i + 2 = 2 * k then tMo0 k i m q
     else if i + 1 = 2 * k then tMo1 k h i m q r
     else if i = 2 * k then tMo2 k i m q
     else tMo3 k i m q)
  else
    (if i + 2 = 2 * k then tMe0 k h i m q r
     else if i + 1 = 2 * k then tMe1 k h i m q r
     else if i = 2 * k then tPe2 k h i m q r
     else tPe3 h d i m q r)

/-- Full candidate on rows `i < 2k+2`, `ε = -1`. -/
def FbM (k h d i m q r : Nat) : Nat :=
  if i + 2 < 2 * k then initF k h i m q r else termMinus k h d i m q r

/-- Full candidate on rows `i < 2k+2`, `ε = +1`. -/
def FbP (k h d i m q r : Nat) : Nat :=
  if i + 2 < 2 * k then initF k h i m q r else termPlus k h d i m q r

/-! ## Predecessor values (§4.2), `ε = -1`: `W = 4a - d`, `c = 5a - 2d`

Legality is recomputed from `n ≥ s`: `L` needs `m ≥ 1 ∨ i ≥ 1`; `U` needs `i ≥ 1`; `UL` needs
`i ≥ 2` on the two-row branch (`m = 0`, `v ≥ d`) and `i ≥ 1` otherwise.  (This includes the
normal branch `m ≥ 1, v ≥ d` at `i = 1`; see erratum E2.) -/

/-- `L` (subtract `a`). -/
def LvalM (k h d i m q r : Nat) : Option Nat :=
  if 1 ≤ m then some (FbM k h d i (m - 1) q r)
  else if i = 0 then none
  else if q + 1 < k then some (FbM k h d (i - 1) 3 (q + 1) r)
  else if q + 1 = k then
    (if r < h then some (FbM k h d (i - 1) 3 (q + 1) r) else some (FbM k h d (i - 1) 2 0 (r - h)))
  else some (FbM k h d (i - 1) 2 0 (r + d - h))

/-- `U` (subtract `W`). -/
def UvalM (k h d i m q r : Nat) : Option Nat :=
  if i = 0 then none else some (FbM k h d (i - 1) m q r)

/-- `UL` (subtract `c`); `T + r` is `(k-1, h+r)` if `h + r < d`, else `(k, h+r-d)`. -/
def ULvalM (k h d i m q r : Nat) : Option Nat :=
  if 1 ≤ q then
    (if 1 ≤ m then (if i = 0 then none else some (FbM k h d (i - 1) (m - 1) (q - 1) r))
     else (if i ≤ 1 then none else some (FbM k h d (i - 2) 3 q r)))
  else if i = 0 then none
  else if h + r < d then some (FbM k h d (i - 1) m (k - 1) (h + r))
  else some (FbM k h d (i - 1) m k (h + r - d))

/-! ## Predecessor values (§4.2), `ε = +1`: `W = 4a + d`, `c = 5a + 2d` -/

def LvalP (k h d i m q r : Nat) : Option Nat :=
  if m = 4 then some (FbP k h d i 3 0 r)
  else if 1 ≤ m then some (FbP k h d i (m - 1) q r)
  else if i = 0 then none
  else if q + 1 < k then some (FbP k h d (i - 1) 3 (q + 1) r)
  else if q + 1 = k then
    (if r < h then some (FbP k h d (i - 1) 3 (q + 1) r) else some (FbP k h d (i - 1) 4 0 (r - h)))
  else some (FbP k h d (i - 1) 4 0 (r + d - h))

def UvalP (k h d i m q r : Nat) : Option Nat :=
  if i = 0 then none else some (FbP k h d (i - 1) m q r)

def ULvalP (k h d i m q r : Nat) : Option Nat :=
  if m = 4 then
    (if i = 0 then none
     else if h + r < d then some (FbP k h d (i - 1) 2 (k - 1) (h + r))
     else some (FbP k h d (i - 1) 2 k (h + r - d)))
  else if 1 ≤ q then
    (if 1 ≤ m then (if i = 0 then none else some (FbP k h d (i - 1) (m - 1) (q - 1) r))
     else (if i ≤ 1 then none else some (FbP k h d (i - 2) 3 q r)))
  else if 2 ≤ m then
    (if i = 0 then none
     else if h + r < d then some (FbP k h d (i - 1) (m - 2) (k - 1) (h + r))
     else some (FbP k h d (i - 1) (m - 2) k (h + r - d)))
  else if m = 1 then (if i ≤ 1 then none else some (FbP k h d (i - 2) 4 0 r))
  else (if i ≤ 1 then none else some (FbP k h d (i - 2) 3 q r))

/-! ## Capture shift `n ↦ n - p` (App. A.5) at the cell level -/

/-- Value at the cell of `n - p`, `ε = -1` (`p = 3a - d = W - a`):
`m ≤ 1 ↦ (i-1, m+1, v)`, `m = 2, v ≥ d ↦ (i-1, 3, v)`, `m = 2, v < d ↦ (i, 0, T+v)`,
`m = 3 ↦ (i, 0, v-d)`. -/
def ShiftValM (k h d i m q r : Nat) : Nat :=
  if m ≤ 1 then FbM k h d (i - 1) (m + 1) q r
  else if m = 2 then
    (if 1 ≤ q then FbM k h d (i - 1) 3 q r
     else if h + r < d then FbM k h d i 0 (k - 1) (h + r) else FbM k h d i 0 k (h + r - d))
  else FbM k h d i 0 (q - 1) r

/-- Value at the cell of `n - p`, `ε = +1` (`p = 3a + d = W - a`):
`m ≤ 2 ↦ (i-1, m+1, v)`, `m = 3, v < d ↦` extra `(i-1, t = v)`, `m = 3, v ≥ d ↦ (i, 0, v-d)`,
extra `t ↦ (i, 0, T+t)`. -/
def ShiftValP (k h d i m q r : Nat) : Nat :=
  if m ≤ 2 then FbP k h d (i - 1) (m + 1) q r
  else if m = 3 then (if q = 0 then FbP k h d (i - 1) 4 0 r else FbP k h d i 0 (q - 1) r)
  else if h + r < d then FbP k h d i 0 (k - 1) (h + r) else FbP k h d i 0 k (h + r - d)

/-! ## Decoded coordinates of a position `n` -/

def dI (W n : Nat) : Nat := n / W
def dM (a W n : Nat) : Nat := n % W / a
/-- oriented coordinate `v` of `n` for `ε = -1` -/
def dVm (a W n : Nat) : Nat := a - 1 - n % W % a
/-- oriented coordinate `v` of `n` for `ε = +1` -/
def dVp (a W n : Nat) : Nat := n % W % a

/-! ## Valid cells -/

/-- Valid `ε = -1` cell: `r < d`, `v < a`, quarter `3` has `v ≥ d`. -/
def ValidM (k h d m q r : Nat) : Prop :=
  r < d ∧ q ≤ k ∧ (q = k → r < h) ∧ m ≤ 3 ∧ (m = 3 → 1 ≤ q)

/-- Valid `ε = +1` cell: `r < d`, `v < a`; extra cells are `m = 4, q = 0`. -/
def ValidP (k h d m q r : Nat) : Prop :=
  r < d ∧ q ≤ k ∧ (q = k → r < h) ∧ m ≤ 4 ∧ (m = 4 → q = 0)

/-! ## Positions `n` -/

/-- Encoding `n = i W + m a + u`, `u = a - 1 - v` (`ε = -1`). -/
def encM (a d i m q r : Nat) : Nat := i * (4 * a - d) + m * a + (a - 1 - (q * d + r))

/-- Encoding `n = i W + m a + u`, `u = v` (`ε = +1`; `m = 4` is the extra cell). -/
def encP (a d i m q r : Nat) : Nat := i * (4 * a + d) + m * a + (q * d + r)

/-- The candidate as a function of `n` for given `k, h` (`ε = -1`). -/
def GM (k h a d n : Nat) : Nat :=
  FbM k h d (dI (4 * a - d) n) (dM a (4 * a - d) n)
    (dVm a (4 * a - d) n / d) (dVm a (4 * a - d) n % d)

/-- The candidate as a function of `n` for given `k, h` (`ε = +1`). -/
def GP (k h a d n : Nat) : Nat :=
  FbP k h d (dI (4 * a + d) n) (dM a (4 * a + d) n)
    (dVp a (4 * a + d) n / d) (dVp a (4 * a + d) n % d)

/-- The candidate as a function of `n` (`ε = -1`). -/
def FM (a d n : Nat) : Nat := GM (inK a d) (inH a d) a d n

/-- The candidate as a function of `n` (`ε = +1`). -/
def FP (a d n : Nat) : Nat := GP (inK a d) (inH a d) a d n

/-! ## The value at `n - 1` (for the rising edges of Lemma 2.3 (c)) -/

/-- Value at the cell of `n - 1`, `ε = -1` (`u = a-1-v` decreases by one, i.e. `v + 1`;
at `v = a - 1` step back one quarter, or one row from `m = 0` to `(i-1, 3, v = d)`). -/
def Prev1ValM (k h d i m q r : Nat) : Nat :=
  if q = k then
    (if r + 1 = h then
      (if 1 ≤ m then FbM k h d i (m - 1) 0 0 else FbM k h d (i - 1) 3 1 0)
     else FbM k h d i m q (r + 1))
  else if r + 1 < d then FbM k h d i m q (r + 1) else FbM k h d i m (q + 1) 0

/-- Value at the cell of `n - 1`, `ε = +1` (`v - 1`; at `v = 0` step back one quarter, from
the extra cell `t = 0` to `(i, 3, v = a-1)`, from `m = 0` to the extra cell `(i-1, t = d-1)`). -/
def Prev1ValP (k h d i m q r : Nat) : Nat :=
  if m = 4 then (if 1 ≤ r then FbP k h d i 4 0 (r - 1) else FbP k h d i 3 k (h - 1))
  else if 1 ≤ r then FbP k h d i m q (r - 1)
  else if 1 ≤ q then FbP k h d i m (q - 1) (d - 1)
  else if 1 ≤ m then FbP k h d i (m - 1) k (h - 1)
  else FbP k h d (i - 1) 4 0 (d - 1)

/-! ## Cell regions of the position windows used in §4.4 -/

/-- Cells of the capture window `[N_- + p, N_- + p + c)` (`ε = -1`). -/
def CapRegM (k h d i m q r : Nat) : Prop :=
  (i = 2 * k ∧ ((m = 1 ∧ q + 1 ≤ k) ∨ m = 2 ∨ m = 3)) ∨
  (i = 2 * k + 1 ∧ (m = 0 ∨ (m = 1 ∧ (1 ≤ q ∨ d ≤ r + h))))

/-- Cells of the capture window `[N_+ + p, N_+ + p + c)` (`ε = +1`). -/
def CapRegP (k i m q : Nat) : Prop :=
  (i = 2 * k ∧ 2 ≤ m) ∨ (i = 2 * k + 1 ∧ (m ≤ 2 ∨ (m = 3 ∧ q = 0)))

/-- Cells of `[N_- + 1, N_- + p]` (`ε = -1`). -/
def EdgeRegM (k d i m q r : Nat) : Prop :=
  (i + 1 = 2 * k ∧ ((m = 2 ∧ (q + 2 ≤ k ∨ (q + 1 = k ∧ r + 2 ≤ d))) ∨ m = 3)) ∨
  (i = 2 * k ∧ (m = 0 ∨ (m = 1 ∧ (q = k ∨ (q + 1 = k ∧ r + 1 = d)))))

/-- Cells of `[N_+ + 1, N_+ + p]` (`ε = +1`). -/
def EdgeRegP (k i m q r : Nat) : Prop :=
  (i + 1 = 2 * k ∧ ((m = 3 ∧ (1 ≤ q ∨ 1 ≤ r)) ∨ m = 4)) ∨
  (i = 2 * k ∧ (m ≤ 1 ∨ (m = 2 ∧ q = 0 ∧ r = 0)))

/-- Cells of `[N_-, N_- + p)` (`ε = -1`). -/
def PerRegM (k i m q : Nat) : Prop :=
  (i + 1 = 2 * k ∧ ((m = 2 ∧ q + 1 ≤ k) ∨ m = 3)) ∨ (i = 2 * k ∧ (m = 0 ∨ (m = 1 ∧ q = k)))

/-- Cells of `[N_+, N_+ + p)` (`ε = +1`). -/
def PerRegP (k i m : Nat) : Prop :=
  (i + 1 = 2 * k ∧ 3 ≤ m) ∨ (i = 2 * k ∧ m ≤ 1)

/-- First cell of the `2`-run in the period word (table in §4.4), `ε = -1`. -/
def EdgeCellM (k h d i m q r : Nat) : Prop :=
  if k % 2 = 1 then i + 1 = 2 * k ∧ m = 3 ∧ q = k ∧ r + 1 = h
  else i = 2 * k ∧ m = 0 ∧ q + 1 = k ∧ r + 1 = d

/-- First cell of the `2`-run in the period word (table in §4.4), `ε = +1`. -/
def EdgeCellP (k h i m q r : Nat) : Prop :=
  if k % 2 = 1 then i + 1 = 2 * k ∧ m = 3 ∧ q = k ∧ r = 0
  else i = 2 * k ∧ m = 0 ∧ q + 1 = k ∧ r = h

end In
end WS2Full
