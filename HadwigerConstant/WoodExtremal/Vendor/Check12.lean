/-!
# The checkers for the cells of Lemma 12 (no Mathlib)

Definitions only, in core Lean (`Nat`, `Int`, `Rat`), so that the data files, which are checked by
`decide +kernel`, do not need to import Mathlib.  Soundness is proved in `Middle12.lean`.

* Logarithms are bounded in fixed point (units `2^{-P}`, `P = 200`) with the series
  `log(a/b) = 2 ∑ u^{2i+1}/(2i+1)`, `u = (a-b)/(a+b)`, rounded up or down.
* The threshold quantities `A_p` and `𝒩` are computed exactly in `Rat`.
-/

namespace KtMinor45

/-! ## Fixed-point logarithms -/

/-- The precision `P`. -/
def LP : Nat := 200

/-- `⌈2^{P+1} d^{2i+1} / ((2i+1) s^{2i+1})⌉`. -/
def lgTermUp (d s i : Nat) : Nat :=
  (2 ^ (LP + 1) * d ^ (2 * i + 1) + (2 * i + 1) * s ^ (2 * i + 1) - 1) / ((2 * i + 1) * s ^ (2 * i + 1))

/-- `⌊2^{P+1} d^{2i+1} / ((2i+1) s^{2i+1})⌋`. -/
def lgTermDn (d s i : Nat) : Nat := 2 ^ (LP + 1) * d ^ (2 * i + 1) / ((2 * i + 1) * s ^ (2 * i + 1))

/-- `⌈2^{P+1} d^{2n+1} / (s^{2n-1} (s² - d²))⌉` (the tail `2 u^{2n+1}/(1 - u²)`). -/
def lgTail (d s n : Nat) : Nat :=
  (2 ^ (LP + 1) * d ^ (2 * n + 1) + s ^ (2 * n - 1) * (s * s - d * d) - 1) /
    (s ^ (2 * n - 1) * (s * s - d * d))

/-- Upper bound loop: adds terms while they are not negligible, then the tail. -/
def lgUpLoop (d s : Nat) : Nat → Nat → Nat → Nat
  | 0, i, acc => acc + lgTail d s i
  | fuel + 1, i, acc =>
    if 2 ^ (LP + 1) * d ^ (2 * i + 1) < s ^ (2 * i + 1) then acc + lgTail d s i
    else lgUpLoop d s fuel (i + 1) (acc + lgTermUp d s i)

/-- Lower bound loop. -/
def lgDnLoop (d s : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if 2 ^ (LP + 1) * d ^ (2 * i + 1) < s ^ (2 * i + 1) then acc
    else lgDnLoop d s fuel (i + 1) (acc + lgTermDn d s i)

/-- An upper bound for `2^P log(a/b)` (for `a > b > 0`). -/
def logUp (a b : Nat) : Nat := lgUpLoop (a - b) (a + b) 400 1 (lgTermUp (a - b) (a + b) 0)

/-- A lower bound for `2^P log(a/b)` (for `a ≥ b > 0`). -/
def logDn (a b : Nat) : Nat := lgDnLoop (a - b) (a + b) 400 0 0

/-- A lower bound for `2^P log 2` (checked once). -/
def LN2LO : Nat := 1113844574712631719546256151097547306333272293549090750737769

/-! ## Threshold data (exact, in `Rat`) -/

/-- `κ_p` (`p = 1, …, P`). -/
def kap (ks : List Nat) (p : Nat) : Nat := ks.getD (p - 1) 0

/-- `b_q` (`q = 0, …, P`). -/
def bq (bs : List Rat) (q : Nat) : Rat := bs.getD q 0

/-- `M_q = κ_q + 1 + ⌊κ_q b_{q-1}⌋`. -/
def MQ (ks : List Nat) (bs : List Rat) (q : Nat) : Nat :=
  kap ks q + 1 + ((kap ks q : Rat) * bq bs (q - 1)).floor.toNat

/-- The term `q` of the first sum in `A_p`. -/
def tA1 (h : Rat) (ks : List Nat) (bs : List Rat) (p q : Nat) : Rat :=
  (1 + 1 / (kap ks q : Rat)) ^ kap ks p *
    (h * (bq bs q ^ ((kap ks q - 1) * kap ks p - 1) - bq bs (q - 1) ^ ((kap ks q - 1) * kap ks p - 1)) /
      ((((kap ks q - 1) * kap ks p : Nat) : Rat) - 1) / (MQ ks bs q : Rat))

/-- The term `q` of the second sum in `A_p`. -/
def tA2 (ks : List Nat) (bs : List Rat) (p q : Nat) : Rat :=
  ((1 + 1 / (kap ks q : Rat)) ^ kap ks p) * bq bs q ^ ((kap ks q - 1) * kap ks p)

/-- `∑_{q=1}^{n} f q`. -/
def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumTo f n + f (n + 1)

/-- `A_p`. -/
def Aval (h : Rat) (ks : List Nat) (bs : List Rat) (p : Nat) : Rat :=
  bq bs p ^ kap ks p * (sumTo (tA1 h ks bs p) p + sumTo (tA2 ks bs p) (p - 1))

/-- The pieces of `𝒩` in one phase: `x` runs from `b_{p-1}` to `b_p`, cut at multiples of
`1/κ`; each piece `(x, y)` contributes `h (1/x - 1/y) / (κ + 1 + ⌊κ x⌋)`. -/
def pieces (h : Rat) (k : Nat) (bp : Rat) : Nat → Rat → Rat → Rat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x < bp then
      let j := ((k : Rat) * x).floor.toNat
      let y := if bp < ((j + 1 : Nat) : Rat) / (k : Rat) then bp else ((j + 1 : Nat) : Rat) / (k : Rat)
      pieces h k bp fuel y (acc + h * (1 / x - 1 / y) / ((k + 1 + j : Nat) : Rat))
    else acc

/-- A lower bound for `𝒩`: the sum of the pieces over the phases `1, …, n`. -/
def Nlow (h : Rat) (ks : List Nat) (bs : List Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => Nlow h ks bs n + pieces h (kap ks (n + 1)) (bq bs (n + 1)) (kap ks (n + 1) + 3)
      (bq bs n) 0

/-- `κ` strictly increasing from `κ₁ ≥ 2`. -/
def ksOK : List Nat → Nat → Bool
  | [], _ => true
  | k :: ks, kprev => decide (kprev < k) && ksOK ks k

/-- `b` strictly increasing. -/
def bsOK : List Rat → Bool
  | a :: b :: r => decide (a < b) && bsOK (b :: r)
  | _ => true

/-- The threshold data `κ = ks`, `b = π_lo :: bmid ++ [π_hi]` for `V` and `R` satisfy
`(κ_p + 1) A_p < 1` for every `p` and `𝒩 ≥ m + 1`. -/
def thrOK (V R m : Nat) (ks : List Nat) (bmid : List Rat) : Bool :=
  let h : Rat := ((V - R - 1 : Nat) : Rat) / 2
  let bs : List Rat := (h / (V : Rat)) :: bmid ++ [h / ((V - R : Nat) : Rat)]
  decide (1 ≤ R) && decide (R + 2 ≤ V) && decide (1 ≤ ks.length) && ksOK ks 1 &&
    decide (bmid.length + 1 = ks.length) && bsOK bs &&
    (List.range ks.length).all (fun i => decide (((kap ks (i + 1) : Rat) + 1) * Aval h ks bs (i + 1) < 1)) &&
    decide (((m + 1 : Nat) : Rat) ≤ Nlow h ks bs ks.length)

end KtMinor45

namespace KtMinor45

/-! ## Cells -/

/-- The data for one value of `j`: `V_j^+`, `R̃_j`, `κ₁, …, κ_P` and `b₁, …, b_{P-1}`. -/
structure Lev where
  V : Nat
  R : Nat
  ks : List Nat
  bs : List Rat

/-- A cell: `t_a ≤ t_b`, `f`, the exponent `e` with `2^e ≤ t_a` (for `log t_a`), `R₁, …, R_ν`,
`Y₁, …, Y_{ν-1}` and the data for each `j`. -/
structure Cell where
  ta : Nat
  tb : Nat
  f : Nat
  e : Nat
  Rs : List Nat
  Ys : List Nat
  levs : List Lev

/-- `f ≤ 4.5 t_a √(log t_a)`: `4 f² ≤ 81 t_a² log t_a` with a lower bound for `log t_a`. -/
def fOK (ta f e : Nat) : Bool :=
  decide (2 ^ e ≤ ta) && decide (4 * f ^ 2 * 2 ^ LP ≤ 81 * ta ^ 2 * (e * LN2LO + logDn ta (2 ^ e)))

/-- The slope data and the levels: `W = 2^{P+1} v_{j-1}^+` (an upper bound), `pY2 = 2Y_{j-1}`,
`pYp = Y'_{j-1}`. -/
def slopeChk (f m : Nat) : List Nat → List Nat → List Lev → Nat → Nat → Nat → Bool
  | R :: Rs, Ys, L :: levs, W, pY2, pYp =>
    let Y2 := match Ys with
      | Y :: _ => 2 * Y
      | [] => 4 * f + 2
    decide (1 ≤ R) && decide (pY2 < Y2) &&
    decide (3 * (W + (2 * R + 1) * logUp Y2 pY2) ≤ 2 ^ (LP + 1) * (3 * L.V + 1)) &&
    decide ((2 * R + 1) * (2 * pYp - 1) / (4 * pYp) = L.R) && thrOK L.V L.R m L.ks L.bs &&
    (match Ys with
      | Y :: Ys' => slopeChk f m Rs Ys' levs (W + (2 * R + 1) * logUp Y2 pY2) (2 * Y) Y
      | [] => decide (Rs = []) && decide (levs = []) &&
          decide (W + (2 * R + 1) * logUp Y2 pY2 ≤ 2 ^ (LP + 1) * f))
  | _, _, _, _, _, _ => false

/-- A cell is verified. -/
def cellOK (c : Cell) : Bool :=
  decide (4 ≤ c.ta) && decide (c.ta ≤ c.tb) && decide (1 ≤ c.f) && fOK c.ta c.f c.e &&
    match c.Rs with
    | R1 :: _ => slopeChk c.f (c.tb - 3) c.Rs c.Ys c.levs ((2 * R1 + 1) * 2 ^ LP) (2 * R1 + 1) (R1 + 1)
    | [] => false

/-- Consecutive verified cells starting at `t_a = s`; returns the last `t_b`. -/
def chain : List Cell → Nat → Option Nat
  | [], _ => none
  | [c], s => if c.ta = s ∧ cellOK c = true then some c.tb else none
  | c :: cs, s => if c.ta = s ∧ cellOK c = true then chain cs (c.tb + 1) else none

end KtMinor45

namespace KtMinor45

/-- Consecutive cells starting at `t_a = s` (continuity only); returns the last `t_b`. -/
def chainT : List Cell → Nat → Option Nat
  | [], _ => none
  | [c], s => if c.ta = s ∧ c.ta ≤ c.tb then some c.tb else none
  | c :: cs, s => if c.ta = s ∧ c.ta ≤ c.tb then chainT cs (c.tb + 1) else none

end KtMinor45
