/-!
# The checkers for the certificates of Lemma 9 (no Mathlib)

Definitions only, in core Lean, so that the data files, which are checked by `decide +kernel`, do
not need to import Mathlib.  Soundness is proved in `Runs.lean` and `Small9.lean`.
-/

namespace KtMinor45

/-! ## The checker -/

/-- The fixed-point precision: sums are bounded in units of `2^{-256}`. -/
def PB : Nat := 256

/-- `ℓ_k(π)` for `π = h₂/d`, in integer arithmetic. -/
def ellN (k h2 d : Nat) : Nat := if k = 1 then 1 else k + 1 + k * h2 / d

/-- `⌈a/b⌉`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- An upper bound for `2^{256} ∑ w_a^{k'}` over `N` positions with value `k` and cost `L`, the
first preceded by total cost `S₀` (`h₂ = V - R - 1`). -/
def BN (V h2 k kp S0 N L : Nat) : Nat :=
  if N = 0 then 0 else if k = 1 then N * 2 ^ kp * 2 ^ PB else
    ceilDiv ((k + 1) ^ kp * h2 ^ ((k - 1) * kp) *
        ((2 * (V - S0)) ^ ((k - 1) * kp - 1) - (2 * (V - S0 - N * L)) ^ ((k - 1) * kp - 1)) * 2 ^ PB)
      (2 * k ^ kp * L * ((k - 1) * kp - 1) * (2 * (V - S0)) ^ ((k - 1) * kp - 1) *
        (2 * (V - S0 - N * L)) ^ ((k - 1) * kp - 1))

/-- Checks `ℓ_k(π) ≤ L` and (2) at the last position of each run; `H k'` bounds
`2^{256} ∑ w_a^{k'}` over the earlier runs. -/
def chk (V R : Nat) : List (Nat × Nat × Nat) → Nat → (Nat → Nat) → Bool
  | [], _, _ => true
  | (k, n, L) :: rs, S0, H =>
    decide (ellN k (V - R - 1) (2 * (V - (S0 + (n - 1) * L))) ≤ L) &&
    decide ((H k + BN V (V - R - 1) k k S0 (n - 1) L) * (V - R - 1) ^ k * (k + 1) <
      (2 * (V - (S0 + (n - 1) * L))) ^ k * 2 ^ PB) &&
    chk V R rs (S0 + n * L) (fun kp => if k ≤ kp then H kp + BN V (V - R - 1) k kp S0 n L else H kp)

/-- Runs: values non-decreasing and positive, lengths and costs positive. -/
def shapeOK : List (Nat × Nat × Nat) → Nat → Bool
  | [], _ => true
  | (k, n, L) :: rs, kprev =>
    decide (kprev ≤ k) && decide (1 ≤ k) && decide (1 ≤ n) && decide (1 ≤ L) && shapeOK rs k

/-- The number of positions. -/
def lenR : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, n, _) :: rs => n + lenR rs

/-- The total charged cost. -/
def costR : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, n, L) :: rs => n * L + costR rs

/-- The values `k_i` (positions `1, 2, …`). -/
def kOf : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (k, n, _) :: rs, i => if i ≤ n then k else kOf rs (i - n)

/-- The charged costs `L_i` (positions `1, 2, …`). -/
def LOf : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (_, n, L) :: rs, i => if i ≤ n then L else LOf rs (i - n)

/-- The full check that the sequence with runs `rs` is admissible for `t` with respect to `V`
and `R`. -/
def runsOK (t V R : Nat) (rs : List (Nat × Nat × Nat)) : Bool :=
  shapeOK rs 0 && lenR rs == t - 3 && decide (costR rs ≤ R) && decide (R < V) &&
    chk V R rs 0 (fun _ => 0)


/-! ## Certificates: decoding, the tree, and the greedy density function -/

/-- The base-`2^13` digits of `x` (least significant first). -/
def digs : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, x => if x = 0 then [] else x % 8192 :: digs fuel (x / 8192)

/-- Consecutive triples. -/
def trip : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: r => (a, b, c) :: trip r
  | _ => []

/-- The certificate encoded by `x`: digits `V, D', k₁, n₁, L₁, k₂, n₂, L₂, …`; it is valid if the
runs are admissible for `t` with respect to `V` and `R = 2D' - V + 1`. -/
def certOK (t x : Nat) : Bool :=
  match digs 200 x with
  | V :: D :: r => decide (V ≤ 2 * D + 1) && runsOK t V (2 * D + 1 - V) (trip r)
  | _ => false

/-- `V` of the certificate `x`. -/
def cV (x : Nat) : Nat := x % 8192

/-- `D'` of the certificate `x`. -/
def cD (x : Nat) : Nat := x / 8192 % 8192

/-- `C(n, 2)`. -/
def ch2 (n : Nat) : Nat := n * (n - 1) / 2

/-- The `i`-th base-`2^13` digit of `T`. -/
def dig (T i : Nat) : Nat := (T >>> (13 * i)) % 8192

/-- The certificate `c` (if any) covers `(V, D)`: `V ≤ V_c` and `D ≥ D_c`, or `V ≥ V_c` and
`D ≥ D_c + (V - V_c)`. -/
def covers (c : Option Nat) (V D : Nat) : Bool :=
  match c with
  | none => false
  | some x => (decide (V ≤ cV x) && decide (cD x ≤ D)) || (decide (cV x ≤ V) && decide (cD x + (V - cV x) ≤ D))

/-- Checks, for `V = V₀, V₀ + 1, …` (`cnt` values), that `D*(V) := dig DS V` satisfies
`D*(V) ≥ V`, or is covered by the last certificate passed (`pr`) or by the next one; the
certificates `rest` are sorted by `V`. -/
def dsScan (DS : Nat) : Nat → Nat → Nat → Option Nat → List Nat → Bool
  | 0, _, _, _, _ => true
  | _, 0, _, _, _ => false
  | cnt + 1, fuel + 1, V, pr, rest =>
    match rest with
    | c :: rs =>
      if cV c ≤ V then dsScan DS (cnt + 1) fuel V (some c) rs
      else (decide (V ≤ dig DS V) || covers pr V (dig DS V) || covers (some c) V (dig DS V)) &&
        dsScan DS cnt fuel (V + 1) pr rest
    | [] => (decide (V ≤ dig DS V) || covers pr V (dig DS V)) && dsScan DS cnt fuel (V + 1) pr []

/-- Checks, for `n = n₁, n₁ + 1, …` (`cnt` values, `n₁ = t - 1`), with `p = Φ(n-1)` and
`Φ(n) = Φ(n-1) + dig DT (n - n₁)`: condition (1) for `c = f`, and that `Φ(n) > C(n, 2)` or
`D(n) ≥ D*(V(n))`. -/
def phiScan (DT DS f n1 : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | cnt + 1, n, p =>
    decide (f + 1 ≤ n → 2 * (p + dig DT (n - n1)) ≤ n * f + 1) &&
    (decide (ch2 n < p + dig DT (n - n1)) ||
      decide (dig DS (2 * (p + dig DT (n - n1)) / n) ≤ dig DT (n - n1))) &&
    phiScan DT DS f n1 cnt (n + 1) (p + dig DT (n - n1))

end KtMinor45
