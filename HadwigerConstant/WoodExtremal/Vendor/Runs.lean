import HadwigerConstant.WoodExtremal.Vendor.CertMono
import HadwigerConstant.WoodExtremal.Vendor.Integral
import HadwigerConstant.WoodExtremal.Vendor.Check9

/-!
# Checking admissibility from runs (certificates for Lemma 9)

A sequence `k₁, …, k_{t-3}` with charged costs `L₁, …, L_{t-3}` is given by its *runs*, a list of
triples `(k, n, L)`: `n ≥ 1` consecutive positions with value `k` and charged cost `L`, with `k`
non-decreasing along the list.  The checker `runsOK` uses the following facts.

* `run_fact1`: if `i` and `i + 1` are positions in the same run, the left-hand side of (2) at `i`
  is at most that at `i + 1` (as in the proof of Lemma 11).  So it suffices to check (2) at the
  last position of each run.  Similarly `ℓ_k(π_i) ≤ L` need only be checked at the last position,
  since `π_i` is non-decreasing.
* `run_integral`: the sum of `w_a^{k'}` over `N` consecutive positions of a run with value `k ≥ 2`
  and cost `L` is at most an integral with an explicit closed form (as in the proof of Lemma 11);
  for `k = 1` the sum is `2^{k'} N`.
* All sums are bounded from above in fixed point, in units of `2^{-256}`, with integer arithmetic.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

/-! ## Facts about runs -/

/-- The left-hand side of (2) at position `i`: `∑_{a=1}^{i-1} (w_a π_i)^{k_i}`. -/
noncomputable def lhs2 (V R : ℤ) (k L : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ a ∈ Ico 1 i, (w V R k L a * pi V R L i) ^ (k i)

lemma lhs2_eq (V R : ℤ) (k L : ℕ → ℕ) (i : ℕ) :
    lhs2 V R k L i = pi V R L i ^ (k i) * ∑ a ∈ Ico 1 i, w V R k L a ^ (k i) := by
  unfold lhs2; rw [mul_sum]; apply sum_congr rfl; intro a _; rw [mul_pow, mul_comm]

/-- If `i` and `i + 1` have the same value, the left-hand side of (2) at `i` is at most that at
`i + 1`. -/
theorem run_fact1 (V R : ℤ) (k L : ℕ → ℕ) (m : ℕ) (hRV : R < V) (hS : (S L (m - 1) : ℤ) ≤ R)
    (i : ℕ) (hi : i + 1 ≤ m) (hk : k i = k (i + 1)) :
    lhs2 V R k L i ≤ lhs2 V R k L (i + 1) := by
  rw [lhs2_eq, lhs2_eq, ← hk]
  have hpi := pi_mono V R L m hRV hS (show i ≤ i + 1 by omega) hi
  have hpi0 := (pi_bounds V R L m hRV hS i (by omega)).1
  have hw : ∀ a, a ≤ m → 0 ≤ w V R k L a := by
    intro a ha
    unfold w; have := (pi_bounds V R L m hRV hS a ha).1; positivity
  have hsum : ∑ a ∈ Ico 1 i, w V R k L a ^ (k i) ≤ ∑ a ∈ Ico 1 (i + 1), w V R k L a ^ (k i) := by
    apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
    intro a ha _
    rw [mem_Ico] at ha
    exact pow_nonneg (hw a (by omega)) _
  have h0 : 0 ≤ ∑ a ∈ Ico 1 i, w V R k L a ^ (k i) := by
    apply sum_nonneg; intro a ha; rw [mem_Ico] at ha
    exact pow_nonneg (hw a (by omega)) _
  exact mul_le_mul (pow_le_pow_left₀ hpi0 hpi _) hsum h0
    (pow_nonneg (pi_bounds V R L m hRV hS (i + 1) hi).1 _)

/-- `S_{s+p} = S_s + p L` when positions `s+1, …, s+p` have cost `L`. -/
lemma S_run (L : ℕ → ℕ) (s LL : ℕ) (p : ℕ) (h : ∀ q, 1 ≤ q → q ≤ p → L (s + q) = LL) :
    S L (s + p) = S L s + p * LL := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show s + (p + 1) = (s + p) + 1 by ring, S, ih (fun q h1 h2 => h q h1 (by omega)),
      show s + p + 1 = s + (p + 1) by ring, h (p + 1) (by omega) le_rfl]
    ring

/-- `w_{s+p+1}^{k'} = h(p)` for a position `s + p + 1` with value `k` and cost `L`. -/
lemma w_pow_eq_hfun' (V R : ℤ) (k L : ℕ → ℕ) (s p kk LL kp : ℕ) (hk1 : k (s + p + 1) = kk)
    (hS1 : S L (s + p) = S L s + p * LL) :
    w V R k L (s + p + 1) ^ kp =
      hfun ((1 + 1 / (kk : ℝ)) ^ kp * (((V : ℝ) - R - 1) / 2) ^ ((kk - 1) * kp))
        ((V : ℝ) - S L s) LL ((kk - 1) * kp) p := by
  unfold w pi hfun
  rw [hk1, show s + p + 1 - 1 = s + p by omega, hS1]
  have hc : ((S L s + p * LL : ℕ) : ℝ) = (S L s : ℝ) + (p : ℝ) * (LL : ℝ) := by
    push_cast; ring
  rw [hc, mul_pow, ← pow_mul, div_pow, zpow_neg, zpow_natCast, div_pow, mul_pow]
  have : (V : ℝ) - S L s - (p : ℝ) * LL = (V : ℝ) - (S L s + (p : ℝ) * LL) := by ring
  rw [this]
  ring

/-- The sum of `w_a^{k'}` over `N` positions of a run with value `k ≥ 2` and cost `L ≥ 1` is at
most `∫_0^N h`, which has the stated closed form. -/
theorem run_integral (V R : ℤ) (k L : ℕ → ℕ) (s N kk LL kp : ℕ) (hkk : 2 ≤ kk) (hkp : kk ≤ kp)
    (hLL : 1 ≤ LL) (hrun : ∀ q, 1 ≤ q → q ≤ N → k (s + q) = kk ∧ L (s + q) = LL)
    (hRV : R < V) (hSN : (S L (s + N) : ℤ) ≤ R) :
    ∑ p ∈ range N, w V R k L (s + p + 1) ^ kp ≤
      (1 + 1 / (kk : ℝ)) ^ kp * (((V : ℝ) - R - 1) / 2) ^ ((kk - 1) * kp) *
        ((((V : ℝ) - S L s) - N * LL) ^ (1 - (((kk - 1) * kp : ℕ) : ℤ)) -
          ((V : ℝ) - S L s) ^ (1 - (((kk - 1) * kp : ℕ) : ℤ))) /
        (((((kk - 1) * kp : ℕ) : ℝ) - 1) * LL) := by
  set η := (kk - 1) * kp
  set A : ℝ := (1 + 1 / (kk : ℝ)) ^ kp * (((V : ℝ) - R - 1) / 2) ^ η
  set M : ℝ := (V : ℝ) - S L s
  have hη : 2 ≤ η := by
    show 2 ≤ (kk - 1) * kp
    have : 1 ≤ kk - 1 := by omega
    nlinarith
  have hl : (0 : ℝ) < LL := by exact_mod_cast (by omega : 0 < LL)
  have hSrun := S_run L s LL N (fun q h1 h2 => (hrun q h1 h2).2)
  have hMN : 0 < M - N * LL := by
    have h1 : (S L (s + N) : ℝ) ≤ R := by exact_mod_cast hSN
    have h2 : (R : ℝ) < V := by exact_mod_cast hRV
    rw [hSrun] at h1; push_cast at h1
    simp only [M]; linarith
  have hA : 0 ≤ A := by
    have : (0 : ℝ) ≤ (V : ℝ) - R - 1 := by
      have : R + 1 ≤ V := hRV; have : ((R + 1 : ℤ) : ℝ) ≤ V := by exact_mod_cast this
      push_cast at this; linarith
    positivity
  have heq : ∀ p ∈ range N, w V R k L (s + p + 1) ^ kp = hfun A M LL η p := by
    intro p hp
    rw [mem_range] at hp
    exact w_pow_eq_hfun' V R k L s p kk LL kp
      (by have := (hrun (p + 1) (by omega) (by omega)).1; rwa [← add_assoc] at this)
      (S_run L s LL p (fun q h1 h2 => (hrun q h1 (by omega)).2))
  rw [sum_congr rfl heq]
  refine le_trans (sum_le_integral hA hl hMN) (le_of_eq ?_)
  exact integral_hfun hl hη hMN

/-! ## Soundness -/

lemma ceilDiv_mul_ge (a b : ℕ) (hb : 1 ≤ b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) (by omega : 0 < b)
  rw [mul_comm]
  omega

lemma ceilDiv_ge (a b : ℕ) (hb : 1 ≤ b) : (a : ℝ) / b ≤ ceilDiv a b := by
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < b))]
  exact_mod_cast ceilDiv_mul_ge a b hb

/-- `ℓ_k(π_i)` computed exactly. -/
lemma ellR_eq_ellN (V R : ℕ) (L : ℕ → ℕ) (k i : ℕ) (hRV : R < V) (hS : S L (i - 1) ≤ R) :
    ellR k (pi (V : ℤ) (R : ℤ) L i) = (ellN k (V - R - 1) (2 * (V - S L (i - 1))) : ℤ) := by
  unfold ellR ellN pi
  split_ifs with hk
  · simp
  · have hd : 0 < 2 * (V - S L (i - 1)) := by omega
    have heq : (k : ℝ) * (((V : ℤ) : ℝ) - ((R : ℤ) : ℝ) - 1) / (2 * (((V : ℤ) : ℝ) - S L (i - 1))) =
        ((k * (V - R - 1) : ℕ) : ℝ) / ((2 * (V - S L (i - 1)) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ V - R), Nat.cast_sub hRV.le,
        Nat.cast_sub (by omega : S L (i - 1) ≤ V)]
      ring
    rw [← mul_div_assoc, heq, Int.floor_div_natCast, Int.floor_natCast]
    push_cast
    ring

/-- Soundness of `BN`. -/
lemma BN_sound (V R : ℕ) (k L : ℕ → ℕ) (s N kk LL kp : ℕ) (hkk : 1 ≤ kk) (hkp : kk ≤ kp)
    (hLL : 1 ≤ LL) (hrun : ∀ q, 1 ≤ q → q ≤ N → k (s + q) = kk ∧ L (s + q) = LL)
    (hRV : R < V) (hSN : S L (s + N) ≤ R) :
    ∑ p ∈ range N, w (V : ℤ) (R : ℤ) k L (s + p + 1) ^ kp ≤
      (BN V (V - R - 1) kk kp (S L s) N LL : ℝ) / 2 ^ PB := by
  have hP : (0 : ℝ) < 2 ^ PB := by positivity
  unfold BN
  by_cases hN : N = 0
  · subst hN; simp
  rw [if_neg hN]
  by_cases hk1 : kk = 1
  · -- `k = 1`: `w_a = 2`
    subst hk1
    rw [if_pos rfl]
    have : ∀ p ∈ range N, w (V : ℤ) (R : ℤ) k L (s + p + 1) ^ kp = 2 ^ kp := by
      intro p hp
      rw [mem_range] at hp
      have h1 := (hrun (p + 1) (by omega) (by omega)).1
      rw [show s + (p + 1) = s + p + 1 by ring] at h1
      unfold w
      rw [h1]
      norm_num
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, le_div_iff₀ hP]
    push_cast
    exact le_rfl
  · rw [if_neg hk1]
    have hint := run_integral (V : ℤ) (R : ℤ) k L s N kk LL kp (by omega) hkp hLL hrun
      (by exact_mod_cast hRV) (by exact_mod_cast hSN)
    simp only [Int.cast_natCast] at hint
    refine le_trans hint ?_
    set e := (kk - 1) * kp - 1 with he
    have hη : 2 ≤ (kk - 1) * kp := by
      have : 1 ≤ kk - 1 := by omega
      have : 2 ≤ kp := by omega
      nlinarith
    have hηe : (kk - 1) * kp = e + 1 := by omega
    set S0 := S L s with hS0
    have hSrun := S_run L s LL N (fun q h1 h2 => (hrun q h1 h2).2)
    have hS0N : S0 + N * LL ≤ R := by rw [← hSrun]; exact hSN
    set d0 : ℕ := 2 * (V - S0) with hd0
    set d1 : ℕ := 2 * (V - S0 - N * LL) with hd1
    have hd1pos : 1 ≤ d1 := by omega
    have hd10 : d1 ≤ d0 := by omega
    have hd0R : (d0 : ℝ) = 2 * ((V : ℝ) - S0) := by
      rw [hd0]; push_cast [Nat.cast_sub (by omega : S0 ≤ V)]; ring
    have hd1R : (d1 : ℝ) = 2 * ((V : ℝ) - S0 - N * LL) := by
      rw [hd1]; push_cast [Nat.cast_sub (by omega : S0 ≤ V), Nat.cast_sub (by omega : N * LL ≤ V - S0)]
      ring
    have hh2R : ((V - R - 1 : ℕ) : ℝ) = (V : ℝ) - R - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ V - R), Nat.cast_sub hRV.le]; ring
    have hden : 1 ≤ 2 * kk ^ kp * LL * e * d0 ^ e * d1 ^ e := by
      have h1 : 1 ≤ kk ^ kp := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ e := by omega
      have h3 : 1 ≤ d0 ^ e := Nat.one_le_pow _ _ (by omega)
      have h4 : 1 ≤ d1 ^ e := Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (by norm_num : 1 ≤ 2) h1) hLL) h2) h3) h4
      simpa using this
    have hcd := ceilDiv_ge ((kk + 1) ^ kp * (V - R - 1) ^ ((kk - 1) * kp) * (d0 ^ e - d1 ^ e) * 2 ^ PB)
      (2 * kk ^ kp * LL * e * d0 ^ e * d1 ^ e) hden
    rw [le_div_iff₀ hP]
    refine le_trans (le_of_eq ?_) hcd
    -- the closed form equals `num / den / 2^256`
    have hsub : ((d0 ^ e - d1 ^ e : ℕ) : ℝ) = (d0 : ℝ) ^ e - (d1 : ℝ) ^ e := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hd10 e)]; push_cast; ring
    have hM : (V : ℝ) - S0 = d0 / 2 := by rw [hd0R]; ring
    have hMN : (V : ℝ) - S0 - N * LL = d1 / 2 := by rw [hd1R]; ring
    have hz : ∀ x : ℝ, x ^ (1 - (((kk - 1) * kp : ℕ) : ℤ)) = 1 / x ^ e := by
      intro x
      rw [one_div, ← zpow_natCast, ← zpow_neg, hηe]
      congr 1; push_cast; ring
    rw [hz, hz, hMN, hM, hηe]
    have hd0p : (0 : ℝ) < d0 := by exact_mod_cast (show 0 < d0 by omega)
    have hd1p : (0 : ℝ) < d1 := by exact_mod_cast (show 0 < d1 by omega)
    have hkR : (0 : ℝ) < kk := by exact_mod_cast (show 0 < kk by omega)
    have hLR : (0 : ℝ) < LL := by exact_mod_cast (show 0 < LL by omega)
    have heR : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hcast : (((e + 1 : ℕ) : ℝ) - 1) = (e : ℝ) := by push_cast; ring
    rw [hcast]
    push_cast
    rw [hsub, hh2R]
    have hk1R : (1 : ℝ) + 1 / kk = (kk + 1) / kk := by field_simp
    rw [hk1R, div_pow, div_pow, div_pow, div_pow, pow_succ (2 : ℝ) e]
    field_simp

/-- Positions `s + 1, s + 2, …` of `kf` and `Lf` follow the runs `rs`. -/
def Follows (kf Lf : ℕ → ℕ) (s : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i, 1 ≤ i → i ≤ lenR rs → kf (s + i) = kOf rs i ∧ Lf (s + i) = LOf rs i

lemma follows_tail {kf Lf : ℕ → ℕ} {s k n LL : ℕ} {rs : List (ℕ × ℕ × ℕ)}
    (h : Follows kf Lf s ((k, n, LL) :: rs)) : Follows kf Lf (s + n) rs := by
  intro i hi hil
  have := h (n + i) (by omega) (by simp only [lenR]; omega)
  rw [show s + n + i = s + (n + i) by ring]
  simp only [kOf, LOf] at this
  rw [if_neg (by omega), if_neg (by omega), show n + i - n = i by omega] at this
  exact this

lemma follows_head {kf Lf : ℕ → ℕ} {s k n LL : ℕ} {rs : List (ℕ × ℕ × ℕ)}
    (h : Follows kf Lf s ((k, n, LL) :: rs)) : ∀ q, 1 ≤ q → q ≤ n → kf (s + q) = k ∧ Lf (s + q) = LL := by
  intro q hq1 hq2
  have := h q hq1 (by simp only [lenR]; omega)
  simp only [kOf, LOf, if_pos hq2] at this
  exact this

lemma S_follows : ∀ (rs : List (ℕ × ℕ × ℕ)) (kf Lf : ℕ → ℕ) (s : ℕ), Follows kf Lf s rs →
    S Lf (s + lenR rs) = S Lf s + costR rs
  | [], kf, Lf, s, _ => by simp [lenR, costR]
  | (k, n, LL) :: rs, kf, Lf, s, h => by
    simp only [lenR, costR]
    have h2 := S_follows rs kf Lf (s + n) (follows_tail h)
    rw [S_run Lf s LL n (fun q h1 h2 => (follows_head h q h1 h2).2)] at h2
    rw [show s + (n + lenR rs) = s + n + lenR rs by ring, h2]
    ring

/-- Soundness of `chk`, by induction on the remaining runs. -/
lemma chk_sound (V R : ℕ) (hRV : R < V) (kf Lf : ℕ → ℕ) (mtot : ℕ) (hcost : S Lf mtot ≤ R) :
    ∀ (rs : List (ℕ × ℕ × ℕ)) (s : ℕ) (H : ℕ → ℕ) (kprev : ℕ),
    Follows kf Lf s rs → s + lenR rs ≤ mtot → shapeOK rs kprev = true →
    (∀ kp, kprev ≤ kp →
      ∑ a ∈ Ico 1 (s + 1), w (V : ℤ) (R : ℤ) kf Lf a ^ kp ≤ (H kp : ℝ) / 2 ^ PB) →
    chk V R rs (S Lf s) H = true →
    ∀ i, s < i → i ≤ s + lenR rs →
      lhs2 (V : ℤ) (R : ℤ) kf Lf i < 1 / ((kf i : ℝ) + 1) ∧
      ellR (kf i) (pi (V : ℤ) (R : ℤ) Lf i) ≤ Lf i
  | [], s, H, kprev, _, _, _, _, _, i, h1, h2 => by simp [lenR] at h2; omega
  | (k, n, LL) :: rs, s, H, kprev, hF, hlen, hshape, hH, hchk, i, hi1, hi2 => by
    simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at hshape
    obtain ⟨⟨⟨⟨hkp, hk1⟩, hn⟩, hLL⟩, hshape'⟩ := hshape
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hell, hcheck⟩, hrest⟩ := hchk
    simp only [lenR] at hlen hi2
    have hP : (0 : ℝ) < 2 ^ PB := by positivity
    have hS' : (S Lf (mtot + 1 - 1) : ℤ) ≤ R := by
      rw [show mtot + 1 - 1 = mtot by omega]; exact_mod_cast hcost
    have hRV' : (R : ℤ) < V := by exact_mod_cast hRV
    have hrun := follows_head hF
    have hSmono : ∀ j, j ≤ mtot → S Lf j ≤ R := fun j hj => le_trans (S_mono Lf hj) hcost
    have hSl : S Lf (s + n - 1) = S Lf s + (n - 1) * LL := by
      rw [show s + n - 1 = s + (n - 1) by omega]
      exact S_run Lf s LL (n - 1) (fun q h1 h2 => (hrun q h1 (by omega)).2)
    by_cases hin : i ≤ s + n
    · -- position `i` is in the current run: compare with its last position `s + n`
      have hkI : kf i = k := by
        have := (hrun (i - s) (by omega) (by omega)).1; rwa [show s + (i - s) = i by omega] at this
      have hLI : Lf i = LL := by
        have := (hrun (i - s) (by omega) (by omega)).2; rwa [show s + (i - s) = i by omega] at this
      have hkL : kf (s + n) = k := (hrun n hn le_rfl).1
      constructor
      · have hfact : ∀ d p, p + d = n → 1 ≤ p → lhs2 (V : ℤ) (R : ℤ) kf Lf (s + p) ≤
            lhs2 (V : ℤ) (R : ℤ) kf Lf (s + n) := by
          intro d
          induction d with
          | zero => intro p hp _; rw [show p = n by omega]
          | succ d ih =>
            intro p hp hp1
            have h1 := run_fact1 (V : ℤ) (R : ℤ) kf Lf (mtot + 1) hRV' hS' (s + p) (by omega)
              (by rw [(hrun p hp1 (by omega)).1, show s + p + 1 = s + (p + 1) by ring,
                (hrun (p + 1) (by omega) (by omega)).1])
            rw [show s + p + 1 = s + (p + 1) by ring] at h1
            exact le_trans h1 (ih (p + 1) (by omega) (by omega))
        have hle : lhs2 (V : ℤ) (R : ℤ) kf Lf i ≤ lhs2 (V : ℤ) (R : ℤ) kf Lf (s + n) := by
          have := hfact (n - (i - s)) (i - s) (by omega) (by omega)
          rwa [show s + (i - s) = i by omega] at this
        -- (2) at the last position `s + n` of the run
        have hsplit : ∑ a ∈ Ico 1 (s + n), w (V : ℤ) (R : ℤ) kf Lf a ^ k =
            ∑ a ∈ Ico 1 (s + 1), w (V : ℤ) (R : ℤ) kf Lf a ^ k +
              ∑ p ∈ range (n - 1), w (V : ℤ) (R : ℤ) kf Lf (s + p + 1) ^ k := by
          rw [← sum_Ico_consecutive _ (show 1 ≤ s + 1 by omega) (show s + 1 ≤ s + n by omega)]
          congr 1
          rw [sum_Ico_eq_sum_range, show s + n - (s + 1) = n - 1 by omega]
          apply sum_congr rfl; intro p _; congr 2; ring
        have hH' := hH k hkp
        have hBN := BN_sound V R kf Lf s (n - 1) k LL k hk1 le_rfl hLL
          (fun q hq1 hq2 => hrun q hq1 (by omega)) hRV (hSmono _ (by omega))
        have hd : 0 < 2 * (V - (S Lf s + (n - 1) * LL)) := by
          have := hSmono (s + n - 1) (by omega); omega
        have hpi : pi (V : ℤ) (R : ℤ) Lf (s + n) =
            ((V - R - 1 : ℕ) : ℝ) / ((2 * (V - (S Lf s + (n - 1) * LL)) : ℕ) : ℝ) := by
          unfold pi
          rw [hSl]
          have := hSmono (s + n - 1) (by omega)
          rw [hSl] at this
          push_cast [Nat.cast_sub (by omega : 1 ≤ V - R), Nat.cast_sub hRV.le,
            Nat.cast_sub (by omega : S Lf s + (n - 1) * LL ≤ V)]
          ring
        have hcheck' : (((H k + BN V (V - R - 1) k k (S Lf s) (n - 1) LL) *
            (V - R - 1) ^ k * (k + 1) : ℕ) : ℝ) <
            (((2 * (V - (S Lf s + (n - 1) * LL))) ^ k * 2 ^ PB : ℕ) : ℝ) := by
          exact_mod_cast hcheck
        set dd : ℕ := 2 * (V - (S Lf s + (n - 1) * LL))
        set hh : ℕ := V - R - 1
        have hddR : (0 : ℝ) < dd := by exact_mod_cast hd
        have hlast : lhs2 (V : ℤ) (R : ℤ) kf Lf (s + n) < 1 / ((k : ℝ) + 1) := by
          rw [lhs2_eq, hkL, hsplit, hpi]
          have hsum_le : ∑ a ∈ Ico 1 (s + 1), w (V : ℤ) (R : ℤ) kf Lf a ^ k +
              ∑ p ∈ range (n - 1), w (V : ℤ) (R : ℤ) kf Lf (s + p + 1) ^ k ≤
              ((H k : ℝ) + BN V hh k k (S Lf s) (n - 1) LL) / 2 ^ PB := by
            rw [add_div]; exact add_le_add hH' hBN
          calc ((hh : ℝ) / dd) ^ k * (∑ a ∈ Ico 1 (s + 1), w (V : ℤ) (R : ℤ) kf Lf a ^ k +
                ∑ p ∈ range (n - 1), w (V : ℤ) (R : ℤ) kf Lf (s + p + 1) ^ k)
              ≤ ((hh : ℝ) / dd) ^ k * (((H k : ℝ) + BN V hh k k (S Lf s) (n - 1) LL) / 2 ^ PB) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ < 1 / ((k : ℝ) + 1) := by
                rw [div_pow, lt_div_iff₀ (by positivity)]
                push_cast at hcheck'
                rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                nlinarith
        rw [hkI]
        exact lt_of_le_of_lt hle hlast
      · -- `ℓ_k(π_i) ≤ ℓ_k(π_{s+n}) ≤ L`
        have hSi : S Lf (s + n - 1) ≤ R := hSmono _ (by omega)
        have hmono := ellR_mono k (pi_mono (V : ℤ) (R : ℤ) Lf (mtot + 1) hRV' hS'
          (show i ≤ s + n by omega) (by omega))
        rw [hkI, hLI]
        refine le_trans hmono ?_
        rw [ellR_eq_ellN V R Lf k (s + n) hRV hSi, hSl]
        exact_mod_cast hell
    · -- later runs
      have hF' := follows_tail hF
      have hS0 : S Lf (s + n) = S Lf s + n * LL :=
        S_run Lf s LL n (fun q h1 h2 => (hrun q h1 h2).2)
      refine chk_sound V R hRV kf Lf mtot hcost rs (s + n) _ k hF' (by omega) hshape' ?_
        (by rw [hS0]; exact hrest) i (by omega) (by omega)
      -- the new bounds `H'`
      intro kp hkp'
      simp only [if_pos hkp']
      have hsplit2 : ∑ a ∈ Ico 1 (s + n + 1), w (V : ℤ) (R : ℤ) kf Lf a ^ kp =
          ∑ a ∈ Ico 1 (s + 1), w (V : ℤ) (R : ℤ) kf Lf a ^ kp +
            ∑ p ∈ range n, w (V : ℤ) (R : ℤ) kf Lf (s + p + 1) ^ kp := by
        rw [← sum_Ico_consecutive _ (show 1 ≤ s + 1 by omega) (show s + 1 ≤ s + n + 1 by omega)]
        congr 1
        rw [sum_Ico_eq_sum_range, show s + n + 1 - (s + 1) = n by omega]
        apply sum_congr rfl; intro p _; congr 2; ring
      rw [hsplit2]
      push_cast
      rw [add_div]
      exact add_le_add (hH kp (le_trans hkp hkp'))
        (BN_sound V R kf Lf s n k LL kp hk1 hkp' hLL hrun hRV (hSmono _ (by omega)))

lemma kOf_pos : ∀ (rs : List (ℕ × ℕ × ℕ)) (kprev : ℕ), shapeOK rs kprev = true → ∀ i, 1 ≤ kOf rs i
  | [], _, _, _ => by simp [kOf]
  | (k, n, LL) :: rs, kprev, h, i => by
    simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [kOf]
    split_ifs
    · exact h.1.1.1.2
    · exact kOf_pos rs k h.2 _

lemma LOf_pos : ∀ (rs : List (ℕ × ℕ × ℕ)) (kprev : ℕ), shapeOK rs kprev = true → ∀ i, 1 ≤ LOf rs i
  | [], _, _, _ => by simp [LOf]
  | (k, n, LL) :: rs, kprev, h, i => by
    simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [LOf]
    split_ifs
    · exact h.1.2
    · exact LOf_pos rs k h.2 _

/-- **Soundness of the checker**: if `runsOK t V R rs`, the sequence with runs `rs` is admissible
for `t` with respect to `V` and `R`. -/
theorem runsOK_sound (t V R : ℕ) (ht : 4 ≤ t) (rs : List (ℕ × ℕ × ℕ))
    (h : runsOK t V R rs = true) : Admissible t (V : ℤ) (R : ℤ) (kOf rs) (LOf rs) := by
  simp only [runsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hlen⟩, hcostL⟩, hRV⟩, hchk⟩ := h
  have hF : Follows (kOf rs) (LOf rs) 0 rs := fun i _ _ => by rw [zero_add]; exact ⟨rfl, rfl⟩
  have hS := S_follows rs (kOf rs) (LOf rs) 0 hF
  simp only [zero_add] at hS
  have hS0 : S (LOf rs) 0 = 0 := rfl
  rw [hS0, zero_add] at hS
  have hcost : S (LOf rs) (t - 3) ≤ R := by rw [← hlen, hS]; exact hcostL
  have hall := chk_sound V R hRV (kOf rs) (LOf rs) (t - 3) hcost rs 0 (fun _ => 0) 0 hF
    (by omega) hshape (fun kp _ => by simp) (by rw [hS0]; exact hchk)
  refine ⟨fun i _ _ => kOf_pos rs 0 hshape i, fun i _ _ => LOf_pos rs 0 hshape i,
    by exact_mod_cast hcost, by exact_mod_cast hRV, ?_, ?_⟩
  · intro i hi1 hi2
    exact (hall i (by omega) (by omega)).2
  · intro i hi1 hi2
    exact (hall i (by omega) (by omega)).1

end KtMinor45
