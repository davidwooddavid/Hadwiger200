import HadwigerConstant.WoodExtremal.Vendor.Threshold

/-!
# Canonical threshold data (Section 4 of the paper)

For integers `V` and `R ≥ 1` with `h = (V - R - 1)/2 ≥ 1`: `Λ_h = log(2eh)`,
`Π_k = ((k² - k - 1)/(2eh))^{1/(k² - 1)}` (written as `exp((log(k² - k - 1) - Λ_h)/(k² - 1))`),
`k_f` the least `k ≥ 2` with `Π_k > π_lo`, `k_l` the least `k ≥ 2` with `Π_k ≥ π_hi`,
`P = k_l - k_f + 1`, `κ_p = k_f + p - 1`, `b_p = Π_{κ_p}` (`1 ≤ p ≤ P - 1`), `b₀ = π_lo`, `b_P = π_hi`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset Real

noncomputable section

variable (V R : ℤ)

/-- `Λ_h = log(2eh)`. -/
def LamH : ℝ := Real.log (2 * Real.exp 1 * hT V R)

/-- `k² - k - 1` and `k² - 1` as reals. -/
def qk (k : ℕ) : ℝ := (k : ℝ) ^ 2 - k - 1
def nk (k : ℕ) : ℝ := (k : ℝ) ^ 2 - 1

/-- `Π_k = ((k² - k - 1)/(2eh))^{1/(k² - 1)}`. -/
def PiK (k : ℕ) : ℝ := Real.exp ((Real.log (qk k) - LamH V R) / nk k)

variable {V R}

lemma qk_pos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ qk k := by
  unfold qk; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma nk_pos {k : ℕ} (hk : 2 ≤ k) : 3 ≤ nk k := by
  unfold nk; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma qk_lt_succ {k : ℕ} (hk : 2 ≤ k) : qk k < qk (k + 1) := by
  unfold qk; push_cast; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma PiK_pos (k : ℕ) : 0 < PiK V R k := Real.exp_pos _

lemma log_PiK (k : ℕ) : Real.log (PiK V R k) = (Real.log (qk k) - LamH V R) / nk k := by
  unfold PiK; rw [Real.log_exp]

/-- `h Π_k^{k² - 1} = (k² - k - 1)/(2e)`. -/
lemma hT_PiK_pow (hh : 0 < hT V R) {k : ℕ} (hk : 2 ≤ k) :
    hT V R * PiK V R k ^ (k ^ 2 - 1) = qk k / (2 * Real.exp 1) := by
  have hn : ((k ^ 2 - 1 : ℕ) : ℝ) = nk k := by
    unfold nk; rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hnp := nk_pos hk
  unfold PiK
  rw [← Real.exp_nat_mul, hn, mul_div_cancel₀ _ (by linarith), Real.exp_sub,
    Real.exp_log (by linarith [qk_pos hk]), LamH, Real.exp_log (by positivity)]
  field_simp

/-- `Π_k ≤ y` iff `(k² - 1) log(1/y) + log(k² - k - 1) ≤ Λ_h` (for `π > 0`). -/
lemma PiK_le_iff {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    PiK V R k ≤ y ↔ nk k * Real.log (1 / y) + Real.log (qk k) ≤ LamH V R := by
  have hnp := nk_pos hk
  rw [← Real.log_le_log_iff (PiK_pos k) hy, log_PiK, div_le_iff₀ (by linarith), one_div,
    Real.log_inv]
  constructor <;> intro h <;> linarith

/-- `Π_k < Π_{k+1}` when `Λ_h > log((k+1)² - (k+1) - 1)`. -/
lemma PiK_lt_succ {k : ℕ} (hk : 2 ≤ k) (hΛ : Real.log (qk (k + 1)) < LamH V R) :
    PiK V R k < PiK V R (k + 1) := by
  unfold PiK
  apply Real.exp_lt_exp.mpr
  have h1 := nk_pos hk
  have h2 : nk k < nk (k + 1) := by
    unfold nk; push_cast
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hq : Real.log (qk k) < Real.log (qk (k + 1)) :=
    Real.log_lt_log (by linarith [qk_pos hk]) (qk_lt_succ hk)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have e1 : (Real.log (qk k) - LamH V R) * nk (k + 1) < (Real.log (qk k) - LamH V R) * nk k :=
    mul_lt_mul_of_neg_left h2 (by linarith)
  have e2 : (Real.log (qk k) - LamH V R) * nk k < (Real.log (qk (k + 1)) - LamH V R) * nk k :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

/-- `Π_k ≥ 1` when `log(k² - k - 1) ≥ Λ_h`. -/
lemma one_le_PiK {k : ℕ} (hk : 2 ≤ k) (h : LamH V R ≤ Real.log (qk k)) : 1 ≤ PiK V R k := by
  unfold PiK
  apply Real.one_le_exp
  exact div_nonneg (by linarith) (by linarith [nk_pos hk])

lemma exists_PiK_ge (k0 : ℕ) : ∃ k, 2 ≤ k ∧ k0 ≤ k ∧ LamH V R ≤ Real.log (qk k) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (LamH V R))
  refine ⟨n + k0 + 2, by omega, by omega, ?_⟩
  rw [← Real.exp_le_exp, Real.exp_log (by linarith [qk_pos (show 2 ≤ n + k0 + 2 by omega)])]
  unfold qk
  push_cast
  have : (0 : ℝ) ≤ k0 := by positivity
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

end

noncomputable section

variable (V R : ℤ)

open Classical in
/-- `k_f`: the least `k ≥ 2` with `Π_k > π_lo`. -/
def kfC : ℕ := if h : ∃ k, 2 ≤ k ∧ piLo V R < PiK V R k then Nat.find h else 2

open Classical in
/-- `k_l`: the least `k ≥ 2` with `Π_k ≥ π_hi`. -/
def klC : ℕ := if h : ∃ k, 2 ≤ k ∧ piHi V R ≤ PiK V R k then Nat.find h else 2

/-- `P = k_l - k_f + 1`. -/
def PC : ℕ := klC V R - kfC V R + 1

/-- `κ_p = k_f + p - 1`. -/
def κC (p : ℕ) : ℕ := kfC V R + p - 1

/-- `b₀ = π_lo`, `b_p = Π_{κ_p}` for `1 ≤ p ≤ P - 1`, `b_P = π_hi`. -/
def bC (p : ℕ) : ℝ := if p = 0 then piLo V R else if p < PC V R then PiK V R (κC V R p) else piHi V R

/-- The hypotheses on `V` and `R` used for the canonical threshold data. -/
structure CanonHyp : Prop where
  hR : 1 ≤ R
  hh : 1 ≤ hT V R
  hΛ : 80 ≤ LamH V R

variable {V R}

lemma CanonHyp.hVR (h : CanonHyp V R) : 2 ≤ V - R := by
  have := h.hh; unfold hT at this
  have : (3 : ℝ) ≤ (V : ℝ) - R := by linarith
  have : (3 : ℤ) ≤ V - R := by exact_mod_cast this
  omega

lemma CanonHyp.piLo_pos (h : CanonHyp V R) : 0 < piLo V R := by
  unfold piLo
  have hVR := h.hVR
  have hR := h.hR
  have h0 : (0 : ℤ) < V := by omega
  have : (0 : ℝ) < V := by exact_mod_cast h0
  exact div_pos (by linarith [h.hh]) this

lemma CanonHyp.piLo_lt_piHi (h : CanonHyp V R) : piLo V R < piHi V R := by
  unfold piLo piHi
  have hVR := h.hVR
  have h0 : (0 : ℤ) < V - R := by omega
  have h1 : (0 : ℝ) < (V : ℝ) - R := by
    have : ((V - R : ℤ) : ℝ) = (V : ℝ) - R := by push_cast; ring
    rw [← this]; exact_mod_cast h0
  have h2 : (R : ℝ) ≥ 1 := by exact_mod_cast h.hR
  apply div_lt_div_of_pos_left (by linarith [h.hh]) h1 (by linarith)

lemma CanonHyp.piHi_lt_half (h : CanonHyp V R) : piHi V R < 1 / 2 := KtMinor45.piHi_lt_half h.hR h.hVR

lemma kfC_spec (h : CanonHyp V R) :
    2 ≤ kfC V R ∧ piLo V R < PiK V R (kfC V R) ∧
      ∀ k, 2 ≤ k → k < kfC V R → PiK V R k ≤ piLo V R := by
  classical
  have hex : ∃ k, 2 ≤ k ∧ piLo V R < PiK V R k := by
    obtain ⟨k, hk, -, hk2⟩ := exists_PiK_ge (V := V) (R := R) 0
    exact ⟨k, hk, lt_of_lt_of_le (by linarith [h.piLo_lt_piHi, h.piHi_lt_half]) (one_le_PiK hk hk2)⟩
  have hdef : kfC V R = Nat.find hex := by unfold kfC; rw [dif_pos hex]
  rw [hdef]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hlt => ?_⟩
  have := Nat.find_min hex hlt
  push Not at this
  exact this hk

lemma klC_spec (h : CanonHyp V R) :
    2 ≤ klC V R ∧ piHi V R ≤ PiK V R (klC V R) ∧
      ∀ k, 2 ≤ k → k < klC V R → PiK V R k < piHi V R := by
  classical
  have hex : ∃ k, 2 ≤ k ∧ piHi V R ≤ PiK V R k := by
    obtain ⟨k, hk, -, hk2⟩ := exists_PiK_ge (V := V) (R := R) 0
    exact ⟨k, hk, le_trans (by linarith [h.piHi_lt_half]) (one_le_PiK hk hk2)⟩
  have hdef : klC V R = Nat.find hex := by unfold klC; rw [dif_pos hex]
  rw [hdef]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hlt => ?_⟩
  have := Nat.find_min hex hlt
  push Not at this
  exact this hk

lemma kfC_le_klC (h : CanonHyp V R) : kfC V R ≤ klC V R := by
  obtain ⟨hf2, -, hfmin⟩ := kfC_spec h
  obtain ⟨hl2, hl, -⟩ := klC_spec h
  by_contra hlt
  push Not at hlt
  have := hfmin _ hl2 hlt
  linarith [h.piLo_lt_piHi]

/-- The canonical threshold data are threshold data. -/
theorem canon_isThreshold (h : CanonHyp V R) : IsThresholdData V R (PC V R) (κC V R) (bC V R) := by
  obtain ⟨hf2, hf, hfmin⟩ := kfC_spec h
  obtain ⟨hl2, hl, hlmin⟩ := klC_spec h
  have hfl := kfC_le_klC h
  have hP : PC V R = klC V R - kfC V R + 1 := rfl
  refine ⟨by unfold PC; omega, by unfold κC; omega, ?_, by simp [bC], ?_, ?_⟩
  · intro p hp1 hp2; unfold κC; omega
  · unfold bC; rw [if_neg (by unfold PC; omega), if_neg (lt_irrefl _)]
  · intro p hp
    unfold bC
    by_cases hp0 : p = 0
    · subst hp0
      rw [if_pos rfl, if_neg (by omega)]
      by_cases h1 : 1 < PC V R
      · rw [if_pos h1]; unfold κC; simpa using hf
      · rw [if_neg h1]; exact h.piLo_lt_piHi
    · rw [if_neg hp0, if_pos hp, if_neg (by omega)]
      have hk2 : 2 ≤ κC V R p := by unfold κC; omega
      by_cases h1 : p + 1 < PC V R
      · rw [if_pos h1]
        have hκ : κC V R (p + 1) = κC V R p + 1 := by unfold κC; omega
        rw [hκ]
        apply PiK_lt_succ hk2
        -- `Π_{k+1} < π_hi < 1`, so `Λ_h > log((k+1)² - (k+1) - 1)`
        have hlt : PiK V R (κC V R p + 1) < piHi V R := hlmin _ (by omega) (by unfold κC PC at *; omega)
        have hlt1 : PiK V R (κC V R p + 1) < 1 := by linarith [h.piHi_lt_half]
        unfold PiK at hlt1
        rw [Real.exp_lt_one_iff, div_neg_iff] at hlt1
        rcases hlt1 with ⟨-, h2⟩ | ⟨h2, -⟩
        · linarith [nk_pos (show 2 ≤ κC V R p + 1 by omega)]
        · linarith
      · rw [if_neg h1]
        exact hlmin _ hk2 (by unfold κC PC at *; omega)

end

end KtMinor45
