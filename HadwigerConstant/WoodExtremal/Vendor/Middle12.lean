import HadwigerConstant.WoodExtremal.Vendor.Check12
import HadwigerConstant.WoodExtremal.Vendor.Threshold
import HadwigerConstant.WoodExtremal.Vendor.LogBounds
import HadwigerConstant.WoodExtremal.Vendor.Runs
import HadwigerConstant.WoodExtremal.Vendor.Thr12

/-!
# Lemma 12: soundness of the cell checks

The kernel checks `cellOK` for the 728 cells of `tail_cells_45.txt` (files `Data12/*.lean`).
Here: soundness of the fixed-point logarithms, of the threshold check `thrOK` (it gives the
hypotheses of Lemma 11), and of the slope check `slopeChk` (it gives the hypotheses of Lemma 10
with `V_j ≤ V_j^+`), and the proof of Lemma 12.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

/-! ## Fixed-point logarithms -/

section Logs

/-- The real terms: `2^{P+1} u^{2i+1}/(2i+1)` with `u = d/s`. -/
lemma lgTerm_real (d s i : ℕ) (hs : 0 < s) :
    (2 : ℝ) ^ (LP + 1) * (((d : ℝ) / s) ^ (2 * i + 1) / (2 * i + 1)) =
      ((2 ^ (LP + 1) * d ^ (2 * i + 1) : ℕ) : ℝ) / (((2 * i + 1) * s ^ (2 * i + 1) : ℕ) : ℝ) := by
  push_cast
  rw [div_pow]
  field_simp

lemma lgTermUp_ge (d s i : ℕ) (hs : 0 < s) :
    (2 : ℝ) ^ (LP + 1) * (((d : ℝ) / s) ^ (2 * i + 1) / (2 * i + 1)) ≤ lgTermUp d s i := by
  rw [lgTerm_real d s i hs]
  have hden : 1 ≤ (2 * i + 1) * s ^ (2 * i + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have := ceilDiv_ge (2 ^ (LP + 1) * d ^ (2 * i + 1)) ((2 * i + 1) * s ^ (2 * i + 1)) hden
  unfold ceilDiv at this
  exact this

lemma lgTermDn_le (d s i : ℕ) (hs : 0 < s) :
    (lgTermDn d s i : ℝ) ≤ (2 : ℝ) ^ (LP + 1) * (((d : ℝ) / s) ^ (2 * i + 1) / (2 * i + 1)) := by
  rw [lgTerm_real d s i hs]
  unfold lgTermDn
  exact Nat.cast_div_le

lemma lgTail_ge (d s n : ℕ) (hds : d < s) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (LP + 1) * (((d : ℝ) / s) ^ (2 * n + 1) / (1 - ((d : ℝ) / s) ^ 2)) ≤ lgTail d s n := by
  have hs : 0 < s := by omega
  have hsd : d * d < s * s := Nat.mul_self_lt_mul_self hds
  have hden : 1 ≤ s ^ (2 * n - 1) * (s * s - d * d) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
  have h := ceilDiv_ge (2 ^ (LP + 1) * d ^ (2 * n + 1)) (s ^ (2 * n - 1) * (s * s - d * d)) hden
  unfold ceilDiv at h
  unfold lgTail
  refine le_trans (le_of_eq ?_) h
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsub : ((s * s - d * d : ℕ) : ℝ) = (s : ℝ) * s - d * d := by
    rw [Nat.cast_sub hsd.le]; push_cast; ring
  push_cast
  rw [hsub]
  have hsd' : (d : ℝ) * d < s * s := by exact_mod_cast hsd
  have h1 : (1 : ℝ) - ((d : ℝ) / s) ^ 2 = ((s : ℝ) * s - d * d) / (s * s) := by field_simp
  rw [h1, div_pow]
  have hpow : (s : ℝ) ^ (2 * n + 1) = s ^ (2 * n - 1) * (s * s) := by
    rw [← pow_two, ← pow_add]; congr 1; omega
  rw [hpow]
  have : (0 : ℝ) < (s : ℝ) * s - d * d := by linarith
  field_simp

lemma lgUpLoop_eq (d s : ℕ) : ∀ fuel i acc, ∃ n, i ≤ n ∧
    lgUpLoop d s fuel i acc = acc + ∑ j ∈ Ico i n, lgTermUp d s j + lgTail d s n := by
  intro fuel
  induction fuel with
  | zero => intro i acc; exact ⟨i, le_rfl, by simp [lgUpLoop]⟩
  | succ fuel ih =>
    intro i acc
    simp only [lgUpLoop]
    split_ifs
    · exact ⟨i, le_rfl, by simp⟩
    · obtain ⟨n, hn, heq⟩ := ih (i + 1) (acc + lgTermUp d s i)
      refine ⟨n, by omega, ?_⟩
      rw [heq, sum_eq_sum_Ico_succ_bot (a := i) (b := n) (by omega)]
      ring

lemma lgDnLoop_eq (d s : ℕ) : ∀ fuel i acc, ∃ n, i ≤ n ∧
    lgDnLoop d s fuel i acc = acc + ∑ j ∈ Ico i n, lgTermDn d s j := by
  intro fuel
  induction fuel with
  | zero => intro i acc; exact ⟨i, le_rfl, by simp [lgDnLoop]⟩
  | succ fuel ih =>
    intro i acc
    simp only [lgDnLoop]
    split_ifs
    · exact ⟨i, le_rfl, by simp⟩
    · obtain ⟨n, hn, heq⟩ := ih (i + 1) (acc + lgTermDn d s i)
      refine ⟨n, by omega, ?_⟩
      rw [heq, sum_eq_sum_Ico_succ_bot (a := i) (b := n) (by omega)]
      ring

/-- `log(a/b) ≤ logUp a b / 2^P` for `0 < b < a`. -/
theorem logUp_sound (a b : ℕ) (hb : 0 < b) (hab : b < a) :
    Real.log ((a : ℝ) / b) ≤ (logUp a b : ℝ) / 2 ^ LP := by
  have hz : (1 : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ (by exact_mod_cast hb), one_mul]; exact_mod_cast hab.le
  obtain ⟨n, hn, heq⟩ := lgUpLoop_eq (a - b) (a + b) 400 1 (lgTermUp (a - b) (a + b) 0)
  unfold logUp
  rw [heq]
  have hu : ((a : ℝ) / b - 1) / ((a : ℝ) / b + 1) = ((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hab.le]
    field_simp
  obtain ⟨-, h2⟩ := log_bounds_of_one_le _ hz n
  rw [hu] at h2
  rw [le_div_iff₀ (by positivity)]
  have hs : 0 < a + b := by omega
  -- termwise
  have hsum : (2 : ℝ) ^ LP * (2 * ∑ i ∈ range n, (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ (2 * i + 1) /
      (2 * i + 1)) ≤ ∑ i ∈ range n, (lgTermUp (a - b) (a + b) i : ℝ) := by
    rw [← mul_assoc, show (2 : ℝ) ^ LP * 2 = 2 ^ (LP + 1) by ring, mul_sum]
    exact sum_le_sum (fun i _ => lgTermUp_ge _ _ i hs)
  have htail := lgTail_ge (a - b) (a + b) n (by omega) (by omega)
  have hsplit : (lgTermUp (a - b) (a + b) 0 : ℝ) + ∑ j ∈ Ico 1 n, (lgTermUp (a - b) (a + b) j : ℝ) =
      ∑ i ∈ range n, (lgTermUp (a - b) (a + b) i : ℝ) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (a := 0) (b := n) (by omega)]
  push_cast
  rw [hsplit]
  calc Real.log ((a : ℝ) / b) * 2 ^ LP
      ≤ 2 ^ LP * (2 * (∑ i ∈ range n, (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ (2 * i + 1) / (2 * i + 1) +
          (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ (2 * n + 1) /
            (1 - (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ 2))) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by
        rw [mul_add]
        have e1 : (2 : ℝ) ^ LP * (2 * ((((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ (2 * n + 1) /
            (1 - (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ 2))) = 2 ^ (LP + 1) *
            ((((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ (2 * n + 1) /
            (1 - (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ 2)) := by rw [pow_succ]; ring
        linarith

/-- `logDn a b / 2^P ≤ log(a/b)` for `0 < b ≤ a`. -/
theorem logDn_sound (a b : ℕ) (hb : 0 < b) (hab : b ≤ a) :
    (logDn a b : ℝ) / 2 ^ LP ≤ Real.log ((a : ℝ) / b) := by
  have hz : (1 : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ (by exact_mod_cast hb), one_mul]; exact_mod_cast hab
  obtain ⟨n, hn, heq⟩ := lgDnLoop_eq (a - b) (a + b) 400 0 0
  unfold logDn
  rw [heq]
  have hu : ((a : ℝ) / b - 1) / ((a : ℝ) / b + 1) = ((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hab]
    field_simp
  obtain ⟨h1, -⟩ := log_bounds_of_one_le _ hz n
  rw [hu] at h1
  rw [div_le_iff₀ (by positivity)]
  have hs : 0 < a + b := by omega
  have hsum : ∑ i ∈ range n, (lgTermDn (a - b) (a + b) i : ℝ) ≤ (2 : ℝ) ^ LP *
      (2 * ∑ i ∈ range n, (((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)) ^ (2 * i + 1) / (2 * i + 1)) := by
    rw [← mul_assoc, show (2 : ℝ) ^ LP * 2 = 2 ^ (LP + 1) by ring, mul_sum]
    exact sum_le_sum (fun i _ => lgTermDn_le _ _ i hs)
  rw [zero_add, ← range_eq_Ico]
  push_cast
  calc ∑ i ∈ range n, (lgTermDn (a - b) (a + b) i : ℝ) ≤ _ := hsum
    _ ≤ 2 ^ LP * Real.log ((a : ℝ) / b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.log ((a : ℝ) / b) * 2 ^ LP := by ring

theorem LN2LO_eq : LN2LO = logDn 2 1 := by decide +kernel

theorem LN2LO_sound : (LN2LO : ℝ) / 2 ^ LP ≤ Real.log 2 := by
  rw [LN2LO_eq]
  have := logDn_sound 2 1 (by norm_num) (by norm_num)
  simpa using this

/-- Soundness of `fOK`: `f ≤ 4.5 t_a √(log t_a)`. -/
theorem fOK_sound (ta f e : ℕ) (h : fOK ta f e = true) :
    (f : ℝ) ≤ 4.5 * ta * √(Real.log ta) := by
  unfold fOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hf⟩ := h
  have hta : 1 ≤ ta := le_trans (Nat.one_le_two_pow) he
  have hlog : ((e * LN2LO + logDn ta (2 ^ e) : ℕ) : ℝ) / 2 ^ LP ≤ Real.log ta := by
    have h1 := logDn_sound ta (2 ^ e) (by positivity) he
    have h2 := LN2LO_sound
    have hsplit : Real.log ta = e * Real.log 2 + Real.log ((ta : ℝ) / ((2 ^ e : ℕ) : ℝ)) := by
      push_cast
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
      ring
    rw [hsplit]
    push_cast
    have h3 : (e : ℝ) * ((LN2LO : ℝ) / 2 ^ LP) ≤ e * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    push_cast at h1
    rw [add_div, mul_div_assoc]
    linarith
  have hlog0 : 0 ≤ Real.log ta := Real.log_nonneg (by exact_mod_cast hta)
  have hf' : ((4 * f ^ 2 * 2 ^ LP : ℕ) : ℝ) ≤ ((81 * ta ^ 2 * (e * LN2LO + logDn ta (2 ^ e)) : ℕ) : ℝ) := by
    exact_mod_cast hf
  have h2 : (2 * (f : ℝ)) ^ 2 ≤ (9 * ta * √(Real.log ta)) ^ 2 := by
    rw [mul_pow (9 * (ta : ℝ)), Real.sq_sqrt hlog0]
    have hP : (0 : ℝ) < 2 ^ LP := by positivity
    rw [div_le_iff₀ hP] at hlog
    have : (4 * (f : ℝ) ^ 2) * 2 ^ LP ≤ 81 * (ta : ℝ) ^ 2 * (Real.log ta * 2 ^ LP) := by
      push_cast at hf' hlog
      have h81 : (0 : ℝ) ≤ 81 * (ta : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hlog h81
      linarith
    have : 4 * (f : ℝ) ^ 2 ≤ 81 * (ta : ℝ) ^ 2 * Real.log ta := by nlinarith
    nlinarith
  have h3 : 2 * (f : ℝ) ≤ 9 * ta * √(Real.log ta) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h2
  linarith

end Logs

end KtMinor45

namespace KtMinor45

open Finset

/-! ## The slope check -/

section SlopeSound

/-- The default level (never used for `1 ≤ j ≤ ν`). -/
def levDefault : Lev := ⟨0, 0, [], []⟩

variable (f m : ℕ) (Rs Ys : List ℕ) (levs : List Lev)

/-- `R_j` from the list. -/
def Rf (j : ℕ) : ℕ := Rs.getD (j - 1) 0
/-- `Y_j` from the list. -/
def Yf (j : ℕ) : ℤ := (Ys.getD (j - 1) 0 : ℕ)
/-- The level `j`. -/
def Lf (j : ℕ) : Lev := levs.getD (j - 1) levDefault

/-- The conclusion for one `j`. -/
def SlopeGood (j : ℕ) : Prop :=
  1 ≤ Rf Rs j ∧ VV (f : ℝ) Rs.length (Rf Rs) (Yf Ys) j ≤ ((Lf levs j).V : ℤ) ∧
    Rt (Rf Rs) (Yf Ys) j = ((Lf levs j).R : ℤ) ∧
    thrOK (Lf levs j).V (Lf levs j).R m (Lf levs j).ks (Lf levs j).bs = true

variable {f m Rs Ys levs}

lemma Yr_list (k : ℕ) (hk : 1 ≤ k) (hkν : k < Rs.length) :
    Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k = (Ys.getD (k - 1) 0 : ℕ) := by
  unfold Yr Yf; rw [if_neg (by omega), if_pos hkν]; push_cast; rfl

lemma Yr_list_top (k : ℕ) (hk : 1 ≤ k) (hkν : Rs.length ≤ k) :
    Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k = 2 * f + 1 := by
  unfold Yr; rw [if_neg (by omega), if_neg (by omega)]

lemma Rt_eq_div (R Yp' : ℕ) (hY : 1 ≤ Yp') :
    ⌊((R : ℝ) + 1 / 2) * (1 - 1 / (2 * ((Yp' : ℤ) : ℝ)))⌋ = (((2 * R + 1) * (2 * Yp' - 1) / (4 * Yp') : ℕ) : ℤ) := by
  have hY' : (0 : ℝ) < Yp' := by exact_mod_cast hY
  have : ((R : ℝ) + 1 / 2) * (1 - 1 / (2 * ((Yp' : ℤ) : ℝ))) =
      (((2 * R + 1) * (2 * Yp' - 1) : ℕ) : ℝ) / ((4 * Yp' : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (show 1 ≤ 2 * Yp' by omega)]
    field_simp
    ring
  rw [this, Int.floor_div_natCast, Int.floor_natCast]
  push_cast; ring

/-- The induction for `slopeChk`. -/
lemma slopeChk_aux : ∀ (n k W pY2 pYp : ℕ), Rs.length = k + n → 1 ≤ n → k ≤ Ys.length →
    slopeChk f m (Rs.drop k) (Ys.drop k) (levs.drop k) W pY2 pYp = true →
    vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k ≤ (W : ℝ) / 2 ^ (LP + 1) →
    (pY2 : ℝ) = 2 * Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k →
    ((pYp : ℕ) : ℤ) = Yp (Rf Rs) (Yf Ys) k → 1 ≤ pYp → 1 ≤ pY2 →
    Ys.length + 1 = Rs.length ∧
    (∀ j, k ≤ j → j < Rs.length →
      Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) j < Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (j + 1)) ∧
    (∀ j, k < j → j ≤ Rs.length → SlopeGood f m Rs Ys levs j) ∧
    vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) Rs.length ≤ f := by
  intro n
  induction n with
  | zero => intro k _ _ _ _ hn; omega
  | succ n ih =>
    intro k W pY2 pYp hlen hn hkY hchk hW hY2 hYp hYp1 hpY21
    have hkR : k < Rs.length := by omega
    rw [List.drop_eq_getElem_cons hkR] at hchk
    cases hL : levs.drop k with
    | nil => rw [hL] at hchk; simp [slopeChk] at hchk
    | cons L levs' =>
    rw [hL] at hchk
    have hLf : Lf levs (k + 1) = L := by
      unfold Lf
      have hk : k < levs.length := by
        by_contra h; push Not at h; rw [List.drop_eq_nil_of_le h] at hL; simp at hL
      rw [List.drop_eq_getElem_cons hk] at hL
      simp only [List.cons.injEq] at hL
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hL.1]
    have hRf : Rf Rs (k + 1) = Rs[k] := by
      unfold Rf; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkR]
    set R := Rs[k] with hRdef
    have hk0 : (k + 1 : ℕ) ≠ 0 := by omega
    -- the common part: from `Y2 = 2 Y_{k+1}` and the checks at `k + 1`
    have common : ∀ Y2 : ℕ, (Y2 : ℝ) = 2 * Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) →
        1 ≤ R → pY2 < Y2 →
        3 * (W + (2 * R + 1) * logUp Y2 pY2) ≤ 2 ^ (LP + 1) * (3 * L.V + 1) →
        (2 * R + 1) * (2 * pYp - 1) / (4 * pYp) = L.R →
        thrOK L.V L.R m L.ks L.bs = true →
        Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k < Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) ∧
        vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) ≤
          ((W + (2 * R + 1) * logUp Y2 pY2 : ℕ) : ℝ) / 2 ^ (LP + 1) ∧
        SlopeGood f m Rs Ys levs (k + 1) := by
      intro Y2 hY2R hR1 hYlt hV hRt hthr
      have hlt : Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k < Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) := by
        have : (pY2 : ℝ) < Y2 := by exact_mod_cast hYlt
        linarith
      have hp0 : (0 : ℝ) < pY2 := by exact_mod_cast (show 0 < pY2 by omega)
      have hvn : vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) ≤
          ((W + (2 * R + 1) * logUp Y2 pY2 : ℕ) : ℝ) / 2 ^ (LP + 1) := by
        have hlog := logUp_sound Y2 pY2 (by omega) hYlt
        have hratio : Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) / Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) k =
            (Y2 : ℝ) / pY2 := by
          rw [hY2R, hY2]; field_simp
        have hrr : rr (Rf Rs) (k + 1) = (R : ℝ) + 1 / 2 := by unfold rr; rw [hRf]
        rw [vv, hratio, hrr]
        have hrpos : (0 : ℝ) ≤ (R : ℝ) + 1 / 2 := by positivity
        have := mul_le_mul_of_nonneg_left hlog hrpos
        push_cast
        have hP : (0 : ℝ) < 2 ^ LP := by positivity
        have e1 : ((R : ℝ) + 1 / 2) * ((logUp Y2 pY2 : ℝ) / 2 ^ LP) =
            (2 * R + 1) * (logUp Y2 pY2 : ℝ) / 2 ^ (LP + 1) := by rw [pow_succ]; field_simp
        rw [add_div]
        linarith
      refine ⟨hlt, hvn, ?_, ?_, ?_, ?_⟩
      · rw [hRf]; exact hR1
      · -- `V_{k+1} ≤ V^+`
        unfold VV
        have hV' : ((3 * (W + (2 * R + 1) * logUp Y2 pY2) : ℕ) : ℝ) ≤ ((2 ^ (LP + 1) * (3 * L.V + 1) : ℕ) : ℝ) := by
          exact_mod_cast hV
        have hP : (0 : ℝ) < 2 ^ (LP + 1) := by positivity
        have hX : ((W + (2 * R + 1) * logUp Y2 pY2 : ℕ) : ℝ) / 2 ^ (LP + 1) ≤ ((L.V : ℕ) : ℝ) + 1 / 3 := by
          rw [div_le_iff₀ hP]; push_cast at hV' ⊢; linarith
        have h1 : vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) + 2 / 3 ≤ ((L.V : ℕ) : ℝ) + 1 := by
          linarith
        rw [hLf]
        have : ⌈vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) + 2 / 3⌉ ≤ (L.V : ℤ) + 1 := by
          rw [Int.ceil_le]; push_cast; linarith
        omega
      · -- `R̃_{k+1}`
        unfold Rt rr
        rw [hRf, Nat.add_sub_cancel, ← hYp, Rt_eq_div R pYp hYp1, hRt, hLf]
      · rw [hLf]; exact hthr
    cases hYs : Ys.drop k with
    | nil =>
      rw [hYs] at hchk
      simp only [slopeChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hR1, hYlt⟩, hV⟩, hRt⟩, hthr⟩, hrest⟩ := hchk
      obtain ⟨⟨hRs', hlevs'⟩, hWf⟩ := hrest
      have hν : Rs.length = k + 1 := by
        have := congrArg List.length hRs'
        simp at this; omega
      have hYl : Ys.length = k := by
        have := congrArg List.length hYs; simp at this; omega
      have hY2R : ((4 * f + 2 : ℕ) : ℝ) = 2 * Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) := by
        rw [Yr_list_top (k + 1) (by omega) (by omega)]; push_cast; ring
      obtain ⟨hlt, hvn, hgood⟩ := common _ hY2R hR1 hYlt hV hRt hthr
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro j hj1 hj2; rw [show j = k by omega]; exact hlt
      · intro j hj1 hj2; rw [show j = k + 1 by omega]; exact hgood
      · nth_rw 2 [hν]
        have hWf' : ((W + (2 * R + 1) * logUp (4 * f + 2) pY2 : ℕ) : ℝ) ≤ ((2 ^ (LP + 1) * f : ℕ) : ℝ) := by
          exact_mod_cast hWf
        have hP : (0 : ℝ) < 2 ^ (LP + 1) := by positivity
        calc _ ≤ ((W + (2 * R + 1) * logUp (4 * f + 2) pY2 : ℕ) : ℝ) / 2 ^ (LP + 1) := hvn
          _ ≤ f := by rw [div_le_iff₀ hP]; push_cast at hWf' ⊢; linarith
    | cons Y Ys' =>
      rw [hYs] at hchk
      simp only [slopeChk, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hR1, hYlt⟩, hV⟩, hRt⟩, hthr⟩, hrest⟩ := hchk
      have hkY : k < Ys.length := by
        by_contra h; push Not at h; rw [List.drop_eq_nil_of_le h] at hYs; simp at hYs
      have hYk : Ys[k] = Y := by
        rw [List.drop_eq_getElem_cons hkY] at hYs; simp only [List.cons.injEq] at hYs; exact hYs.1
      have hYs' : Ys.drop (k + 1) = Ys' := by
        rw [List.drop_eq_getElem_cons hkY] at hYs; simp only [List.cons.injEq] at hYs; exact hYs.2
      have hL' : levs.drop (k + 1) = levs' := by
        have hk : k < levs.length := by
          by_contra h; push Not at h; rw [List.drop_eq_nil_of_le h] at hL; simp at hL
        rw [List.drop_eq_getElem_cons hk] at hL; simp only [List.cons.injEq] at hL; exact hL.2
      -- the recursion needs `Rs.drop (k+1) ≠ []`
      have hk1 : k + 1 < Rs.length := by
        by_contra h; push Not at h
        rw [List.drop_eq_nil_of_le h] at hrest; simp [slopeChk] at hrest
      have hY2R : ((2 * Y : ℕ) : ℝ) = 2 * Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) (k + 1) := by
        rw [Yr_list (k + 1) (by omega) hk1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkY, hYk]
      obtain ⟨hlt, hvn, hgood⟩ := common _ hY2R hR1 hYlt hV hRt hthr
      rw [← hYs', ← hL'] at hrest
      have hYp' : ((Y : ℕ) : ℤ) = Yp (Rf Rs) (Yf Ys) (k + 1) := by
        unfold Yp Yf; rw [if_neg hk0]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkY, hYk]
      obtain ⟨hl, hs, hg, hv⟩ := ih (k + 1) _ (2 * Y) Y (by omega) (by omega) (by omega) hrest hvn hY2R
        hYp' (by omega) (by omega)
      refine ⟨hl, ?_, ?_, hv⟩
      · intro j hj1 hj2
        by_cases hjk : j = k
        · rw [hjk]; exact hlt
        · exact hs j (by omega) hj2
      · intro j hj1 hj2
        by_cases hjk : j = k + 1
        · rw [hjk]; exact hgood
        · exact hg j (by omega) hj2

end SlopeSound

end KtMinor45

namespace KtMinor45

open Finset

universe u'

section CellSound

variable {f m : ℕ} {Rs Ys : List ℕ} {levs : List Lev}

/-- Soundness of `slopeChk`: slope data, `v_ν ≤ f`, and the facts for each `j`. -/
theorem slopeChk_sound (R1 : ℕ) (Rs' : List ℕ) (hRs : Rs = R1 :: Rs')
    (h : slopeChk f m Rs Ys levs ((2 * R1 + 1) * 2 ^ LP) (2 * R1 + 1) (R1 + 1) = true) :
    IsSlopeData (f : ℝ) Rs.length (Rf Rs) (Yf Ys) ∧
    vv (f : ℝ) Rs.length (Rf Rs) (Yf Ys) Rs.length ≤ f ∧
    ∀ j, 1 ≤ j → j ≤ Rs.length → SlopeGood f m Rs Ys levs j := by
  have hR1 : Rf Rs 1 = R1 := by subst hRs; rfl
  have hν : 1 ≤ Rs.length := by subst hRs; simp
  have hYr0 : Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) 0 = (R1 : ℝ) + 1 / 2 := by
    rw [Yr_zero]; unfold rr; rw [hR1]
  obtain ⟨hlen, hstrict, hgood, hv⟩ := slopeChk_aux (f := f) (m := m) (Rs := Rs) (Ys := Ys) (levs := levs)
    Rs.length 0 _ _ _ (by omega) hν (Nat.zero_le _) (by simpa using h)
    (by rw [vv, show rr (Rf Rs) 1 = (R1 : ℝ) + 1 / 2 by unfold rr; rw [hR1]]
        push_cast; rw [pow_succ]; field_simp; exact le_rfl)
    (by rw [hYr0]; push_cast; ring)
    (by unfold Yp; rw [if_pos rfl, hR1]; push_cast; ring) (by omega) (by omega)
  have hmono : ∀ i j, i < j → j ≤ Rs.length →
      Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) i < Yr (f : ℝ) Rs.length (Rf Rs) (Yf Ys) j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i j with h' | h'
      · exact lt_trans (ih h' (by omega)) (hstrict j (Nat.zero_le _) (by omega))
      · rw [show i = j by omega]; exact hstrict j (Nat.zero_le _) (by omega)
  have hYν := Yr_list_top (f := f) (Rs := Rs) (Ys := Ys) Rs.length hν le_rfl
  refine ⟨⟨hν, fun j h1 h2 => (hgood j (by omega) h2).1, ?_, ?_, ?_, ?_⟩, hv,
    fun j h1 h2 => hgood j (by omega) h2⟩
  · intro j h1 h2
    have := hmono j (j + 1) (by omega) (by omega)
    rw [Yr_list j h1 (by omega), Yr_list (j + 1) (by omega) (by omega)] at this
    unfold Yf
    rw [show j + 1 - 1 = j by omega]
    exact_mod_cast this
  · have := hmono 0 Rs.length hν le_rfl
    rw [hYν, Yr_zero] at this; exact this
  · intro h2
    have := hmono 0 1 (by omega) (by omega)
    rw [Yr_zero, Yr_list 1 le_rfl (by omega)] at this
    unfold Yf; push_cast at this ⊢; exact this
  · intro h2
    have := hmono (Rs.length - 1) Rs.length (by omega) le_rfl
    rw [hYν, Yr_list (Rs.length - 1) (by omega) (by omega)] at this
    unfold Yf; push_cast at this ⊢; exact this

lemma xsqrtlog_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    4.5 * a * √(Real.log a) ≤ 4.5 * b * √(Real.log b) := by
  have h1 : √(Real.log a) ≤ √(Real.log b) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hab)
  have h0 : 0 ≤ √(Real.log a) := Real.sqrt_nonneg _
  nlinarith

/-- **Lemma 12 for one cell.** -/
theorem cell_sound (c : Cell) (hc : cellOK c = true) (t : ℕ) (ht1 : c.ta ≤ t) (ht2 : t ≤ c.tb)
    {X : Type u'} [Fintype X] (G : SimpleGraph X)
    (hd : 4.5 * (t : ℝ) * √(Real.log t) ≤ density G) : HasKMinor G t := by
  classical
  unfold cellOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hta, htab⟩, hf1⟩, hfOK⟩, hslope⟩ := hc
  cases hRs : c.Rs with
  | nil => rw [hRs] at hslope; simp at hslope
  | cons R1 Rs' =>
  rw [hRs] at hslope
  have hslope' : slopeChk c.f (c.tb - 3) c.Rs c.Ys c.levs ((2 * R1 + 1) * 2 ^ LP) (2 * R1 + 1)
      (R1 + 1) = true := by rw [hRs]; exact hslope
  obtain ⟨hsd, hvν, hgood⟩ := slopeChk_sound R1 Rs' hRs hslope'
  -- `d(G) ≥ f`
  have hf := fOK_sound c.ta c.f c.e hfOK
  have hfpos : (0 : ℝ) < c.f := by exact_mod_cast hf1
  have hmono := xsqrtlog_mono (a := (c.ta : ℝ)) (b := (t : ℝ)) (by exact_mod_cast (by omega : 1 ≤ c.ta))
    (by exact_mod_cast ht1)
  have hdf : (c.f : ℝ) ≤ density G := by linarith
  have hfl : ⌊(c.f : ℝ)⌋₊ = c.f := Nat.floor_natCast _
  -- Lemma 3, then Lemma 10
  obtain ⟨W, instW, instEqW, G₁, instAdj, z, hG₁G, hv1, hv2, hδ, hK1⟩ :=
    lemma_red1 G (c.f : ℝ) hfpos hdf
  obtain ⟨Y, instY, instEqY, J, instAdjJ, u, hJ, hG₀ne, ⟨j, hj1, hj2, hVj, hRj⟩, hK2⟩ :=
    lemma_slopes (c.f : ℝ) hfpos c.Rs.length (Rf c.Rs) (Yf c.Ys) hsd (by rw [hfl]; exact hvν)
      (G₁.induce (G₁.neighborSet z)) hv1 hv2 hδ
  obtain ⟨hR1j, hVV, hRt, hthr⟩ := hgood j hj1 hj2
  set L := Lf c.levs j
  -- Lemma 11 with `V = V_j^+`, `R = R̃_j`, `m = t - 3`
  obtain ⟨hR, hVR, htd, hA, hN⟩ := thrOK_sound hthr
  have hcore : HasKMinor (J.induce (J.neighborSet u)) (t - 3 + 1) := by
    refine lemma_threshold (L.V : ℤ) (L.R : ℤ) hR hVR (t - 3) (by omega) L.ks.length (kap L.ks)
      (bR L.V L.R L.bs) htd hA ?_ (J.induce (J.neighborSet u)) hG₀ne (le_trans hVj hVV) ?_
    · have : ((t - 3 : ℕ) : ℝ) ≤ ((c.tb - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : t - 3 ≤ c.tb - 3)
      linarith
    · intro x
      have := hRj x
      rw [hRt] at this
      convert this using 3
  have h1 := hK2 (t - 3 + 1) (by omega) hcore
  have h2 := hK1 (t - 3 + 1 + 1) (by omega) h1
  rwa [show t - 3 + 1 + 1 + 1 = t by omega] at h2

end CellSound

end KtMinor45
