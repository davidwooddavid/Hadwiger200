import HadwigerConstant.WoodExtremal.Vendor.Check12
import HadwigerConstant.WoodExtremal.Vendor.Threshold

/-!
# Soundness of the threshold check `thrOK` (used in Lemma 12)

If `thrOK V R m ks bmid`, then `κ = ks`, `b = (π_lo, bmid, π_hi)` are threshold data for `V` and
`R` with `A_p < 1/(κ_p + 1)` for every `p` and `𝒩 > m` (the hypotheses of Lemma 11).
The lower bound for `𝒩` is the sum over the pieces `(x, y)` on which `μ` is constant.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

lemma ratFloor_toNat (x : ℚ) : x.floor.toNat = ⌊(x : ℝ)⌋₊ := by
  rw [← Int.floor_toNat, Rat.floor_cast]; rfl

lemma ksOK_spec : ∀ (ks : List ℕ) (k0 : ℕ), ksOK ks k0 = true →
    (ks ≠ [] → k0 < kap ks 1) ∧ ∀ p, 1 ≤ p → p < ks.length → kap ks p < kap ks (p + 1)
  | [], _, _ => ⟨fun h => absurd rfl h, fun p _ h => by simp at h⟩
  | k :: ks, k0, h => by
    simp only [ksOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ksOK_spec ks k h.2
    refine ⟨fun _ => by simpa [kap] using h.1, ?_⟩
    intro p hp hpl
    simp only [List.length_cons] at hpl
    by_cases hp1 : p = 1
    · subst hp1
      have hne : ks ≠ [] := by intro he; subst he; simp at hpl
      have := h1 hne
      simpa [kap] using this
    · have := h2 (p - 1) (by omega) (by omega)
      have e1 : kap (k :: ks) p = kap ks (p - 1) := by
        simp only [kap]; rw [show p - 1 = (p - 1 - 1) + 1 by omega]; rfl
      have e2 : kap (k :: ks) (p + 1) = kap ks (p - 1 + 1) := by
        simp only [kap]; rw [show p + 1 - 1 = (p - 1 + 1 - 1) + 1 by omega]; rfl
      rw [e1, e2]; exact this

lemma bsOK_spec : ∀ (bs : List ℚ), bsOK bs = true →
    ∀ q, q + 1 < bs.length → bs.getD q 0 < bs.getD (q + 1) 0
  | [], _, q, h => by simp at h
  | [a], _, q, h => by simp at h
  | a :: b :: r, hb, q, h => by
    simp only [bsOK, Bool.and_eq_true, decide_eq_true_eq] at hb
    cases q with
    | zero => simpa using hb.1
    | succ q =>
      have := bsOK_spec (b :: r) hb.2 q (by simp at h ⊢; omega)
      simpa using this

lemma sumTo_eq (f : ℕ → ℚ) (n : ℕ) : ((sumTo f n : ℚ) : ℝ) = ∑ q ∈ Icc 1 n, ((f q : ℚ) : ℝ) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, Rat.cast_add, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

section ThrSound

variable (V R m : ℕ) (ks : List ℕ) (bmid : List ℚ)

/-- The rational `h`. -/
def hQ : ℚ := ((V - R - 1 : ℕ) : ℚ) / 2

/-- The breakpoints `b₀, …, b_P`. -/
def bsQ : List ℚ := (hQ V R / (V : ℚ)) :: bmid ++ [hQ V R / ((V - R : ℕ) : ℚ)]

/-- `b_q` as a real number. -/
noncomputable def bR (q : ℕ) : ℝ := ((bq (bsQ V R bmid) q : ℚ) : ℝ)

variable {V R m ks bmid}

lemma bsQ_length : (bsQ V R bmid).length = bmid.length + 2 := by simp [bsQ]

lemma hQ_cast (hVR : R + 2 ≤ V) : ((hQ V R : ℚ) : ℝ) = hT (V : ℤ) (R : ℤ) := by
  unfold hQ hT
  push_cast [Nat.cast_sub (show 1 ≤ V - R by omega), Nat.cast_sub (show R ≤ V by omega)]
  ring

lemma MQ_eq (q : ℕ) : ((MQ ks (bsQ V R bmid) q : ℕ) : ℝ) = MT (kap ks) (bR V R bmid) q := by
  unfold MQ MT bR
  rw [ratFloor_toNat]
  push_cast
  rfl

/-- `A_p` as computed. -/
lemma Aval_eq (hVR : R + 2 ≤ V) (p : ℕ) (hp : 1 ≤ p) :
    ((Aval (hQ V R) ks (bsQ V R bmid) p : ℚ) : ℝ) = AT (V : ℤ) (R : ℤ) (kap ks) (bR V R bmid) p := by
  unfold Aval AT
  rw [Rat.cast_mul, Rat.cast_add, sumTo_eq, sumTo_eq, Rat.cast_pow]
  have hIco : Icc 1 (p - 1) = Ico 1 p := by ext q; simp; omega
  rw [hIco]
  congr 1
  congr 1
  · apply sum_congr rfl; intro q _
    unfold tA1
    rw [← MQ_eq, ← hQ_cast hVR]
    unfold bR etaT
    push_cast
    rw [div_div]
  · apply sum_congr rfl; intro q _
    unfold tA2 bR etaT
    push_cast
    rfl

end ThrSound

section ThrSound2

variable {V R m : ℕ} {ks : List ℕ} {bmid : List ℚ}

lemma bq_bsQ_zero : bq (bsQ V R bmid) 0 = hQ V R / (V : ℚ) := by simp [bq, bsQ]

lemma bq_bsQ_last : bq (bsQ V R bmid) (bmid.length + 1) = hQ V R / ((V - R : ℕ) : ℚ) := by
  simp [bq, bsQ, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The threshold data part of `thrOK`. -/
lemma thrOK_data (h : thrOK V R m ks bmid = true) :
    1 ≤ R ∧ R + 2 ≤ V ∧ IsThresholdData (V : ℤ) (R : ℤ) ks.length (kap ks) (bR V R bmid) ∧
    (∀ p, 1 ≤ p → p ≤ ks.length →
      ((kap ks p : ℚ) + 1) * Aval (hQ V R) ks (bsQ V R bmid) p < 1) ∧
    ((m + 1 : ℕ) : ℚ) ≤ Nlow (hQ V R) ks (bsQ V R bmid) ks.length := by
  unfold thrOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hb := bsOK_spec (bsQ V R bmid) h6
  obtain ⟨hk1, hk⟩ := ksOK_spec ks 1 h4
  have hlen : (bsQ V R bmid).length = ks.length + 1 := by rw [bsQ_length]; omega
  have hVpos : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  refine ⟨h1, h2, ⟨h3, ?_, ?_, ?_, ?_, ?_⟩, ?_, h8⟩
  · have : ks ≠ [] := by intro he; subst he; simp at h3
    have := hk1 this; omega
  · exact hk
  · unfold bR piLo
    rw [bq_bsQ_zero, Rat.cast_div, hQ_cast h2]; push_cast; rfl
  · unfold bR piHi
    rw [show ks.length = bmid.length + 1 by omega, bq_bsQ_last, Rat.cast_div, hQ_cast h2]
    push_cast [Nat.cast_sub (show R ≤ V by omega)]; rfl
  · intro p hp
    unfold bR
    have := hb p (by omega)
    exact_mod_cast this
  · intro i hi1 hi2
    have := h7 (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this

end ThrSound2

section Pieces

variable {Vz Rz : ℤ} {P : ℕ} {κ : ℕ → ℕ} {b : ℕ → ℝ}

lemma phase_eq (h : IsThresholdData Vz Rz P κ b) {p : ℕ} (hp1 : 1 ≤ p) (hpP : p ≤ P) {π : ℝ}
    (hlo : b (p - 1) < π) (hhi : π ≤ b p) : phase P b π = p := by
  have hle : phase P b π ≤ p := Nat.find_min' (exists_phase P b π) ⟨hp1, Or.inl hhi⟩
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := phase_spec (P := P) (b := b) π
  rcases h2 with h2 | h2
  · have := b_mono h (show phase P b π ≤ p - 1 by omega) (by omega)
    linarith
  · omega

/-- On a piece `(x, y)` of phase `p` with `j ≤ κ_p x` and `κ_p y ≤ j + 1`, `μ = κ_p + 1 + j`. -/
lemma muT_piece (h : IsThresholdData Vz Rz P κ b) {p : ℕ} (hp1 : 1 ≤ p) (hpP : p ≤ P)
    {x y π : ℝ} {j : ℕ} (hx0 : 0 ≤ x) (hx : b (p - 1) ≤ x) (hy : y ≤ b p) (hπ : π ∈ Set.Ioo x y)
    (hj1 : (j : ℝ) ≤ κ p * x) (hj2 : (κ p : ℝ) * y ≤ j + 1) :
    muT P κ b π = κ p + 1 + j := by
  unfold muT
  rw [phase_eq h hp1 hpP (lt_of_le_of_lt hx hπ.1) (le_trans hπ.2.le hy)]
  congr 1
  have hπ0 : 0 ≤ π := le_trans hx0 hπ.1.le
  rw [Nat.floor_eq_iff (by positivity)]
  have hk : (0 : ℝ) ≤ κ p := by positivity
  constructor
  · exact le_trans hj1 (mul_le_mul_of_nonneg_left hπ.1.le hk)
  · have hk2 : (2 : ℝ) ≤ κ p := by exact_mod_cast κ_ge_two h hp1 hpP
    have : (κ p : ℝ) * π < κ p * y := mul_lt_mul_of_pos_left hπ.2 (by linarith)
    linarith

/-- `h (1/x - 1/y)/μ₀ ≤ h ∫_x^y dπ/(π² μ(π))` when `μ = μ₀` on `(x, y)`. -/
lemma integral_piece_ge (h : IsThresholdData Vz Rz P κ b) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (μ0 : ℕ) (hμ0 : 1 ≤ μ0) (hμ : ∀ π ∈ Set.Ioo x y, muT P κ b π = μ0) :
    (1 / x - 1 / y) / (μ0 : ℝ) ≤ ∫ π in x..y, fT P κ b π := by
  have hμR : (0 : ℝ) < μ0 := by exact_mod_cast hμ0
  have hcont : IntervalIntegrable (fun π : ℝ => π ^ (-2 : ℤ) / (μ0 : ℝ)) MeasureTheory.volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    intro z hz
    have : 0 < z := lt_of_lt_of_le hx hz.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    exact continuousAt_zpow₀ _ _ (Or.inl this.ne')
  have heq : ∫ π in x..y, π ^ (-2 : ℤ) / (μ0 : ℝ) = (1 / x - 1 / y) / (μ0 : ℝ) := by
    rw [intervalIntegral.integral_div, integral_zpow (Or.inr ⟨by norm_num, by
      rw [Set.uIcc_of_le hxy]; intro h0; exact absurd (lt_of_lt_of_le hx h0.1) (lt_irrefl 0)⟩)]
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    norm_num
    field_simp
    ring
  rw [← heq]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hxy hcont (fT_intervalIntegrable h hx hxy)
  intro z hz
  unfold fT
  rw [hμ z hz, zpow_neg, zpow_ofNat, show (z ^ 2)⁻¹ / (μ0 : ℝ) = 1 / (z ^ 2 * μ0) by field_simp]

end Pieces

section PiecesSound

variable {V R m : ℕ} {ks : List ℕ} {bmid : List ℚ}

lemma fT_nonneg' (P : ℕ) (κ : ℕ → ℕ) (b : ℕ → ℝ) (π : ℝ) : 0 ≤ fT P κ b π := by
  unfold fT; positivity

/-- Soundness of `pieces` in phase `p`. -/
lemma pieces_sound (hVR : R + 2 ≤ V)
    (h : IsThresholdData (V : ℤ) (R : ℤ) ks.length (kap ks) (bR V R bmid))
    {p : ℕ} (hp1 : 1 ≤ p) (hpP : p ≤ ks.length) :
    ∀ (fuel : ℕ) (x acc : ℚ), bR V R bmid (p - 1) ≤ (x : ℝ) → (x : ℝ) ≤ bR V R bmid p →
      ((pieces (hQ V R) (kap ks p) (bq (bsQ V R bmid) p) fuel x acc : ℚ) : ℝ) - acc ≤
        hT (V : ℤ) (R : ℤ) * ∫ π in (x : ℝ)..bR V R bmid p, fT ks.length (kap ks) (bR V R bmid) π := by
  have hR1 : (1 : ℤ) ≤ (R : ℤ) ∨ True := Or.inr trivial
  have hhT : 0 < hT (V : ℤ) (R : ℤ) := hT_pos (by push_cast; omega)
  have hb0 : ∀ q, q ≤ ks.length → 0 < bR V R bmid q := by
    intro q hq
    have h0 : 0 < bR V R bmid 0 := by
      rw [h.hb0]; unfold piLo
      exact div_pos hhT (by exact_mod_cast (show 0 < V by omega))
    exact lt_of_lt_of_le h0 (b_mono h (Nat.zero_le q) hq)
  have hk2 : (2 : ℝ) ≤ kap ks p := by exact_mod_cast κ_ge_two h hp1 hpP
  intro fuel
  induction fuel with
  | zero =>
    intro x acc hx1 hx2
    simp only [pieces, sub_self]
    apply mul_nonneg hhT.le
    exact intervalIntegral.integral_nonneg hx2 (fun π _ => fT_nonneg' _ _ _ π)
  | succ fuel ih =>
    intro x acc hx1 hx2
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (hb0 (p - 1) (by omega)) hx1
    simp only [pieces]
    by_cases hlt : x < bq (bsQ V R bmid) p
    · rw [if_pos hlt]
      set j := (((kap ks p : ℕ) : ℚ) * x).floor.toNat with hjdef
      set yq : ℚ := if bq (bsQ V R bmid) p < ((j + 1 : ℕ) : ℚ) / ((kap ks p : ℕ) : ℚ) then
        bq (bsQ V R bmid) p else ((j + 1 : ℕ) : ℚ) / ((kap ks p : ℕ) : ℚ) with hydef
      have hjR : j = ⌊(kap ks p : ℝ) * (x : ℝ)⌋₊ := by
        rw [hjdef, ratFloor_toNat]; push_cast; rfl
      have hj1 : (j : ℝ) ≤ kap ks p * x := by rw [hjR]; exact Nat.floor_le (by positivity)
      have hj2 : (kap ks p : ℝ) * x < j + 1 := by rw [hjR]; exact Nat.lt_floor_add_one _
      have hkpos : (0 : ℝ) < kap ks p := by linarith
      have hy1 : (yq : ℝ) ≤ bR V R bmid p ∧ (kap ks p : ℝ) * yq ≤ j + 1 ∧ (x : ℝ) < yq := by
        by_cases hh : bq (bsQ V R bmid) p < ((j + 1 : ℕ) : ℚ) / ((kap ks p : ℕ) : ℚ)
        · have hy : yq = bq (bsQ V R bmid) p := by rw [hydef, if_pos hh]
          have hh' : ((bq (bsQ V R bmid) p : ℚ) : ℝ) < ((j + 1 : ℕ) : ℝ) / (kap ks p : ℝ) := by
            have := (Rat.cast_lt (K := ℝ)).mpr hh
            push_cast at this ⊢; exact this
          rw [lt_div_iff₀ hkpos] at hh'
          refine ⟨by rw [hy]; rfl, ?_, ?_⟩
          · rw [hy]; push_cast at hh' ⊢; linarith
          · rw [hy]; exact_mod_cast hlt
        · have hy : yq = ((j + 1 : ℕ) : ℚ) / ((kap ks p : ℕ) : ℚ) := by rw [hydef, if_neg hh]
          push Not at hh
          refine ⟨?_, ?_, ?_⟩
          · rw [hy]; unfold bR; exact_mod_cast hh
          · rw [hy]; push_cast; field_simp; exact le_rfl
          · rw [hy]; push_cast; rw [lt_div_iff₀ hkpos]; push_cast at hj2; linarith
      obtain ⟨hy1, hy2, hxy⟩ := hy1
      have hrec := ih yq (acc + hQ V R * (1 / x - 1 / yq) / ((kap ks p + 1 + j : ℕ) : ℚ))
        (le_trans hx1 hxy.le) hy1
      have hpiece := integral_piece_ge h hxpos hxy.le (kap ks p + 1 + j) (by omega)
        (fun π hπ => muT_piece h hp1 hpP hxpos.le hx1 hy1 hπ hj1 hy2)
      have hint1 := fT_intervalIntegrable h hxpos hxy.le
      have hint2 := fT_intervalIntegrable h (lt_trans hxpos hxy) hy1
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add]
      have hc : ((hQ V R * (1 / x - 1 / yq) / ((kap ks p + 1 + j : ℕ) : ℚ) : ℚ) : ℝ) ≤
          hT (V : ℤ) (R : ℤ) * ∫ π in (x : ℝ)..(yq : ℝ), fT ks.length (kap ks) (bR V R bmid) π := by
        push_cast
        rw [hQ_cast hVR, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hhT.le
        push_cast at hpiece
        exact hpiece
      push_cast at hrec hc ⊢
      linarith
    · rw [if_neg hlt]
      have : (x : ℝ) = bR V R bmid p := by
        push Not at hlt
        unfold bR at hx2 ⊢
        have : ((bq (bsQ V R bmid) p : ℚ) : ℝ) ≤ x := by exact_mod_cast hlt
        linarith
      rw [this]; simp

/-- `𝒩 ≥` the computed lower bound. -/
lemma Nlow_le (hVR : R + 2 ≤ V)
    (h : IsThresholdData (V : ℤ) (R : ℤ) ks.length (kap ks) (bR V R bmid)) :
    ∀ n, n ≤ ks.length → ((Nlow (hQ V R) ks (bsQ V R bmid) n : ℚ) : ℝ) ≤
      hT (V : ℤ) (R : ℤ) * ∫ π in bR V R bmid 0..bR V R bmid n, fT ks.length (kap ks) (bR V R bmid) π := by
  have hhT : 0 < hT (V : ℤ) (R : ℤ) := hT_pos (by push_cast; omega)
  have h0 : 0 < bR V R bmid 0 := by
    rw [h.hb0]; unfold piLo
    exact div_pos hhT (by exact_mod_cast (show 0 < V by omega))
  intro n
  induction n with
  | zero => intro _; simp [Nlow]
  | succ n ih =>
    intro hn
    have hpc := pieces_sound hVR h (p := n + 1) (by omega) hn (kap ks (n + 1) + 3)
      (bq (bsQ V R bmid) n) 0 (by simp [bR]) ((h.hb n (by omega)).le)
    simp only [Rat.cast_zero, sub_zero] at hpc
    have hmono := b_mono h (Nat.zero_le n) (by omega)
    rw [Nlow, Rat.cast_add, ← intervalIntegral.integral_add_adjacent_intervals
      (fT_intervalIntegrable h h0 hmono)
      (fT_intervalIntegrable h (lt_of_lt_of_le h0 hmono) (h.hb n (by omega)).le), mul_add]
    have := ih (by omega)
    unfold bR at hpc this ⊢
    linarith

/-- **Soundness of `thrOK`**: the hypotheses of Lemma 11. -/
theorem thrOK_sound (h : thrOK V R m ks bmid = true) :
    1 ≤ (R : ℤ) ∧ 2 ≤ (V : ℤ) - R ∧
    IsThresholdData (V : ℤ) (R : ℤ) ks.length (kap ks) (bR V R bmid) ∧
    (∀ p, 1 ≤ p → p ≤ ks.length → AT (V : ℤ) (R : ℤ) (kap ks) (bR V R bmid) p < 1 / ((kap ks p : ℝ) + 1)) ∧
    (m : ℝ) < NT (V : ℤ) (R : ℤ) ks.length (kap ks) (bR V R bmid) := by
  obtain ⟨h1, h2, htd, hA, hN⟩ := thrOK_data h
  refine ⟨by exact_mod_cast h1, by omega, htd, ?_, ?_⟩
  · intro p hp1 hp2
    have := hA p hp1 hp2
    have hc : (((kap ks p : ℚ) + 1) * Aval (hQ V R) ks (bsQ V R bmid) p : ℚ) < 1 := this
    have hc' : (((kap ks p : ℝ) + 1) * AT (V : ℤ) (R : ℤ) (kap ks) (bR V R bmid) p) < 1 := by
      rw [← Aval_eq h2 p hp1]; exact_mod_cast hc
    rw [lt_div_iff₀ (by positivity)]; linarith
  · have hl := Nlow_le h2 htd ks.length le_rfl
    have hN' : ((m + 1 : ℕ) : ℝ) ≤ ((Nlow (hQ V R) ks (bsQ V R bmid) ks.length : ℚ) : ℝ) := by
      exact_mod_cast hN
    unfold NT
    rw [← htd.hb0, ← htd.hbP]
    unfold fT at hl
    push_cast at hN'
    linarith

end PiecesSound

end KtMinor45
