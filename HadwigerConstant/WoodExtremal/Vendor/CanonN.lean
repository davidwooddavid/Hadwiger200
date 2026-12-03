import HadwigerConstant.WoodExtremal.Vendor.CanonA

/-!
# The first value and the condition on `𝒩` for the canonical threshold data (proof of Lemma 13)

`γ(π) = (1 + π) √(1/log(1/π) + 1/80) + (2 + π)/√80` and `Γ(a) = ∫_a^{0.4999} dπ/(π² γ(π))`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset Real

/-- `γ(π)`. -/
noncomputable def gam (x : ℝ) : ℝ := (1 + x) * √(1 / Real.log (1 / x) + 1 / 80) + (2 + x) / √80

/-- The integrand `1/(π² γ(π))`. -/
noncomputable def fG (x : ℝ) : ℝ := 1 / (x ^ 2 * gam x)

/-- `Γ(a) = ∫_a^{0.4999} dπ/(π² γ(π))`. -/
noncomputable def GamI (a : ℝ) : ℝ := ∫ x in a..(4999 / 10000 : ℝ), fG x

lemma gam_pos {x : ℝ} (hx : 0 < x) : 0 < gam x := by
  unfold gam
  have : 0 ≤ (1 + x) * √(1 / Real.log (1 / x) + 1 / 80) := by positivity
  have : 0 < (2 + x) / √80 := by positivity
  linarith

lemma gam_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) : gam x ≤ gam y := by
  unfold gam
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hLx : 0 < Real.log (1 / x) := Real.log_pos (by rw [lt_div_iff₀ hx]; linarith)
  have hLy : 0 < Real.log (1 / y) := Real.log_pos (by rw [lt_div_iff₀ hy0]; linarith)
  have hL : Real.log (1 / y) ≤ Real.log (1 / x) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hx hxy)
  have h1 : 1 / Real.log (1 / x) ≤ 1 / Real.log (1 / y) := one_div_le_one_div_of_le hLy hL
  have h2 : √(1 / Real.log (1 / x) + 1 / 80) ≤ √(1 / Real.log (1 / y) + 1 / 80) :=
    Real.sqrt_le_sqrt (by linarith)
  have h3 : 0 ≤ √(1 / Real.log (1 / x) + 1 / 80) := Real.sqrt_nonneg _
  have h4 : (2 + x) / √80 ≤ (2 + y) / √80 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h5 : (1 + x) * √(1 / Real.log (1 / x) + 1 / 80) ≤ (1 + y) * √(1 / Real.log (1 / y) + 1 / 80) :=
    mul_le_mul (by linarith) h2 h3 (by linarith)
  linarith

lemma fG_anti : AntitoneOn fG (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  unfold fG
  apply one_div_le_one_div_of_le (mul_pos (by nlinarith [hx.1]) (gam_pos hx.1))
  exact mul_le_mul (pow_le_pow_left₀ hx.1.le hxy 2) (gam_mono hx.1 hxy hy.2)
    (gam_pos hx.1).le (by positivity)

lemma fG_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ fG x := by
  unfold fG; have := gam_pos hx; positivity

lemma fG_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable fG MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact fG_anti.mono (fun z hz => ⟨lt_of_lt_of_le ha hz.1, lt_of_le_of_lt hz.2 hb⟩)

section

variable {V R : ℤ}

/-- **The first value**: by (H5), `k_f ≥ k*`. -/
theorem canon_kf (h : CanonHyp V R) (pm : ℝ) (ks : ℕ) (hpm : 0 < pm) (hpmlo : pm ≤ piLo V R)
    (hks : 3 ≤ ks)
    (H5 : (((ks : ℝ) - 1) ^ 2 - 1) * Real.log (1 / pm) + Real.log (((ks : ℝ) - 1) ^ 2 - ks) ≤ 80) :
    ks ≤ kfC V R := by
  obtain ⟨hf2, hf, hfmin⟩ := kfC_spec h
  by_contra hlt
  push Not at hlt
  have hk : 2 ≤ kfC V R := hf2
  have hlo := h.piLo_pos
  have hlo1 : piLo V R < 1 := by linarith [h.piLo_lt_piHi, h.piHi_lt_half]
  -- `Π_{k_f} ≤ π_lo`, a contradiction
  have hle : PiK V R (kfC V R) ≤ piLo V R := by
    rw [PiK_le_iff hk hlo]
    have hL0 : 0 ≤ Real.log (1 / piLo V R) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
    have hL : Real.log (1 / piLo V R) ≤ Real.log (1 / pm) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hpm hpmlo)
    have hkk : (kfC V R : ℝ) ≤ (ks : ℝ) - 1 := by
      have : kfC V R ≤ ks - 1 := by omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      rw [Nat.cast_sub (by omega)] at this; simpa using this
    have hk2 : (2 : ℝ) ≤ kfC V R := by exact_mod_cast hk
    have hn : nk (kfC V R) ≤ ((ks : ℝ) - 1) ^ 2 - 1 := by unfold nk; nlinarith
    have hq : Real.log (qk (kfC V R)) ≤ Real.log (((ks : ℝ) - 1) ^ 2 - ks) := by
      apply Real.log_le_log (by linarith [qk_pos hk])
      unfold qk; nlinarith
    have hn0 : 0 ≤ nk (kfC V R) := by linarith [nk_pos hk]
    have : nk (kfC V R) * Real.log (1 / piLo V R) ≤ (((ks : ℝ) - 1) ^ 2 - 1) * Real.log (1 / pm) :=
      mul_le_mul hn hL hL0 (by nlinarith)
    linarith [h.hΛ]
  linarith

/-- `μ(π) ≤ √Λ_h γ(π)` on `[π_lo, π_hi]`. -/
theorem canon_mu_le (h : CanonHyp V R) {x : ℝ} (hx1 : piLo V R ≤ x) (hx2 : x ≤ piHi V R) :
    (muT (PC V R) (κC V R) (bC V R) x : ℝ) ≤ √(LamH V R) * gam x := by
  have htd := canon_isThreshold h
  obtain ⟨hf2, hf, hfmin⟩ := kfC_spec h
  obtain ⟨hl2, hl, hlmin⟩ := klC_spec h
  have hfl := kfC_le_klC h
  have hx0 : 0 < x := lt_of_lt_of_le h.piLo_pos hx1
  have hx1' : x < 1 := by linarith [h.piHi_lt_half]
  have hΛ := h.hΛ
  set p := phase (PC V R) (bC V R) x with hpdef
  have hp1 : 1 ≤ p := (phase_spec (P := PC V R) (b := bC V R) x).1
  have hpP : p ≤ PC V R := phase_le htd x
  set k := κC V R p with hkdef
  have hk : k = kfC V R + p - 1 := rfl
  have hL : 0 < Real.log (1 / x) := Real.log_pos (by rw [lt_div_iff₀ hx0]; linarith)
  -- `k ≤ 1 + √(1 + Λ/L)`
  have hkb : (k : ℝ) ≤ 1 + √(1 + LamH V R / Real.log (1 / x)) := by
    by_cases hk2 : k ≤ 2
    · have : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have : (1 : ℝ) ≤ √(1 + LamH V R / Real.log (1 / x)) := by
        rw [Real.one_le_sqrt]; have : 0 ≤ LamH V R / Real.log (1 / x) := by
          apply div_nonneg (by linarith) hL.le
        linarith
      linarith
    · -- `π ≥ Π_{k-1}`
      have hPi : PiK V R (k - 1) ≤ x := by
        by_cases hp2 : p = 1
        · have : k - 1 < kfC V R := by rw [hk, hp2]; omega
          exact le_trans (hfmin (k - 1) (by omega) this) hx1
        · have hm := phase_min (P := PC V R) (b := bC V R) x (p := p - 1) (by omega) (by omega)
          have hb : bC V R (p - 1) = PiK V R (k - 1) := by
            unfold bC; rw [if_neg (by omega), if_pos (by omega)]
            congr 1; unfold κC; rw [hk]; omega
          rw [← hb]; exact hm.1.le
      have hk1 : 2 ≤ k - 1 := by omega
      rw [PiK_le_iff hk1 hx0] at hPi
      have hq0 : 0 ≤ Real.log (qk (k - 1)) := Real.log_nonneg (qk_pos hk1)
      have hnk : nk (k - 1) * Real.log (1 / x) ≤ LamH V R := by linarith
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h1 : ((k : ℝ) - 1) ^ 2 ≤ 1 + LamH V R / Real.log (1 / x) := by
        have : ((k : ℝ) - 1) ^ 2 - 1 ≤ LamH V R / Real.log (1 / x) := by
          rw [le_div_iff₀ hL]; unfold nk at hnk; rw [hcast] at hnk; linarith
        linarith
      have h2 : (k : ℝ) - 1 ≤ √(1 + LamH V R / Real.log (1 / x)) := by
        apply Real.le_sqrt_of_sq_le h1
      linarith
  -- `μ(π) ≤ k(1 + π) + 1`
  have hmu : (muT (PC V R) (κC V R) (bC V R) x : ℝ) ≤ (k : ℝ) * (1 + x) + 1 := by
    unfold muT
    rw [← hpdef]
    push_cast
    have := Nat.floor_le (show 0 ≤ (κC V R p : ℝ) * x by positivity)
    rw [← hkdef] at this ⊢
    linarith
  -- `√Λ γ(π) ≥ (2 + π) + (1 + π) √(1 + Λ/L)`
  have hS : (2 + x) + (1 + x) * √(1 + LamH V R / Real.log (1 / x)) ≤ √(LamH V R) * gam x := by
    unfold gam
    have hΛ0 : 0 ≤ LamH V R := by linarith
    have e1 : √(LamH V R) * ((1 + x) * √(1 / Real.log (1 / x) + 1 / 80)) =
        (1 + x) * √(LamH V R / Real.log (1 / x) + LamH V R / 80) := by
      rw [← mul_assoc, mul_comm (√(LamH V R)) (1 + x), mul_assoc, ← Real.sqrt_mul hΛ0]
      congr 2; ring
    have e2 : √(LamH V R) * ((2 + x) / √80) = (2 + x) * √(LamH V R / 80) := by
      rw [Real.sqrt_div hΛ0]; ring
    rw [mul_add, e1, e2]
    have h1 : √(1 + LamH V R / Real.log (1 / x)) ≤ √(LamH V R / Real.log (1 / x) + LamH V R / 80) :=
      Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ LamH V R / 80 by rw [le_div_iff₀ (by norm_num)]; linarith])
    have h2 : (1 : ℝ) ≤ √(LamH V R / 80) := by
      rw [Real.one_le_sqrt, le_div_iff₀ (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + x by linarith)
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 + x by linarith)
    linarith
  have hk0 : (0 : ℝ) ≤ 1 + x := by linarith
  have := mul_le_mul_of_nonneg_right hkb hk0
  linarith

/-- **The condition on `𝒩`**: `𝒩 ≥ h Γ(p⁺)/√Λ_h`. -/
theorem canon_N (h : CanonHyp V R) (pp : ℝ) (hpp : piLo V R ≤ pp) (hpp1 : pp ≤ 4999 / 10000)
    (hhi : 4999 / 10000 ≤ piHi V R) :
    hT V R * GamI pp / √(LamH V R) ≤ NT V R (PC V R) (κC V R) (bC V R) := by
  have htd := canon_isThreshold h
  have hlo := h.piLo_pos
  have hhalf := h.piHi_lt_half
  have hΛ := h.hΛ
  have hsΛ : 0 < √(LamH V R) := Real.sqrt_pos.mpr (by linarith)
  have hh : 0 < hT V R := by linarith [h.hh]
  have hlohi : piLo V R ≤ piHi V R := h.piLo_lt_piHi.le
  -- integrability
  have hI1 : IntervalIntegrable (fT (PC V R) (κC V R) (bC V R)) MeasureTheory.volume (piLo V R) (piHi V R) :=
    fT_intervalIntegrable htd hlo hlohi
  have hI2 : IntervalIntegrable (fun x => fG x / √(LamH V R)) MeasureTheory.volume (piLo V R) (piHi V R) :=
    (fG_intervalIntegrable hlo hlohi (by linarith)).div_const _
  -- pointwise
  have hpt : ∀ x ∈ Set.Icc (piLo V R) (piHi V R), fG x / √(LamH V R) ≤ fT (PC V R) (κC V R) (bC V R) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hlo hx.1
    have hmu := canon_mu_le h hx.1 hx.2
    have hm1 : (1 : ℝ) ≤ muT (PC V R) (κC V R) (bC V R) x := by exact_mod_cast one_le_muT x
    unfold fG fT
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc x ^ 2 * (muT (PC V R) (κC V R) (bC V R) x : ℝ) ≤ x ^ 2 * (√(LamH V R) * gam x) :=
          mul_le_mul_of_nonneg_left hmu (by positivity)
      _ = x ^ 2 * gam x * √(LamH V R) := by ring
  have hmono := intervalIntegral.integral_mono_on hlohi hI2 hI1 hpt
  -- restrict to `[p⁺, 0.4999]`
  have hsub : ∫ x in pp..(4999 / 10000 : ℝ), fG x / √(LamH V R) ≤
      ∫ x in piLo V R..piHi V R, fG x / √(LamH V R) := by
    apply intervalIntegral.integral_mono_interval hpp hpp1 hhi
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
        (fun x hx => div_nonneg (fG_nonneg (lt_trans hlo hx.1)) hsΛ.le)
    · exact hI2
  unfold NT GamI
  rw [intervalIntegral.integral_div] at hsub
  unfold fT at hmono
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans hsub hmono) hh.le

end

end KtMinor45
