import HadwigerConstant.WoodExtremal.Vendor.Red2

/-!
# Lemma 10 (a reduction with several slopes)

Section 4 of the paper.  Slope data for `c`: an integer `ν ≥ 1`, positive integers
`R₁, …, R_ν` and integers `Y₁ < ⋯ < Y_{ν-1}` such that `r_j := R_j + 1/2` satisfy `r₁ < 2c + 1`,
and `r₁ < Y₁` and `Y_{ν-1} < 2c + 1` if `ν ≥ 2`.  With `Y₀ := r₁` and `Y_ν := 2c + 1`,
`v₀ := r₁`, `v_j := v_{j-1} + r_j log(Y_j/Y_{j-1})`, `V_j := ⌈v_j + 2/3⌉ - 1` and
`R̃_j := ⌊r_j (1 - 1/(2Y'_{j-1}))⌋`, where `Y'₀ := R₁ + 1` and `Y'_j := Y_j`.

The function `ω` of the proof is written as
`ω(y) = r₁ + ∑_{j=1}^{ν} r_j log(clamp(y, Y_{j-1}, Y_j)/Y_{j-1})`, where
`clamp(y, a, b) = max(a, min(y, b))`; on `[Y_{i-1}, Y_i]` this is `v_{i-1} + r_i log(y/Y_{i-1})`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

section Slopes

variable (c : ℝ) (ν : ℕ) (R : ℕ → ℕ) (Y : ℕ → ℤ)

/-- `r_j = R_j + 1/2`. -/
noncomputable def rr (R : ℕ → ℕ) (j : ℕ) : ℝ := (R j : ℝ) + 1 / 2

/-- `Y₀ = r₁`, `Y_j` for `1 ≤ j ≤ ν - 1`, and `Y_ν = 2c + 1` (also for `j > ν`). -/
noncomputable def Yr (j : ℕ) : ℝ := if j = 0 then rr R 1 else if j < ν then (Y j : ℝ) else 2 * c + 1

/-- `v₀ = r₁`, `v_j = v_{j-1} + r_j log(Y_j/Y_{j-1})`. -/
noncomputable def vv : ℕ → ℝ
  | 0 => rr R 1
  | j + 1 => vv j + rr R (j + 1) * Real.log (Yr c ν R Y (j + 1) / Yr c ν R Y j)

/-- `V_j = ⌈v_j + 2/3⌉ - 1`. -/
noncomputable def VV (j : ℕ) : ℤ := ⌈vv c ν R Y j + 2 / 3⌉ - 1

/-- `Y'₀ = R₁ + 1`, `Y'_j = Y_j`. -/
def Yp (j : ℕ) : ℤ := if j = 0 then (R 1 : ℤ) + 1 else Y j

/-- `R̃_j = ⌊r_j (1 - 1/(2 Y'_{j-1}))⌋`. -/
noncomputable def Rt (j : ℕ) : ℤ := ⌊rr R j * (1 - 1 / (2 * (Yp R Y (j - 1) : ℝ)))⌋

/-- Slope data for `c`. -/
structure IsSlopeData : Prop where
  hν : 1 ≤ ν
  hR : ∀ j, 1 ≤ j → j ≤ ν → 1 ≤ R j
  hY : ∀ j, 1 ≤ j → j + 1 ≤ ν - 1 → Y j < Y (j + 1)
  hr1 : rr R 1 < 2 * c + 1
  hY1 : 2 ≤ ν → rr R 1 < Y 1
  hYν : 2 ≤ ν → (Y (ν - 1) : ℝ) < 2 * c + 1

/-- `clamp(y, a, b) = max(a, min(y, b))`. -/
noncomputable def clamp (y a b : ℝ) : ℝ := max a (min y b)

/-- The `j`-th term of `ω(y)`. -/
noncomputable def segT (j : ℕ) (y : ℝ) : ℝ :=
  rr R j * Real.log (clamp y (Yr c ν R Y (j - 1)) (Yr c ν R Y j) / Yr c ν R Y (j - 1))

/-- `ω(y)`. -/
noncomputable def omega (y : ℝ) : ℝ := rr R 1 + ∑ j ∈ Ioc 0 ν, segT c ν R Y j y

variable {c ν R Y}

lemma rr_pos (j : ℕ) : 0 < rr R j := by unfold rr; positivity

lemma Yr_lt (h : IsSlopeData c ν R Y) (j : ℕ) (hj : j < ν) : Yr c ν R Y j < Yr c ν R Y (j + 1) := by
  unfold Yr
  by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true, Nat.zero_add, one_ne_zero, if_false]
    split_ifs with h1
    · exact h.hY1 (by omega)
    · exact h.hr1
  · rw [if_neg hj0, if_pos hj, if_neg (by omega)]
    split_ifs with h1
    · exact_mod_cast h.hY j (by omega) (by omega)
    · have : j = ν - 1 := by omega
      subst this; exact h.hYν (by omega)

lemma Yr_mono (h : IsSlopeData c ν R Y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ν) :
    Yr c ν R Y i ≤ Yr c ν R Y j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact le_trans (ih (by omega) (by omega)) (Yr_lt h j (by omega)).le
    · rw [show i = j + 1 by omega]

lemma Yr_zero : Yr c ν R Y 0 = rr R 1 := by simp [Yr]

lemma Yr_nu (h : IsSlopeData c ν R Y) : Yr c ν R Y ν = 2 * c + 1 := by
  have := h.hν
  unfold Yr; rw [if_neg (by omega), if_neg (by omega)]

lemma Yr_pos (h : IsSlopeData c ν R Y) {j : ℕ} (hj : j ≤ ν) : 0 < Yr c ν R Y j := by
  have := Yr_mono h (Nat.zero_le j) hj
  rw [Yr_zero] at this
  exact lt_of_lt_of_le (rr_pos 1) this

lemma clamp_mono {a b : ℝ} {x y : ℝ} (hxy : x ≤ y) : clamp x a b ≤ clamp y a b := by
  unfold clamp; exact max_le_max le_rfl (min_le_min hxy le_rfl)

lemma clamp_ge (y a b : ℝ) : a ≤ clamp y a b := le_max_left _ _

lemma segT_mono (h : IsSlopeData c ν R Y) {j : ℕ} (hj : j ≤ ν) {x y : ℝ} (hxy : x ≤ y) :
    segT c ν R Y j x ≤ segT c ν R Y j y := by
  unfold segT
  have hp := Yr_pos h (j := j - 1) (by omega)
  apply mul_le_mul_of_nonneg_left _ (rr_pos j).le
  apply Real.log_le_log (div_pos (lt_of_lt_of_le hp (clamp_ge _ _ _)) hp)
  exact div_le_div_of_nonneg_right (clamp_mono hxy) hp.le

/-- `ω` is non-decreasing. -/
lemma omega_mono (h : IsSlopeData c ν R Y) {x y : ℝ} (hxy : x ≤ y) :
    omega c ν R Y x ≤ omega c ν R Y y := by
  unfold omega
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  rw [mem_Ioc] at hj
  exact segT_mono h hj.2 hxy

lemma vv_eq (m : ℕ) : vv c ν R Y m = rr R 1 + ∑ j ∈ Ioc 0 m,
    rr R j * Real.log (Yr c ν R Y j / Yr c ν R Y (j - 1)) := by
  induction m with
  | zero => simp [vv]
  | succ m ih =>
    rw [vv, ih, sum_Ioc_succ_top (Nat.zero_le m), Nat.add_sub_cancel]
    ring

/-- On `[Y_{i-1}, Y_i]`, `ω(y) = v_{i-1} + r_i log(y/Y_{i-1})`. -/
lemma omega_seg (h : IsSlopeData c ν R Y) {i : ℕ} (hi1 : 1 ≤ i) (hiν : i ≤ ν) {y : ℝ}
    (hy1 : Yr c ν R Y (i - 1) ≤ y) (hy2 : y ≤ Yr c ν R Y i) :
    omega c ν R Y y = vv c ν R Y (i - 1) + rr R i * Real.log (y / Yr c ν R Y (i - 1)) := by
  unfold omega
  rw [← sum_Ioc_consecutive _ (Nat.zero_le i) hiν]
  have hlow : ∑ j ∈ Ioc 0 i, segT c ν R Y j y = ∑ j ∈ Ioc 0 (i - 1),
      rr R j * Real.log (Yr c ν R Y j / Yr c ν R Y (j - 1)) +
      rr R i * Real.log (y / Yr c ν R Y (i - 1)) := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [sum_Ioc_succ_top (Nat.zero_le i'), Nat.add_sub_cancel]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [mem_Ioc] at hj
      unfold segT
      congr 2
      unfold clamp
      have h1 : Yr c ν R Y j ≤ y := le_trans (Yr_mono h (by omega) (by omega)) hy1
      have h2 : Yr c ν R Y (j - 1) ≤ Yr c ν R Y j := Yr_mono h (by omega) (by omega)
      rw [min_eq_right h1, max_eq_right h2]
    · unfold segT clamp
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_sub_cancel] at hy1
      rw [min_eq_left hy2, max_eq_right hy1]
  have hhigh : ∑ j ∈ Ioc i ν, segT c ν R Y j y = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_Ioc] at hj
    unfold segT clamp
    have h1 : y ≤ Yr c ν R Y (j - 1) := le_trans hy2 (Yr_mono h (by omega) (by omega))
    have h2 : Yr c ν R Y (j - 1) ≤ Yr c ν R Y j := Yr_mono h (by omega) hj.2
    rw [min_eq_left (le_trans h1 h2), max_eq_left h1, div_self (Yr_pos h (by omega)).ne',
      Real.log_one, mul_zero]
  rw [hlow, hhigh, vv_eq]
  ring

lemma omega_Yr (h : IsSlopeData c ν R Y) {i : ℕ} (hi : i ≤ ν) :
    omega c ν R Y (Yr c ν R Y i) = vv c ν R Y i := by
  by_cases hi0 : i = 0
  · subst hi0
    have := omega_seg h (i := 1) le_rfl h.hν le_rfl (Yr_lt h 0 h.hν).le
    rw [this]; simp [div_self (Yr_pos h (Nat.zero_le ν)).ne', vv]
  · have := omega_seg h (i := i) (by omega) hi (Yr_mono h (by omega) hi) le_rfl
    rw [this]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp [vv]

lemma vv_mono (h : IsSlopeData c ν R Y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ν) :
    vv c ν R Y i ≤ vv c ν R Y j := by
  rw [← omega_Yr h (le_trans hij hj), ← omega_Yr h hj]
  exact omega_mono h (Yr_mono h hij hj)

/-- `φ(y) = y ω(y)/2`. -/
noncomputable def phiS (c : ℝ) (ν : ℕ) (R : ℕ → ℕ) (Y : ℕ → ℤ) (y : ℝ) : ℝ :=
  y * omega c ν R Y y / 2

set_option maxHeartbeats 1000000 in
/-- **Lemma 10.** For every real number `c > 0` and all slope data for `c` with `v_ν ≤ ⌊c⌋`,
every graph `H₂` with `c < v(H₂) < 2c + 1` and `δ(H₂) ≥ ⌊c⌋` has a minor `J` with a vertex `u`
such that the graph `G₀ := J[N_J(u)]` is non-null and satisfies `v(G₀) ≤ V_j` and
`2δ(G₀) - v(G₀) ≥ R̃_j - 1` for some `j ∈ {1, …, ν}`, and such that, for every integer `s ≥ 1`, if
`G₀` has a `K_s` minor, then `H₂` has a `K_{s+1}` minor. -/
theorem lemma_slopes (c : ℝ) (hc : 0 < c) (ν : ℕ) (R : ℕ → ℕ) (Y : ℕ → ℤ)
    (h : IsSlopeData c ν R Y) (hvν : vv c ν R Y ν ≤ ⌊c⌋₊)
    {W : Type u} [Fintype W] (H₂ : SimpleGraph W) [DecidableRel H₂.Adj]
    (hv1 : c < Fintype.card W) (hv2 : (Fintype.card W : ℝ) < 2 * c + 1)
    (hδ : ∀ w, ⌊c⌋₊ ≤ H₂.degree w) :
    ∃ (X : Type u) (_ : Fintype X) (_ : DecidableEq X) (J : SimpleGraph X)
      (_ : DecidableRel J.Adj) (u : X),
      IsMinor J H₂ ∧
      0 < Fintype.card (J.neighborSet u) ∧
      (∃ j, 1 ≤ j ∧ j ≤ ν ∧ (Fintype.card (J.neighborSet u) : ℤ) ≤ VV c ν R Y j ∧
        ∀ w, Rt R Y j - 1 ≤
          2 * ((J.induce (J.neighborSet u)).degree w : ℤ) - Fintype.card (J.neighborSet u)) ∧
      ∀ s, 1 ≤ s → HasKMinor (J.induce (J.neighborSet u)) s → HasKMinor H₂ (s + 1) := by
  classical
  have hν := h.hν
  set r1 := rr R 1 with hr1def
  set n0 : ℕ := R 1 + 1 with hn0def
  have hR1 : 1 ≤ R 1 := h.hR 1 le_rfl hν
  have hr1pos : 0 < r1 := rr_pos 1
  have hn0r : (n0 : ℝ) - 1 < r1 := by simp only [hn0def, hr1def, rr]; push_cast; linarith
  have hn0r' : r1 < n0 := by simp only [hn0def, hr1def, rr]; push_cast; linarith
  -- `ω(y) ≥ r₁` for `y ≥ r₁`
  have hom_ge : ∀ y, r1 ≤ y → r1 ≤ omega c ν R Y y := by
    intro y hy
    have := omega_mono h (show Yr c ν R Y 0 ≤ y by rw [Yr_zero]; exact hy)
    rwa [omega_Yr h (Nat.zero_le ν), vv] at this
  -- `r₁ < v₁ ≤ v_ν ≤ ⌊c⌋`, so `n₀ ≤ ⌊c⌋`
  have hv1r : r1 < vv c ν R Y 1 := by
    simp only [vv, Nat.zero_add]
    have h1 := Yr_lt h 0 hν
    have h0 := Yr_pos h (Nat.zero_le ν)
    have : 0 < Real.log (Yr c ν R Y 1 / Yr c ν R Y 0) :=
      Real.log_pos (by rw [one_lt_div h0]; exact h1)
    have := mul_pos (rr_pos (R := R) 1) this
    rw [hr1def]; linarith
  have hn0c : n0 ≤ ⌊c⌋₊ := by
    have h1 := lt_of_lt_of_le hv1r (le_trans (vv_mono h hν le_rfl) hvν)
    have h2 : ((R 1 : ℕ) : ℝ) < ⌊c⌋₊ := by simp only [hr1def, rr] at h1; linarith
    have : R 1 < ⌊c⌋₊ := by exact_mod_cast h2
    omega
  -- the density function `Φ(n) = ⌈φ(n)⌉`
  set φ := phiS c ν R Y with hφdef
  let Φ : ℕ → ℤ := fun n => ⌈φ n⌉
  have hφmono : ∀ x y : ℝ, r1 ≤ x → x ≤ y → φ x ≤ φ y := by
    intro x y hx hxy
    simp only [hφdef, phiS]
    have h1 := hom_ge x hx
    have h2 := omega_mono h hxy
    have : 0 ≤ x := by linarith
    nlinarith
  have hN := Ntop c
  have hdens : IsDensityFn c n0 Φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro n m h1 h2 h3
      apply Int.ceil_mono
      apply hφmono
      · have : (n0 : ℝ) ≤ n := by exact_mod_cast h1
        linarith
      · exact_mod_cast h2
    · -- `Φ(n₀) ≥ n₀ ω(n₀)/2 > C(n₀, 2)`
      have hom := hom_ge n0 hn0r'.le
      have h2 : ((n0.choose 2 : ℕ) : ℝ) < φ n0 := by
        rw [Nat.cast_choose_two]
        simp only [hφdef, phiS]
        have : (0 : ℝ) < n0 := by positivity
        nlinarith
      show ((n0.choose 2 : ℕ) : ℤ) < ⌈φ n0⌉
      exact Int.cast_lt.mp (lt_of_lt_of_le (by exact_mod_cast h2) (Int.le_ceil _))
    · intro n hn1 hn2
      apply Int.ceil_mono
      have hn : (n : ℝ) < 2 * c + 1 := (lt_iff_le_Ntop hc n).mpr hn2
      have hom : omega c ν R Y n ≤ ⌊c⌋₊ := by
        refine le_trans (omega_mono h (show (n : ℝ) ≤ Yr c ν R Y ν by rw [Yr_nu h]; exact hn.le)) ?_
        rw [omega_Yr h le_rfl]; exact hvν
      simp only [hφdef, phiS]
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
  -- Lemma 4
  obtain ⟨X, instX, instEqX, J, instAdj, u, hJ, hn1, hnN, hΦn, hG₀ne, hG₀V, hG₀δ, hK⟩ :=
    lemma_red2 c hc n0 (by omega) hn0c Φ hdens H₂ hv1 hv2 hδ
  set n := Fintype.card X with hndef
  have hnR : (n : ℝ) < 2 * c + 1 := (lt_iff_le_Ntop hc n).mpr hnN
  have hn3 : 3 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  -- the least `j` with `n ≤ Y_j`
  have hex : ∃ j, 1 ≤ j ∧ (n : ℝ) ≤ Yr c ν R Y j := ⟨ν, hν, by rw [Yr_nu h]; exact hnR.le⟩
  let j := Nat.find hex
  have hj : 1 ≤ j ∧ (n : ℝ) ≤ Yr c ν R Y j := Nat.find_spec hex
  have hjν : j ≤ ν := Nat.find_min' hex ⟨hν, by rw [Yr_nu h]; exact hnR.le⟩
  -- `n - 1 ≥ Y'_{j-1}` and `[n-1, n] ⊆ [Y_{j-1}, Y_j]`
  have hYp : ((Yp R Y (j - 1) : ℤ) : ℝ) ≤ (n : ℝ) - 1 ∧ Yr c ν R Y (j - 1) ≤ (n : ℝ) - 1 := by
    by_cases hj1 : j = 1
    · rw [hj1]
      simp only [Nat.sub_self, Yp, if_true, Yr_zero]
      have : ((n0 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn1
      push_cast at this ⊢
      constructor
      · simp only [hn0def] at this; push_cast at this; linarith
      · simp only [hr1def] at hn0r'; linarith
    · have hmin := Nat.find_min hex (show j - 1 < j by omega)
      push Not at hmin
      have hlt := hmin (by omega)
      have hYeq : Yr c ν R Y (j - 1) = ((Y (j - 1) : ℤ) : ℝ) := by
        unfold Yr; rw [if_neg (by omega), if_pos (by omega)]
      rw [hYeq] at hlt ⊢
      have hint : Y (j - 1) < (n : ℤ) := by exact_mod_cast hlt
      have : ((Y (j - 1) : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) - 1 := by
        have : Y (j - 1) ≤ (n : ℤ) - 1 := by omega
        exact_mod_cast this
      simp only [Yp, if_neg (show j - 1 ≠ 0 by omega)]
      push_cast at this ⊢
      exact ⟨this, this⟩
  have hYp0 : (0 : ℝ) < ((Yp R Y (j - 1) : ℤ) : ℝ) := by
    by_cases hj1 : j = 1
    · rw [hj1]; simp only [Nat.sub_self, Yp, if_true]; push_cast; positivity
    · have := Yr_pos h (j := j - 1) (by omega)
      have hYeq : Yr c ν R Y (j - 1) = ((Y (j - 1) : ℤ) : ℝ) := by
        unfold Yr; rw [if_neg (by omega), if_pos (by omega)]
      simp only [Yp, if_neg (show j - 1 ≠ 0 by omega)]
      rw [← hYeq]; exact this
  have hωn : omega c ν R Y n = vv c ν R Y (j - 1) + rr R j * Real.log (n / Yr c ν R Y (j - 1)) :=
    omega_seg h hj.1 hjν (by linarith [hYp.2]) hj.2
  have hωn1 : omega c ν R Y ((n : ℝ) - 1) =
      vv c ν R Y (j - 1) + rr R j * Real.log (((n : ℝ) - 1) / Yr c ν R Y (j - 1)) :=
    omega_seg h hj.1 hjν hYp.2 (by linarith [hj.2])
  have hYj0 := Yr_pos h (j := j - 1) (by omega)
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hdiff : omega c ν R Y n - omega c ν R Y ((n : ℝ) - 1) = rr R j * Real.log (n / ((n : ℝ) - 1)) := by
    rw [hωn, hωn1, Real.log_div hnpos.ne' hYj0.ne', Real.log_div hn1pos.ne' hYj0.ne',
      Real.log_div hnpos.ne' hn1pos.ne']
    ring
  have hωvj : omega c ν R Y n ≤ vv c ν R Y j := by
    rw [← omega_Yr h hjν]; exact omega_mono h hj.2
  refine ⟨X, instX, instEqX, J, instAdj, u, hJ, hG₀ne, ⟨j, hj.1, hjν, ?_, ?_⟩, hK⟩
  · -- `V(n) ≤ 2Φ(n)/n < ω(n) + 2/n ≤ v_j + 2/3`
    refine le_trans hG₀V ?_
    unfold Vfn VV
    have hV : (⌊(2 * ((Φ n : ℤ) : ℝ)) / n⌋ : ℝ) < vv c ν R Y j + 2 / 3 := by
      refine lt_of_le_of_lt (Int.floor_le _) ?_
      have hΦlt : ((Φ n : ℤ) : ℝ) < φ n + 1 := Int.ceil_lt_add_one _
      have h1 : (2 * ((Φ n : ℤ) : ℝ)) / n < (2 * φ n + 2) / n := by
        apply div_lt_div_of_pos_right _ hnpos; linarith
      have h2 : (2 * φ n + 2) / n = omega c ν R Y n + 2 / n := by
        simp only [hφdef, phiS]; field_simp
      have h3 : (2 : ℝ) / n ≤ 2 / 3 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); exact_mod_cast hn3
      linarith
    have : ⌊(2 * ((Φ n : ℤ) : ℝ)) / n⌋ < ⌈vv c ν R Y j + 2 / 3⌉ :=
      Int.cast_lt.mp (lt_of_lt_of_le hV (Int.le_ceil _))
    omega
  · -- `2D(n) - V(n) > r_j (n-1) log(n/(n-1)) - 2 ≥ r_j (1 - 1/(2Y'_{j-1})) - 2`
    intro w
    have hδw := hG₀δ w
    have hcard := hG₀V
    have hkey : (Rt R Y j : ℝ) - 2 < 2 * (Dfn Φ n : ℝ) - (Vfn Φ n : ℝ) := by
      have hVle : (Vfn Φ n : ℝ) ≤ 2 * ((Φ n : ℤ) : ℝ) / n := Int.floor_le _
      have hΦge : φ n ≤ ((Φ n : ℤ) : ℝ) := Int.le_ceil _
      have hΦ1 : ((Φ (n - 1) : ℤ) : ℝ) < φ ((n - 1 : ℕ) : ℝ) + 1 := Int.ceil_lt_add_one _
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hcast] at hΦ1
      have hD : (Dfn Φ n : ℝ) = ((Φ n : ℤ) : ℝ) - ((Φ (n - 1) : ℤ) : ℝ) := by
        unfold Dfn; push_cast; ring
      -- `2Φ(n)(n-1)/n - 2Φ(n-1) > 2φ(n)(n-1)/n - 2φ(n-1) - 2 = (n-1)(ω(n) - ω(n-1)) - 2`
      have hstep : 2 * φ n * (((n : ℝ) - 1) / n) - 2 * φ ((n : ℝ) - 1) - 2 <
          2 * (Dfn Φ n : ℝ) - (Vfn Φ n : ℝ) := by
        rw [hD]
        have : 2 * ((Φ n : ℤ) : ℝ) / n = 2 * ((Φ n : ℤ) : ℝ) - 2 * ((Φ n : ℤ) : ℝ) * (((n : ℝ) - 1) / n) := by
          field_simp; ring
        have hfac : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg hn1pos.le hnpos.le
        nlinarith
      have hident : 2 * φ n * (((n : ℝ) - 1) / n) - 2 * φ ((n : ℝ) - 1) =
          ((n : ℝ) - 1) * (omega c ν R Y n - omega c ν R Y ((n : ℝ) - 1)) := by
        simp only [hφdef, phiS]; field_simp
      rw [hident, hdiff] at hstep
      -- `(n-1) log(n/(n-1)) ≥ 1 - 1/(2(n-1)) ≥ 1 - 1/(2Y'_{j-1})`
      have hlog : 1 - 1 / (2 * ((n : ℝ) - 1)) ≤ ((n : ℝ) - 1) * Real.log (n / ((n : ℝ) - 1)) := by
        have h1 := log_one_add_ge (y := 1 / ((n : ℝ) - 1)) (by positivity)
        have heq : 1 + 1 / ((n : ℝ) - 1) = n / ((n : ℝ) - 1) := by field_simp; ring
        rw [heq] at h1
        have := mul_le_mul_of_nonneg_left h1 hn1pos.le
        have h2 : ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1) - (1 / ((n : ℝ) - 1)) ^ 2 / 2) =
            1 - 1 / (2 * ((n : ℝ) - 1)) := by field_simp
        linarith
      have hY' : 1 - 1 / (2 * ((Yp R Y (j - 1) : ℤ) : ℝ)) ≤ 1 - 1 / (2 * ((n : ℝ) - 1)) := by
        have : 1 / (2 * ((n : ℝ) - 1)) ≤ 1 / (2 * ((Yp R Y (j - 1) : ℤ) : ℝ)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith [hYp.1]
        linarith
      have hRt : (Rt R Y j : ℝ) ≤ rr R j * (1 - 1 / (2 * ((Yp R Y (j - 1) : ℤ) : ℝ))) := Int.floor_le _
      have hr := rr_pos (R := R) j
      have : rr R j * (1 - 1 / (2 * ((Yp R Y (j - 1) : ℤ) : ℝ))) ≤
          rr R j * (((n : ℝ) - 1) * Real.log (n / ((n : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left (le_trans hY' hlog) hr.le
      nlinarith
    have hkey' : Rt R Y j - 2 < 2 * Dfn Φ n - Vfn Φ n := by exact_mod_cast hkey
    omega

end Slopes

end KtMinor45
