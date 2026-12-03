import HadwigerConstant.WoodExtremal.Vendor.Assembly
import HadwigerConstant.WoodExtremal.Vendor.Slopes

/-!
# Lemma 11 (threshold sequences)

Section 4 of the paper.  For integers `V` and `R ≥ 1` with `h := (V - R - 1)/2 > 0`,
`π_lo = h/V` and `π_hi = h/(V - R)`.  Threshold data: `P ≥ 1`, integers `2 ≤ κ₁ < ⋯ < κ_P`
and reals `π_lo = b₀ < b₁ < ⋯ < b_P = π_hi`.  `p(π)` is the least `p ∈ {1, …, P}` with
`π ≤ b_p`, and `μ(π) = κ_{p(π)} + 1 + ⌊κ_{p(π)} π⌋`.  The threshold sequence: `S₀ = 0`,
`π_i = h/(V - S_{i-1})`, `k_i = κ_{p(π_i)}`, `S_i = S_{i-1} + μ(π_i)`.  Also
`M_p = κ_p + 1 + ⌊κ_p b_{p-1}⌋`, `η_{qp} = (κ_q - 1)κ_p`, the numbers `A_p`, and
`𝒩 = h ∫_{π_lo}^{π_hi} dπ/(π² μ(π))`.

The floors are of non-negative numbers and are written with `⌊·⌋₊`.  In the proof, the
integral `∫_{S_{a-1}}^{S_a} F_q(S) dS` is replaced by the equivalent elementary bound
`π_a^η (S_a - S_{a-1}) ≤ h (π_{a+1}^{η-1} - π_a^{η-1})/(η - 1)`, and the sums over the positions of
one phase are telescoped with a monotone potential.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

/-- `n x^{n-1} (y - x) ≤ y^n - x^n` for `0 ≤ x ≤ y`. -/
lemma pow_sub_pow_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (n : ℝ) * x ^ (n - 1) * (y - x) ≤ y ^ n - x ^ n := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  calc (n : ℝ) * x ^ (n - 1) = ∑ i ∈ range n, x ^ i * x ^ (n - 1 - i) := by
        rw [Finset.sum_congr rfl (g := fun _ => x ^ (n - 1))]
        · simp
        · intro i hi; rw [mem_range] at hi; rw [← pow_add]; congr 1; omega
    _ ≤ ∑ i ∈ range n, y ^ i * x ^ (n - 1 - i) := by
        apply sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy i) (pow_nonneg hx _)

section Threshold

variable (V R : ℤ) (P : ℕ) (κ : ℕ → ℕ) (b : ℕ → ℝ)

/-- `h = (V - R - 1)/2`. -/
noncomputable def hT : ℝ := ((V : ℝ) - R - 1) / 2

/-- `π_lo = h/V`. -/
noncomputable def piLo : ℝ := hT V R / V

/-- `π_hi = h/(V - R)`. -/
noncomputable def piHi : ℝ := hT V R / ((V : ℝ) - R)

/-- Threshold data for `V` and `R`. -/
structure IsThresholdData : Prop where
  hP : 1 ≤ P
  hκ1 : 2 ≤ κ 1
  hκ : ∀ p, 1 ≤ p → p < P → κ p < κ (p + 1)
  hb0 : b 0 = piLo V R
  hbP : b P = piHi V R
  hb : ∀ p, p < P → b p < b (p + 1)

lemma exists_phase (π : ℝ) : ∃ p, 1 ≤ p ∧ (π ≤ b p ∨ P ≤ p) := ⟨P + 1, by omega, Or.inr (by omega)⟩

/-- `p(π)`: the least `p ≥ 1` with `π ≤ b_p` (or `p = P`). -/
noncomputable def phase (π : ℝ) : ℕ := Nat.find (exists_phase P b π)

/-- `μ(π) = κ_{p(π)} + 1 + ⌊κ_{p(π)} π⌋`. -/
noncomputable def muT (π : ℝ) : ℕ := κ (phase P b π) + 1 + ⌊(κ (phase P b π) : ℝ) * π⌋₊

/-- `M_p = κ_p + 1 + ⌊κ_p b_{p-1}⌋`. -/
noncomputable def MT (p : ℕ) : ℕ := κ p + 1 + ⌊(κ p : ℝ) * b (p - 1)⌋₊

/-- `η_{qp} = (κ_q - 1) κ_p`. -/
def etaT (q p : ℕ) : ℕ := (κ q - 1) * κ p

/-- `A_p`. -/
noncomputable def AT (p : ℕ) : ℝ :=
  b p ^ κ p * (∑ q ∈ Icc 1 p, (1 + 1 / (κ q : ℝ)) ^ κ p *
      (hT V R * (b q ^ (etaT κ q p - 1) - b (q - 1) ^ (etaT κ q p - 1)) /
        (((etaT κ q p : ℝ) - 1) * MT κ b q)) +
    ∑ q ∈ Ico 1 p, (1 + 1 / (κ q : ℝ)) ^ κ p * b q ^ etaT κ q p)

/-- `𝒩 = h ∫_{π_lo}^{π_hi} dπ/(π² μ(π))`. -/
noncomputable def NT : ℝ :=
  hT V R * ∫ π in piLo V R..piHi V R, 1 / (π ^ 2 * (muT P κ b π : ℝ))

/-- The threshold sequence: `S_i`. -/
noncomputable def seqS : ℕ → ℕ
  | 0 => 0
  | i + 1 => seqS i + muT P κ b (hT V R / ((V : ℝ) - seqS i))

/-- `π_i = h/(V - S_{i-1})`. -/
noncomputable def piT (i : ℕ) : ℝ := hT V R / ((V : ℝ) - seqS V R P κ b (i - 1))

/-- `k_i = κ_{p(π_i)}`. -/
noncomputable def kT (i : ℕ) : ℕ := κ (phase P b (piT V R P κ b i))

/-- The canonical costs `L_i = μ(π_i)`. -/
noncomputable def LT (i : ℕ) : ℕ := muT P κ b (piT V R P κ b i)

variable {V R P κ b}

/-! ## Properties of the phases and of `μ` -/

lemma phase_spec (π : ℝ) : 1 ≤ phase P b π ∧ (π ≤ b (phase P b π) ∨ P ≤ phase P b π) :=
  Nat.find_spec (exists_phase P b π)

lemma phase_le (h : IsThresholdData V R P κ b) (π : ℝ) : phase P b π ≤ P :=
  Nat.find_min' (exists_phase P b π) ⟨h.hP, Or.inr le_rfl⟩

lemma phase_min (π : ℝ) {p : ℕ} (hp : p < phase P b π) (hp1 : 1 ≤ p) : b p < π ∧ p < P := by
  have := Nat.find_min (exists_phase P b π) hp
  push Not at this
  have h2 := this hp1
  exact ⟨h2.1, h2.2⟩

lemma b_mono (h : IsThresholdData V R P κ b) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ P) : b p ≤ b q := by
  induction q with
  | zero => rw [Nat.le_zero.mp hpq]
  | succ q ih =>
    rcases Nat.lt_or_ge p (q + 1) with h' | h'
    · exact le_trans (ih (by omega) (by omega)) (h.hb q (by omega)).le
    · rw [show p = q + 1 by omega]

lemma κ_mono (h : IsThresholdData V R P κ b) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ P) :
    κ p ≤ κ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_ge p (q + 1) with h' | h'
    · exact le_trans (ih (by omega) (by omega)) (h.hκ q (by omega) (by omega)).le
    · rw [show p = q + 1 by omega]

lemma κ_ge_two (h : IsThresholdData V R P κ b) {p : ℕ} (hp : 1 ≤ p) (hpP : p ≤ P) : 2 ≤ κ p :=
  le_trans h.hκ1 (κ_mono h le_rfl hp hpP)

/-- If `π ≤ π_hi`, then `π ≤ b_{p(π)}`. -/
lemma le_b_phase (h : IsThresholdData V R P κ b) {π : ℝ} (hπ : π ≤ piHi V R) :
    π ≤ b (phase P b π) := by
  rcases (phase_spec (P := P) (b := b) π).2 with h1 | h1
  · exact h1
  · rw [show phase P b π = P from le_antisymm (phase_le h π) h1, h.hbP]; exact hπ

/-- If `π ≥ π_lo`, then `π ≥ b_{p(π) - 1}`. -/
lemma b_phase_sub_le (h : IsThresholdData V R P κ b) {π : ℝ} (hπ : piLo V R ≤ π) :
    b (phase P b π - 1) ≤ π := by
  have h1 := (phase_spec (P := P) (b := b) π).1
  by_cases h2 : phase P b π = 1
  · rw [h2, Nat.sub_self, h.hb0]; exact hπ
  · have h3 : phase P b π - 1 < phase P b π := by omega
    exact (phase_min (P := P) (b := b) π h3 (by omega)).1.le

lemma phase_mono {π π' : ℝ} (hle : π ≤ π') : phase P b π ≤ phase P b π' := by
  apply Nat.find_min' (exists_phase P b π)
  obtain ⟨h1, h2⟩ := phase_spec (P := P) (b := b) π'
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | h2
  · exact Or.inl (le_trans hle h2)
  · exact Or.inr h2

lemma muT_mono (h : IsThresholdData V R P κ b) {π π' : ℝ} (h0 : 0 ≤ π) (hle : π ≤ π') :
    muT P κ b π ≤ muT P κ b π' := by
  unfold muT
  have hp := phase_mono (P := P) (b := b) hle
  have hκ := κ_mono h (phase_spec (P := P) (b := b) π).1 hp (phase_le h π')
  have : ⌊(κ (phase P b π) : ℝ) * π⌋₊ ≤ ⌊(κ (phase P b π') : ℝ) * π'⌋₊ := by
    apply Nat.floor_le_floor
    apply mul_le_mul (by exact_mod_cast hκ) hle h0 (by positivity)
  omega

lemma one_le_muT (π : ℝ) : 1 ≤ muT P κ b π := by unfold muT; omega

/-- `μ(π) = ℓ_{k}(π)` for `k = κ_{p(π)} ≥ 2`. -/
lemma muT_eq_ellR (h : IsThresholdData V R P κ b) {π : ℝ} (h0 : 0 ≤ π) :
    ((muT P κ b π : ℕ) : ℤ) = ellR (κ (phase P b π)) π := by
  have h2 := κ_ge_two h (phase_spec (P := P) (b := b) π).1 (phase_le h π)
  unfold muT ellR
  rw [if_neg (by omega)]
  push_cast
  rw [Int.natCast_floor_eq_floor (by positivity)]

/-! ## Basic facts on `h`, `π_lo`, `π_hi` -/

lemma hT_pos (hVR : 2 ≤ V - R) : 0 < hT V R := by
  unfold hT
  have : (2 : ℝ) ≤ V - R := by exact_mod_cast hVR
  linarith

lemma piHi_lt_half (hR : 1 ≤ R) (hVR : 2 ≤ V - R) : piHi V R < 1 / 2 := by
  unfold piHi hT
  have : (2 : ℝ) ≤ V - R := by exact_mod_cast hVR
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- `π(S) = h/(V - S)` is non-decreasing in `S < V`. -/
lemma piS_mono (hVR : 2 ≤ V - R) {S S' : ℝ} (hSS' : S ≤ S') (hS' : S' < V) :
    hT V R / ((V : ℝ) - S) ≤ hT V R / ((V : ℝ) - S') :=
  div_le_div_of_nonneg_left (hT_pos hVR).le (by linarith) (by linarith)

/-! ## The integral `𝒩` -/

/-- The integrand `1/(π² μ(π))`. -/
noncomputable def fT (P : ℕ) (κ : ℕ → ℕ) (b : ℕ → ℝ) (π : ℝ) : ℝ := 1 / (π ^ 2 * (muT P κ b π : ℝ))

lemma fT_anti (h : IsThresholdData V R P κ b) : AntitoneOn (fT P κ b) (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold fT
  have hx' : (0 : ℝ) < x := hx
  have hmx : (1 : ℝ) ≤ muT P κ b x := by exact_mod_cast one_le_muT x
  have hmy : (muT P κ b x : ℝ) ≤ muT P κ b y := by exact_mod_cast muT_mono h hx'.le hxy
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul (pow_le_pow_left₀ hx'.le hxy 2) hmy (by positivity) (by positivity)

lemma fT_intervalIntegrable (h : IsThresholdData V R P κ b) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fT P κ b) MeasureTheory.volume x y := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  exact (fT_anti h).mono (fun z hz => lt_of_lt_of_le hx hz.1)

/-- `h ∫_x^y dπ/(π² μ(π)) ≤ h (1/x - 1/y)/μ(x)` for `0 < x ≤ y`. -/
lemma integral_piece_le (h : IsThresholdData V R P κ b) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (∫ π in x..y, fT P κ b π) ≤ (1 / x - 1 / y) / (muT P κ b x : ℝ) := by
  have hmx : (0 : ℝ) < muT P κ b x := by exact_mod_cast (show 0 < muT P κ b x by
    have := one_le_muT (P := P) (κ := κ) (b := b) x; omega)
  have hcont : IntervalIntegrable (fun π : ℝ => π ^ (-2 : ℤ) / (muT P κ b x : ℝ))
      MeasureTheory.volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    intro z hz
    have : 0 < z := lt_of_lt_of_le hx hz.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    exact continuousAt_zpow₀ _ _ (Or.inl this.ne')
  calc (∫ π in x..y, fT P κ b π) ≤ ∫ π in x..y, π ^ (-2 : ℤ) / (muT P κ b x : ℝ) := by
        apply intervalIntegral.integral_mono_on hxy (fT_intervalIntegrable h hx hxy) hcont
        intro z hz
        have hz0 : 0 < z := lt_of_lt_of_le hx hz.1
        unfold fT
        have hmz : (muT P κ b x : ℝ) ≤ muT P κ b z := by exact_mod_cast muT_mono h hx.le hz.1
        rw [zpow_neg, zpow_ofNat, show (z ^ 2)⁻¹ / (muT P κ b x : ℝ) = 1 / (z ^ 2 * muT P κ b x) by
          field_simp]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hmz (by positivity))
    _ = (1 / x - 1 / y) / (muT P κ b x : ℝ) := by
        rw [intervalIntegral.integral_div, integral_zpow (Or.inr ⟨by norm_num, by
          rw [Set.uIcc_of_le hxy]; intro h0; exact absurd (lt_of_lt_of_le hx h0.1) (lt_irrefl 0)⟩)]
        have hy : 0 < y := lt_of_lt_of_le hx hxy
        norm_num
        field_simp
        ring

/-! ## The threshold sequence -/

lemma S_LT_eq (i : ℕ) : S (LT V R P κ b) i = seqS V R P κ b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [S, ih, seqS]; rfl

lemma pi_LT_eq (i : ℕ) : pi V R (LT V R P κ b) i = piT V R P κ b i := by
  unfold pi piT hT
  rw [S_LT_eq, div_div]

lemma seqS_succ (i : ℕ) : seqS V R P κ b (i + 1) = seqS V R P κ b i + LT V R P κ b (i + 1) := by
  rw [seqS]; rfl

lemma seqS_mono {i j : ℕ} (hij : i ≤ j) : seqS V R P κ b i ≤ seqS V R P κ b j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [seqS]; omega
    · rw [show i = j + 1 by omega]

/-- If `S_{i-1} ≤ R`, then `π_lo ≤ π_i ≤ π_hi`. -/
lemma piT_bounds (hVR : 2 ≤ V - R) (hR : 1 ≤ R) {i : ℕ} (hS : (seqS V R P κ b (i - 1) : ℤ) ≤ R) :
    piLo V R ≤ piT V R P κ b i ∧ piT V R P κ b i ≤ piHi V R := by
  have hS' : ((seqS V R P κ b (i - 1) : ℕ) : ℝ) ≤ R := by exact_mod_cast hS
  have hRV : (R : ℝ) + 2 ≤ V := by
    have : (R : ℤ) + 2 ≤ V := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (seqS V R P κ b (i - 1) : ℕ) := by positivity
  constructor
  · unfold piLo piT
    have := piS_mono (V := V) (R := R) hVR h0 (by linarith)
    simpa using this
  · unfold piHi piT
    exact piS_mono hVR hS' (by linarith)

lemma piT_pos (hVR : 2 ≤ V - R) (hR : 1 ≤ R) {i : ℕ} (hS : (seqS V R P κ b (i - 1) : ℤ) ≤ R) :
    0 < piT V R P κ b i := by
  have := (piT_bounds hVR hR hS).1
  refine lt_of_lt_of_le ?_ this
  unfold piLo
  have hV : (0 : ℝ) < V := by
    have : (0 : ℤ) < V := by omega
    exact_mod_cast this
  exact div_pos (hT_pos hVR) hV

lemma piT_mono (hVR : 2 ≤ V - R) {i j : ℕ} (hij : i ≤ j)
    (hS : (seqS V R P κ b (j - 1) : ℤ) ≤ R) : piT V R P κ b i ≤ piT V R P κ b j := by
  unfold piT
  have h1 : ((seqS V R P κ b (i - 1) : ℕ) : ℝ) ≤ seqS V R P κ b (j - 1) := by
    exact_mod_cast seqS_mono (by omega)
  have h2 : ((seqS V R P κ b (j - 1) : ℕ) : ℝ) < V := by
    have : ((seqS V R P κ b (j - 1) : ℕ) : ℤ) < V := by omega
    exact_mod_cast this
  exact piS_mono hVR h1 h2

/-- `h (1/π_i - 1/π_{i+1}) = S_i - S_{i-1} = μ(π_i)`. -/
lemma piT_diff (hVR : 2 ≤ V - R) (i : ℕ) (hi : 1 ≤ i) :
    hT V R * (1 / piT V R P κ b i - 1 / piT V R P κ b (i + 1)) = (LT V R P κ b i : ℝ) := by
  have hh := (hT_pos (V := V) (R := R) hVR).ne'
  unfold piT
  rw [Nat.add_sub_cancel, one_div_div, one_div_div,
    show seqS V R P κ b i = seqS V R P κ b (i - 1) + LT V R P κ b i by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [seqS_succ]; rfl]
  push_cast
  field_simp
  ring

/-! ## Part 1: positions `1, …, m` are defined and `S_m ≤ R` -/

theorem threshold_cost (hR : 1 ≤ R) (hVR : 2 ≤ V - R) (h : IsThresholdData V R P κ b) (m : ℕ)
    (hN : (m : ℝ) < NT V R P κ b) : (seqS V R P κ b m : ℤ) ≤ R := by
  by_contra hcon
  push Not at hcon
  -- the least `i` with `S_i > R`
  have hex : ∃ i, R < (seqS V R P κ b i : ℤ) := ⟨m, hcon⟩
  set i := Nat.find hex with hidef
  have hi : R < (seqS V R P κ b i : ℤ) := Nat.find_spec hex
  have him : i ≤ m := Nat.find_min' hex hcon
  have hi1 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    rw [this] at hi; simp [seqS] at hi; omega
  have hbefore : ∀ a, a < i → (seqS V R P κ b a : ℤ) ≤ R := by
    intro a ha
    have := Nat.find_min hex ha
    push Not at this
    exact this
  have hhT := hT_pos (V := V) (R := R) hVR
  -- `h ∫_{π_1}^{π_a} f ≤ a - 1` for `1 ≤ a ≤ i`
  have hpos : ∀ a, a ≤ i → 0 < piT V R P κ b a := fun a ha =>
    piT_pos hVR hR (hbefore (a - 1) (by omega))
  have hstep : ∀ a, 1 ≤ a → a ≤ i →
      hT V R * (∫ π in piT V R P κ b 1..piT V R P κ b a, fT P κ b π) ≤ (a : ℝ) - 1 := by
    intro a ha1 hai
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases ha0 : a = 0
      · subst ha0; simp
      have ih' := ih (by omega) (by omega)
      have hmono1 := piT_mono (P := P) (κ := κ) (b := b) hVR (show 1 ≤ a by omega)
        (hbefore (a - 1) (by omega))
      have hmono2 := piT_mono (P := P) (κ := κ) (b := b) hVR (show a ≤ a + 1 by omega)
        (by rw [Nat.add_sub_cancel]; exact hbefore a (by omega))
      have hp1 := hpos 1 (by omega)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (fT_intervalIntegrable h hp1 hmono1)
        (fT_intervalIntegrable h (hpos a (by omega)) hmono2), mul_add]
      have hpiece := integral_piece_le h (hpos a (by omega)) hmono2
      have hdiff := piT_diff (P := P) (κ := κ) (b := b) hVR a (by omega)
      have hmu : (0 : ℝ) < LT V R P κ b a := by
        exact_mod_cast (show 0 < LT V R P κ b a by
          have := one_le_muT (P := P) (κ := κ) (b := b) (piT V R P κ b a); unfold LT; omega)
      have : hT V R * (∫ π in piT V R P κ b a..piT V R P κ b (a + 1), fT P κ b π) ≤ 1 := by
        calc _ ≤ hT V R * ((1 / piT V R P κ b a - 1 / piT V R P κ b (a + 1)) /
              (muT P κ b (piT V R P κ b a) : ℝ)) := mul_le_mul_of_nonneg_left hpiece hhT.le
          _ = 1 := by
              rw [← mul_div_assoc, hdiff]
              unfold LT at hmu ⊢
              rw [div_self hmu.ne']
      push_cast
      linarith
  -- the last piece: `h ∫_{π_i}^{π_hi} f < 1`
  have hlast : hT V R * (∫ π in piT V R P κ b i..piHi V R, fT P κ b π) ≤ 1 := by
    have hb := piT_bounds (P := P) (κ := κ) (b := b) hVR hR (hbefore (i - 1) (by omega))
    have hpiece := integral_piece_le h (hpos i le_rfl) hb.2
    have hSi : seqS V R P κ b i = seqS V R P κ b (i - 1) + LT V R P κ b i := by
      have := seqS_succ (V := V) (R := R) (P := P) (κ := κ) (b := b) (i - 1)
      rwa [Nat.sub_add_cancel hi1] at this
    have hmu : (0 : ℝ) < LT V R P κ b i := by
      exact_mod_cast (show 0 < LT V R P κ b i by
        have := one_le_muT (P := P) (κ := κ) (b := b) (piT V R P κ b i); unfold LT; omega)
    have hdiff : hT V R * (1 / piT V R P κ b i - 1 / piHi V R) =
        (R : ℝ) - seqS V R P κ b (i - 1) := by
      unfold piT piHi
      rw [one_div_div, one_div_div]
      field_simp
      ring
    have hlt : (R : ℝ) - seqS V R P κ b (i - 1) ≤ LT V R P κ b i := by
      have : (R : ℤ) - seqS V R P κ b (i - 1) ≤ LT V R P κ b i := by rw [hSi] at hi; push_cast at hi; omega
      exact_mod_cast this
    calc _ ≤ hT V R * ((1 / piT V R P κ b i - 1 / piHi V R) / (muT P κ b (piT V R P κ b i) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpiece hhT.le
      _ = ((R : ℝ) - seqS V R P κ b (i - 1)) / (LT V R P κ b i : ℝ) := by
          rw [← mul_div_assoc, hdiff]; rfl
      _ ≤ 1 := by rw [div_le_one hmu]; exact hlt
  -- so `𝒩 ≤ i ≤ m`
  have hπ1 : piT V R P κ b 1 = piLo V R := by unfold piT piLo; simp [seqS]
  have hb := piT_bounds (P := P) (κ := κ) (b := b) hVR hR (hbefore (i - 1) (by omega))
  have hmono1 := piT_mono (P := P) (κ := κ) (b := b) hVR (show 1 ≤ i by omega)
    (hbefore (i - 1) (by omega))
  have hsplit : NT V R P κ b = hT V R * (∫ π in piT V R P κ b 1..piT V R P κ b i, fT P κ b π) +
      hT V R * (∫ π in piT V R P κ b i..piHi V R, fT P κ b π) := by
    unfold NT
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (fT_intervalIntegrable h (hpos 1 (by omega)) hmono1)
      (fT_intervalIntegrable h (hpos i le_rfl) hb.2), hπ1]
    rfl
  have h1 := hstep i hi1 le_rfl
  have hmR : (i : ℝ) ≤ m := by exact_mod_cast him
  linarith

/-! ## Part 2: condition (2) -/

/-- The `q`-th term of the potential (for the phase `p` of the current position). -/
noncomputable def potT (V R : ℤ) (κ : ℕ → ℕ) (b : ℕ → ℝ) (p q : ℕ) (x : ℝ) : ℝ :=
  (1 + 1 / (κ q : ℝ)) ^ κ p *
    (hT V R * (clamp x (b (q - 1)) (b q) ^ (etaT κ q p - 1) - b (q - 1) ^ (etaT κ q p - 1)) /
      (((etaT κ q p : ℝ) - 1) * MT κ b q))

/-- The potential. -/
noncomputable def Pot (V R : ℤ) (κ : ℕ → ℕ) (b : ℕ → ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 p, potT V R κ b p q x

section Part2

variable (hR : 1 ≤ R) (hVR : 2 ≤ V - R) (h : IsThresholdData V R P κ b)
include hR hVR h

lemma b_pos {q : ℕ} (hq : q ≤ P) : 0 < b q := by
  have h0 : 0 < b 0 := by
    rw [h.hb0]; unfold piLo
    have hV : (0 : ℝ) < V := by
      have : (0 : ℤ) < V := by omega
      exact_mod_cast this
    exact div_pos (hT_pos hVR) hV
  exact lt_of_lt_of_le h0 (b_mono h (Nat.zero_le q) hq)

lemma etaT_ge {q p : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ P) : 2 ≤ etaT κ q p := by
  unfold etaT
  have h1 := κ_ge_two h hq (le_trans hqp hp)
  have h2 := κ_ge_two h (le_trans hq hqp) hp
  have : 1 ≤ κ q - 1 := by omega
  nlinarith

omit hR hVR h in
lemma MT_pos (q : ℕ) : (0 : ℝ) < MT κ b q := by
  unfold MT; positivity

lemma potT_den_pos {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ P) :
    0 < ((etaT κ q p : ℝ) - 1) * MT κ b q := by
  have he := etaT_ge hR hVR h hq hqp hp
  have : (2 : ℝ) ≤ etaT κ q p := by exact_mod_cast he
  have := MT_pos (κ := κ) (b := b) q
  nlinarith

lemma potT_mono {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ P) {x y : ℝ} (hxy : x ≤ y) :
    potT V R κ b p q x ≤ potT V R κ b p q y := by
  unfold potT
  have hb0 := b_pos hR hVR h (q := q - 1) (by omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (potT_den_pos hR hVR h hq hqp hp).le
  apply mul_le_mul_of_nonneg_left _ (hT_pos hVR).le
  have h1 : b (q - 1) ≤ clamp x (b (q - 1)) (b q) := clamp_ge _ _ _
  have := pow_le_pow_left₀ (le_trans hb0.le h1) (clamp_mono (a := b (q - 1)) (b := b q) hxy)
    (etaT κ q p - 1)
  linarith

lemma potT_nonneg {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ P) (x : ℝ) :
    0 ≤ potT V R κ b p q x := by
  unfold potT
  have hb0 := b_pos hR hVR h (q := q - 1) (by omega)
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (potT_den_pos hR hVR h hq hqp hp).le
  apply mul_nonneg (hT_pos hVR).le
  have := pow_le_pow_left₀ hb0.le (clamp_ge x (b (q - 1)) (b q)) (etaT κ q p - 1)
  linarith

lemma Pot_mono {p : ℕ} (hp : p ≤ P) {x y : ℝ} (hxy : x ≤ y) :
    Pot V R κ b p x ≤ Pot V R κ b p y := by
  apply sum_le_sum; intro q hq; rw [mem_Icc] at hq
  exact potT_mono hR hVR h hq.1 hq.2 hp hxy

lemma Pot_nonneg {p : ℕ} (hp : p ≤ P) (x : ℝ) : 0 ≤ Pot V R κ b p x := by
  apply sum_nonneg; intro q hq; rw [mem_Icc] at hq
  exact potT_nonneg hR hVR h hq.1 hq.2 hp x

/-- A step inside phase `q` increases the potential by at least the `q`-th term's increase. -/
lemma Pot_step {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ P) {x y : ℝ} (hxy : x ≤ y) :
    potT V R κ b p q y - potT V R κ b p q x ≤ Pot V R κ b p y - Pot V R κ b p x := by
  unfold Pot
  rw [← sum_sub_distrib]
  have hmem : q ∈ Icc 1 p := mem_Icc.mpr ⟨hq, hqp⟩
  rw [← add_sum_erase _ _ hmem]
  have : 0 ≤ ∑ r ∈ (Icc 1 p).erase q, (potT V R κ b p r y - potT V R κ b p r x) := by
    apply sum_nonneg; intro r hr
    rw [mem_erase, mem_Icc] at hr
    have := potT_mono hR hVR h hr.2.1 hr.2.2 hp hxy
    linarith
  linarith

/-- The value of the `q`-th term for `x` in `[b_{q-1}, b_q]`. -/
lemma potT_eq {p q : ℕ} {x : ℝ} (hx1 : b (q - 1) ≤ x) (hx2 : x ≤ b q) :
    potT V R κ b p q x = (1 + 1 / (κ q : ℝ)) ^ κ p *
      (hT V R * (x ^ (etaT κ q p - 1) - b (q - 1) ^ (etaT κ q p - 1)) /
        (((etaT κ q p : ℝ) - 1) * MT κ b q)) := by
  unfold potT clamp
  rw [min_eq_left hx2, max_eq_right hx1]

/-- The bound for one position `a` in phase `q` followed by a position in the same phase:
`M_q π_a^η ≤ h (π_{a+1}^{η-1} - π_a^{η-1})/(η-1)` (the elementary form of the integral bound). -/
lemma same_phase_bound {q p : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (hp : p ≤ P) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hM : (MT κ b q : ℝ) ≤ hT V R * (1 / x - 1 / y)) :
    x ^ etaT κ q p ≤ hT V R * (y ^ (etaT κ q p - 1) - x ^ (etaT κ q p - 1)) /
      (((etaT κ q p : ℝ) - 1) * MT κ b q) := by
  set η := etaT κ q p with hη
  have he := etaT_ge hR hVR h hq hqp hp
  have hden := potT_den_pos hR hVR h hq hqp hp
  have hMp := MT_pos (κ := κ) (b := b) q
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [le_div_iff₀ hden]
  -- `(η-1) x^{η-2} (y - x) ≤ y^{η-1} - x^{η-1}`
  have hpow := pow_sub_pow_ge hx.le hxy (η - 1)
  have hcast : ((η - 1 : ℕ) : ℝ) = (η : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast, show η - 1 - 1 = η - 2 by omega] at hpow
  -- `M_q x^η ≤ h x^{η-1}(y - x)/y ≤ h x^{η-2}(y - x)`
  have hxη : x ^ η = x ^ (η - 2) * x ^ 2 := by rw [← pow_add]; congr 1; omega
  have h1 : (MT κ b q : ℝ) * x ^ η ≤ hT V R * x ^ (η - 2) * (y - x) := by
    have hfrac : hT V R * (1 / x - 1 / y) * x ^ 2 ≤ hT V R * (y - x) := by
      have : (1 / x - 1 / y) * x ^ 2 = (y - x) * (x / y) := by field_simp
      rw [mul_assoc, this]
      have hxy' : x / y ≤ 1 := by rw [div_le_one hy]; exact hxy
      have h0 : 0 ≤ y - x := by linarith
      apply mul_le_mul_of_nonneg_left _ (hT_pos (V := V) (R := R) hVR).le
      calc (y - x) * (x / y) ≤ (y - x) * 1 := mul_le_mul_of_nonneg_left hxy' h0
        _ = y - x := mul_one _
    rw [hxη]
    have hx2 : 0 ≤ x ^ (η - 2) := by positivity
    calc (MT κ b q : ℝ) * (x ^ (η - 2) * x ^ 2) = x ^ (η - 2) * ((MT κ b q : ℝ) * x ^ 2) := by ring
      _ ≤ x ^ (η - 2) * (hT V R * (1 / x - 1 / y) * x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hx2
          exact mul_le_mul_of_nonneg_right hM (by positivity)
      _ ≤ x ^ (η - 2) * (hT V R * (y - x)) := mul_le_mul_of_nonneg_left hfrac hx2
      _ = hT V R * x ^ (η - 2) * (y - x) := by ring
  have hT0 := hT_pos (V := V) (R := R) hVR
  calc x ^ η * (((η : ℝ) - 1) * MT κ b q) = ((η : ℝ) - 1) * ((MT κ b q : ℝ) * x ^ η) := by ring
    _ ≤ ((η : ℝ) - 1) * (hT V R * x ^ (η - 2) * (y - x)) := by
        apply mul_le_mul_of_nonneg_left h1
        have : (2 : ℝ) ≤ η := by exact_mod_cast he
        linarith
    _ = hT V R * (((η : ℝ) - 1) * x ^ (η - 2) * (y - x)) := by ring
    _ ≤ hT V R * (y ^ (η - 1) - x ^ (η - 1)) := mul_le_mul_of_nonneg_left hpow hT0.le

end Part2

/-- Condition (2) for the threshold sequence. -/
theorem threshold_cond2 (hR : 1 ≤ R) (hVR : 2 ≤ V - R) (h : IsThresholdData V R P κ b) (m : ℕ)
    (hcost : (seqS V R P κ b m : ℤ) ≤ R)
    (hA : ∀ p, 1 ≤ p → p ≤ P → AT V R κ b p < 1 / ((κ p : ℝ) + 1)) :
    Cond2 V R (kT V R P κ b) (LT V R P κ b) (m + 1) := by
  intro i hi1 him
  rw [show m + 1 - 1 = m by omega] at him
  have hS : ∀ a, a ≤ m + 1 → (seqS V R P κ b (a - 1) : ℤ) ≤ R := fun a ha =>
    le_trans (by exact_mod_cast seqS_mono (show a - 1 ≤ m by omega)) hcost
  set π : ℕ → ℝ := fun a => piT V R P κ b a with hπdef
  have hπb : ∀ a, a ≤ m + 1 → piLo V R ≤ π a ∧ π a ≤ piHi V R := fun a ha =>
    piT_bounds hVR hR (hS a ha)
  have hπpos : ∀ a, a ≤ m + 1 → 0 < π a := fun a ha => piT_pos hVR hR (hS a ha)
  have hπmono : ∀ a a', a ≤ a' → a' ≤ m + 1 → π a ≤ π a' := fun a a' h1 h2 =>
    piT_mono hVR h1 (hS a' h2)
  set p := phase P b (π i) with hpdef
  have hp1 : 1 ≤ p := (phase_spec (P := P) (b := b) (π i)).1
  have hpP : p ≤ P := phase_le h (π i)
  set k := κ p with hkdef
  have hki : kT V R P κ b i = k := rfl
  -- the terms
  set q : ℕ → ℕ := fun a => phase P b (π a) with hqdef
  set c : ℕ → ℝ := fun r => (1 + 1 / (κ r : ℝ)) ^ k with hcdef
  have hq1 : ∀ a, 1 ≤ q a := fun a => (phase_spec (P := P) (b := b) (π a)).1
  have hqp : ∀ a, a ≤ i → q a ≤ p := fun a ha => phase_mono (hπmono a i ha (by omega))
  have hterm : ∀ a ∈ Ico 1 i, (w V R (kT V R P κ b) (LT V R P κ b) a * pi V R (LT V R P κ b) i) ^
      kT V R P κ b i = π i ^ k * (c (q a) * π a ^ etaT κ (q a) p) := by
    intro a ha
    unfold w
    rw [pi_LT_eq, pi_LT_eq, hki]
    simp only [kT, hcdef, hqdef, hπdef, etaT]
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, hki]
  -- the bound for each position
  set g : ℕ → ℝ := fun r => c r * b r ^ etaT κ r p with hgdef
  have hpos_step : ∀ a ∈ Ico 1 i, c (q a) * π a ^ etaT κ (q a) p ≤
      (Pot V R κ b p (π (a + 1)) - Pot V R κ b p (π a)) +
        (if q (a + 1) = q a then 0 else g (q a)) := by
    intro a ha
    rw [mem_Ico] at ha
    have hc0 : 0 ≤ c (q a) := by simp only [hcdef]; positivity
    have hPotd : 0 ≤ Pot V R κ b p (π (a + 1)) - Pot V R κ b p (π a) := by
      have := Pot_mono hR hVR h hpP (hπmono a (a + 1) (by omega) (by omega))
      linarith
    have hqa := hq1 a
    have hqap : q a ≤ p := hqp a (by omega)
    have hlo : b (q a - 1) ≤ π a := b_phase_sub_le h (hπb a (by omega)).1
    have hup : π a ≤ b (q a) := le_b_phase h (hπb a (by omega)).2
    by_cases hsame : q (a + 1) = q a
    · rw [if_pos hsame, add_zero]
      have hup' : π (a + 1) ≤ b (q a) := by
        have := le_b_phase h (hπb (a + 1) (by omega)).2
        simp only [hqdef] at hsame; rw [hsame] at this; exact this
      have hmono := hπmono a (a + 1) (by omega) (by omega)
      -- `μ(π_a) ≥ M_q` and `h (1/π_a - 1/π_{a+1}) = μ(π_a)`
      have hM : (MT κ b (q a) : ℝ) ≤ hT V R * (1 / π a - 1 / π (a + 1)) := by
        rw [piT_diff hVR a ha.1]
        unfold LT MT muT
        have : ⌊(κ (q a) : ℝ) * b (q a - 1)⌋₊ ≤ ⌊(κ (q a) : ℝ) * π a⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_left hlo (by positivity))
        have h' : κ (q a) + 1 + ⌊(κ (q a) : ℝ) * b (q a - 1)⌋₊ ≤
            κ (q a) + 1 + ⌊(κ (q a) : ℝ) * π a⌋₊ := by omega
        exact_mod_cast h'
      have hb := same_phase_bound hR hVR h hqa hqap hpP (hπpos a (by omega)) hmono hM
      have h2 := Pot_step hR hVR h hqa hqap hpP hmono
      rw [potT_eq hR hVR h hlo hup, potT_eq hR hVR h (le_trans hlo hmono) hup'] at h2
      have h3 : c (q a) * π a ^ etaT κ (q a) p ≤ c (q a) * (hT V R * (π (a + 1) ^ (etaT κ (q a) p - 1) -
          π a ^ (etaT κ (q a) p - 1)) / (((etaT κ (q a) p : ℝ) - 1) * MT κ b (q a))) :=
        mul_le_mul_of_nonneg_left hb hc0
      have h4 : c (q a) * (hT V R * (π (a + 1) ^ (etaT κ (q a) p - 1) - π a ^ (etaT κ (q a) p - 1)) /
          (((etaT κ (q a) p : ℝ) - 1) * MT κ b (q a))) =
          (1 + 1 / (κ (q a) : ℝ)) ^ κ p * (hT V R * (π (a + 1) ^ (etaT κ (q a) p - 1) -
            b (q a - 1) ^ (etaT κ (q a) p - 1)) / (((etaT κ (q a) p : ℝ) - 1) * MT κ b (q a))) -
          (1 + 1 / (κ (q a) : ℝ)) ^ κ p * (hT V R * (π a ^ (etaT κ (q a) p - 1) -
            b (q a - 1) ^ (etaT κ (q a) p - 1)) / (((etaT κ (q a) p : ℝ) - 1) * MT κ b (q a))) := by
        simp only [hcdef]; ring
      linarith
    · rw [if_neg hsame]
      have hb0 := b_pos hR hVR h (q := q a) (le_trans hqap hpP)
      have : c (q a) * π a ^ etaT κ (q a) p ≤ g (q a) := by
        simp only [hgdef]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hπpos a (by omega)).le hup _) hc0
      linarith
  have hsum := sum_le_sum hpos_step
  rw [sum_add_distrib] at hsum
  -- telescoping
  have htel : ∀ j, 1 ≤ j → ∑ a ∈ Ico 1 j, (Pot V R κ b p (π (a + 1)) - Pot V R κ b p (π a)) =
      Pot V R κ b p (π j) - Pot V R κ b p (π 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; simp
      rw [sum_Ico_succ_top (by omega), ih (by omega)]
      ring
  rw [htel i hi1] at hsum
  have hPot1 : Pot V R κ b p (π i) - Pot V R κ b p (π 1) ≤ Pot V R κ b p (b p) := by
    have h1 := Pot_mono hR hVR h hpP (le_b_phase h (hπb i (by omega)).2)
    have h2 := Pot_nonneg hR hVR h hpP (π 1)
    linarith
  -- the positions where the phase changes: at most one for each phase `q < p`
  have hchange : ∑ a ∈ Ico 1 i, (if q (a + 1) = q a then 0 else g (q a)) ≤
      ∑ r ∈ Ico 1 p, g r := by
    have hite : ∀ a ∈ Ico 1 i, (if q (a + 1) = q a then 0 else g (q a)) =
        if ¬ (q (a + 1) = q a) then g (q a) else 0 := by
      intro a _; split_ifs <;> simp_all
    rw [sum_congr rfl hite, ← sum_filter]
    have hinj : Set.InjOn q ↑((Ico 1 i).filter (fun a => ¬ q (a + 1) = q a)) := by
      intro a ha a' ha' heq
      simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at ha ha'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : q (a + 1) ≤ q a' := phase_mono (hπmono (a + 1) a' (by omega) (by omega))
        have h2 : q a ≤ q (a + 1) := phase_mono (hπmono a (a + 1) (by omega) (by omega))
        omega
      · have h1 : q (a' + 1) ≤ q a := phase_mono (hπmono (a' + 1) a (by omega) (by omega))
        have h2 : q a' ≤ q (a' + 1) := phase_mono (hπmono a' (a' + 1) (by omega) (by omega))
        omega
    rw [← sum_image (g := q) (f := g) hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro r hr
      rw [mem_image] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      rw [mem_filter, mem_Ico] at ha
      rw [mem_Ico]
      refine ⟨hq1 a, ?_⟩
      have h1 : q a ≤ q (a + 1) := phase_mono (hπmono a (a + 1) (by omega) (by omega))
      have h2 : q (a + 1) ≤ p := hqp (a + 1) (by omega)
      omega
    · intro r hr _
      rw [mem_Ico] at hr
      simp only [hgdef, hcdef]
      have := b_pos hR hVR h (q := r) (by omega)
      positivity
  -- conclusion: `π_i^k ∑ ≤ b_p^k (Pot(b_p) + ∑_{q<p} g(q)) = A_p < 1/(k+1)`
  have hPotb : Pot V R κ b p (b p) = ∑ r ∈ Icc 1 p, (1 + 1 / (κ r : ℝ)) ^ κ p *
      (hT V R * (b r ^ (etaT κ r p - 1) - b (r - 1) ^ (etaT κ r p - 1)) /
        (((etaT κ r p : ℝ) - 1) * MT κ b r)) := by
    apply sum_congr rfl
    intro r hr
    rw [mem_Icc] at hr
    unfold potT clamp
    have h1 : b r ≤ b p := b_mono h hr.2 hpP
    have h2 : b (r - 1) ≤ b r := b_mono h (by omega) (by omega)
    rw [min_eq_right h1, max_eq_right h2]
  have hAp := hA p hp1 hpP
  unfold AT at hAp
  rw [← hPotb] at hAp
  have hπi : π i ^ k ≤ b p ^ k :=
    pow_le_pow_left₀ (hπpos i (by omega)).le (le_b_phase h (hπb i (by omega)).2) _
  have hS0 : 0 ≤ ∑ a ∈ Ico 1 i, c (q a) * π a ^ etaT κ (q a) p := by
    apply sum_nonneg; intro a ha; rw [mem_Ico] at ha
    have := hπpos a (by omega)
    simp only [hcdef]; positivity
  have hbound : ∑ a ∈ Ico 1 i, c (q a) * π a ^ etaT κ (q a) p ≤
      Pot V R κ b p (b p) + ∑ r ∈ Ico 1 p, g r := by linarith
  have hgsum : ∑ r ∈ Ico 1 p, g r = ∑ q ∈ Ico 1 p, (1 + 1 / (κ q : ℝ)) ^ κ p * b q ^ etaT κ q p := rfl
  rw [hgsum] at hbound
  calc π i ^ k * ∑ a ∈ Ico 1 i, c (q a) * π a ^ etaT κ (q a) p
      ≤ b p ^ k * (Pot V R κ b p (b p) +
          ∑ q ∈ Ico 1 p, (1 + 1 / (κ q : ℝ)) ^ κ p * b q ^ etaT κ q p) :=
        mul_le_mul hπi hbound hS0 (by have := b_pos hR hVR h (q := p) hpP; positivity)
    _ < 1 / ((k : ℝ) + 1) := hAp

/-- **Lemma 11.** For all integers `V` and `R ≥ 1` with `V - R ≥ 2`, every integer `m ≥ 1` and
all threshold data for `V` and `R` such that `A_p < 1/(κ_p + 1)` for `1 ≤ p ≤ P` and `𝒩 > m`,
every non-null graph `G₀` with `v(G₀) ≤ V` and `2δ(G₀) - v(G₀) ≥ R - 1` has a `K_{m+1}` minor. -/
theorem lemma_threshold (V R : ℤ) (hR : 1 ≤ R) (hVR : 2 ≤ V - R) (m : ℕ) (hm : 1 ≤ m)
    (P : ℕ) (κ : ℕ → ℕ) (b : ℕ → ℝ) (h : IsThresholdData V R P κ b)
    (hA : ∀ p, 1 ≤ p → p ≤ P → AT V R κ b p < 1 / ((κ p : ℝ) + 1))
    (hN : (m : ℝ) < NT V R P κ b)
    {W : Type u} [Fintype W] [DecidableEq W] (G₀ : SimpleGraph W) [DecidableRel G₀.Adj]
    (hne : 0 < Fintype.card W) (hV : (Fintype.card W : ℤ) ≤ V)
    (hδ : ∀ x, R - 1 ≤ 2 * (G₀.degree x : ℤ) - Fintype.card W) :
    HasKMinor G₀ (m + 1) := by
  have hcost := threshold_cost hR hVR h m hN
  have hS : ∀ a, a ≤ m + 1 → (seqS V R P κ b (a - 1) : ℤ) ≤ R := fun a ha =>
    le_trans (by exact_mod_cast seqS_mono (show a - 1 ≤ m by omega)) hcost
  refine lemma_core (m + 1) (by omega) R V (by omega) (kT V R P κ b) (LT V R P κ b) ?_ ?_ ?_ ?_
    (threshold_cond2 hR hVR h m hcost hA) G₀ hne hV hδ
  · intro i _ _
    have := κ_ge_two h (phase_spec (P := P) (b := b) (piT V R P κ b i)).1 (phase_le h _)
    unfold kT; omega
  · intro i _ _
    have := one_le_muT (P := P) (κ := κ) (b := b) (piT V R P κ b i)
    unfold LT; omega
  · rw [show m + 1 - 1 = m by omega, S_LT_eq]; exact hcost
  · intro i hi1 hi2
    rw [pi_LT_eq]
    unfold LT kT
    rw [muT_eq_ellR h (piT_pos hVR hR (hS i (by omega))).le]

end Threshold

end KtMinor45
