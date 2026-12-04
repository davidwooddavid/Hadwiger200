import Mathlib

/-!
# The logarithmic potential in the Bollobas--Thomason dense-minor proof

The source uses the root beta of beta(1+log(2/beta))=1, which exceeds.37.
For the exact weaker0.3d conclusion used here, the rational beta = .37
satisfies the needed initial potential inequality with strict slack.
-/

namespace HadwigerConstant.BollobasThomason
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def beta : ℝ := 37/100

def potential (b n : ℝ) : ℝ := b*n*(Real.log (n/b)+1)/2

lemma beta_pos : 0 < beta := by norm_num [beta]
lemma beta_lt_one : beta < 1 := by norm_num [beta]

lemma log_beta_ratio_lt : Real.log (2/beta) < (169/100 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num [beta] : 0 < 2/beta)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 169/100) 12
  have hrat : 2/beta < ∑ i ∈ Finset.range 12,
      ((169/100 : ℝ)^i)/(Nat.factorial i : ℝ) := by
    norm_num [beta, Finset.sum_range_succ, Nat.factorial]
  exact hrat.trans_le h

lemma beta_log_slack : beta*(1+Real.log (2/beta)) < 1 := by
  have h := mul_lt_mul_of_pos_left log_beta_ratio_lt beta_pos
  norm_num [beta] at h ⊢
  linarith

/-- The upper bound on the neighbourhood order in the second minimal minor. -/
lemma logarithmic_degree_bound {k n : ℝ} (hk : 0 < k) (hn : 0 < n) (hnk : n ≤ 2*k) :
    beta*k*(Real.log (n/(beta*k))+1) < k := by
  have hb : 0 < beta*k := mul_pos beta_pos hk
  have hratio : n/(beta*k) ≤ 2/beta := by
    apply (div_le_div_iff₀ hb beta_pos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hnk beta_pos.le]
  have hlog := Real.log_le_log (div_pos hn hb) hratio
  have hscale := mul_le_mul_of_nonneg_left hlog hb.le
  have hslack := mul_lt_mul_of_pos_right beta_log_slack hk
  nlinarith

/-- The first minimal neighbourhood lies in the source potential class. -/
lemma initial_potential_bound {k n : ℝ} (hk : 0 < k) (hn : 0 < n) (hnk : n ≤ 2*k) :
    potential (beta*k) n < k*n/2 := by
  have h := mul_lt_mul_of_pos_right (logarithmic_degree_bound hk hn hnk) hn
  dsimp [potential]
  nlinarith

/-- Exact cancellation of the logarithmic degree term from the potential
increment when a contracted edge removes one vertex. -/
lemma potential_increment_identity {b n : ℝ} (hb : 0 < b) (hn : 1 < n) :
    2*(potential b n-potential b (n-1)) - b*(Real.log (n/b)+1) =
      b*(n-1)*Real.log (n/(n-1)) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  simp only [potential, Real.log_div hn0.ne' hb.ne', Real.log_div hn1.ne' hb.ne',
    Real.log_div hn0.ne' hn1.ne']
  ring

/-- The precise positive margin in the final potential increment estimate. -/
lemma logarithmic_increment_lower {b n : ℝ} (hb : 0 < b) (hn : 1 < n) (hbn : b < n) :
    b-1 < b*(n-1)*Real.log (n/(n-1)) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hn1)
  have hmult := mul_le_mul_of_nonneg_left hlog (mul_nonneg hb.le hn1.le)
  have hinv : (n/(n-1))⁻¹ = (n-1)/n := by field_simp
  rw [hinv] at hmult
  have heq : b*(n-1)*(1-(n-1)/n) = b-b/n := by field_simp; ring
  rw [heq] at hmult
  have hratio : b/n < 1 := (div_lt_one hn0).mpr hbn
  linarith

/-- The source common-neighbour lower bound and the minimum-degree upper
bound on the chosen neighbourhood give its exact final degree margin. -/
lemma core_degree_margin {b n d h : ℝ} (hb : 0 < b) (hn : 1 < n) (hbn : b < n)
    (hd : potential b n-potential b (n-1)-1 < d)
    (hh : h ≤ b*(Real.log (n/b)+1)+1) : b-4 < 2*d-h := by
  have hi := potential_increment_identity hb hn
  have hl := logarithmic_increment_lower hb hn hbn
  linarith

/-- Integer rounding of the final margin, in a form without truncated
subtraction. This is h+floor(beta*k)<=2delta+3. -/
lemma core_degree_integer_margin {b : ℝ} (hb : 0 ≤ b) {d h : ℕ}
    (hm : b-4 < 2*(d : ℝ)-(h : ℝ)) : h+Nat.floor b ≤ 2*d+3 := by
  have hf := Nat.floor_le hb
  have hint : (h+Nat.floor b : ℕ) < 2*d+4 := by
    exact_mod_cast (show (h : ℝ)+(Nat.floor b : ℝ) < 2*(d : ℝ)+4 by linarith)
  omega

/-- No graph of order between b and b+1 can meet the potential threshold,
because the threshold exceeds the complete graph's edge count. -/
lemma potential_gt_complete {b n : ℝ} (hb : 0 < b) (hn : 1 < n)
    (hbn : b ≤ n) (hnb : n ≤ b+1) : n*(n-1)/2 < potential b n := by
  have hn0 : 0 < n := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hb)
  have hinv : (n/b)⁻¹ = b/n := by field_simp
  rw [hinv] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg hb.le hn0.le)
  have heq : b*n*(1-b/n) = b*n-b^2 := by field_simp
  rw [heq] at hm
  have hgap : (n-b)^2 ≤ 1 := by
    have h0 : 0 ≤ n-b := by linarith
    have h1 : n-b ≤ 1 := by linarith
    nlinarith
  dsimp [potential]
  nlinarith

/-- The potential increases strictly across the vertex deletion allowed by
the source minimal-counterexample argument. -/
lemma potential_strict_step {b n : ℝ} (hb : 0 < b) (hn : 1 < n) (hbn : b ≤ n) :
    potential b (n-1) < potential b n := by
  have hi := potential_increment_identity hb hn
  have hlog : 0 ≤ Real.log (n/b) :=
    Real.log_nonneg ((le_div_iff₀ hb).mpr (by linarith))
  have hratio : 0 ≤ Real.log (n/(n-1)) :=
    Real.log_nonneg ((le_div_iff₀ (by linarith : 0 < n-1)).mpr (by linarith))
  have hnonneg : 0 ≤ b*(n-1)*Real.log (n/(n-1)) := by positivity
  have hmain : 0 < b*(Real.log (n/b)+1) := by positivity
  linarith

/-- The integer source lemma gives the paper's exact real 0.3d margin after
choosing k=ceil(d)-1 in the range d>6. -/
lemma real_density_margin {d : ℝ} (hd : 6 < d) {k : ℕ} (hk : d-1 ≤ (k : ℝ)) :
    (3/10 : ℝ)*d ≤ (Nat.floor (beta*k) : ℝ)+1 := by
  have hb : 0 ≤ beta*(k : ℝ) := mul_nonneg beta_pos.le (Nat.cast_nonneg k)
  have hf := Nat.lt_floor_add_one (beta*(k : ℝ))
  have hscale := mul_le_mul_of_nonneg_left hk beta_pos.le
  norm_num [beta] at hf hscale ⊢
  linarith

end
end HadwigerConstant.BollobasThomason
