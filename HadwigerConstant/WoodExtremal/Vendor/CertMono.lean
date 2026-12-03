import HadwigerConstant.WoodExtremal.Vendor.Assembly

/-!
# Monotonicity of certified pairs

Two facts used with the certificates of Lemma 9 (they follow directly from the definitions of
Section 4): if `(V, D)` is certified for `t`, then so is `(V', D')` for `V' ≤ V` and `D' ≥ D`,
and so is `(V + δ, D + δ)` for `δ ≥ 0`.  In both cases the same sequence with the same charged
costs is admissible, since every `π_i` does not increase.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

/-- If the numbers `π_i` do not increase, an admissible sequence stays admissible. -/
lemma Admissible.mono {t : ℕ} {V R V' R' : ℤ} {k L : ℕ → ℕ} (h : Admissible t V R k L)
    (hR : R ≤ R') (hRV : R' < V')
    (hpi : ∀ i, 1 ≤ i → i ≤ t - 3 → pi V' R' L i ≤ pi V R L i) : Admissible t V' R' k L := by
  obtain ⟨hk, hL1, hcost, hRV0, hLl, h2⟩ := h
  have hcost' : (S L (t - 3) : ℤ) ≤ R' := hcost.trans hR
  have hS : (S L (t - 2 - 1) : ℤ) ≤ R := by rwa [show t - 2 - 1 = t - 3 by omega]
  have hS' : (S L (t - 2 - 1) : ℤ) ≤ R' := by rwa [show t - 2 - 1 = t - 3 by omega]
  refine ⟨hk, hL1, hcost', hRV, fun i h1 h2' => (ellR_mono _ (hpi i h1 h2')).trans (hLl i h1 h2'), ?_⟩
  intro i h1 h2'
  refine lt_of_le_of_lt ?_ (h2 i h1 h2')
  apply sum_le_sum
  intro a ha
  rw [mem_Ico] at ha
  have hia : a ≤ t - 3 := by omega
  have hpa0 := (pi_bounds V' R' L (t - 2) hRV hS' a (by omega)).1
  have hpi0 := (pi_bounds V' R' L (t - 2) hRV hS' i (by omega)).1
  have hw0 : 0 ≤ w V' R' k L a := by unfold w; positivity
  have hw : w V' R' k L a ≤ w V R k L a := by
    unfold w
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpa0 (hpi a ha.1 hia) _) (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg hw0 hpi0)
    (mul_le_mul hw (hpi i h1 (by omega)) hpi0 (le_trans hw0 hw)) _

/-- Shifting `V` and `R` by `δ ≥ 0` does not increase `π_i`. -/
lemma pi_shift_le {V R δ : ℤ} (L : ℕ → ℕ) (i : ℕ) (hδ : 0 ≤ δ) (hRV : R < V)
    (hS : (S L (i - 1) : ℤ) ≤ R) : pi (V + δ) (R + δ) L i ≤ pi V R L i := by
  unfold pi
  have h1 : (S L (i - 1) : ℝ) ≤ R := by exact_mod_cast hS
  have h2 : (R : ℝ) + 1 ≤ V := by exact_mod_cast hRV
  have h3 : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  push_cast
  rw [show (V : ℝ) + δ - (R + δ) - 1 = V - R - 1 by ring]
  apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- Decreasing `V` and increasing `R` by `δ ≥ 0` (with `R + 2δ < V`) does not increase `π_i`. -/
lemma pi_down_le {V R δ : ℤ} (L : ℕ → ℕ) (i : ℕ) (hδ : 0 ≤ δ) (hRV : R + 2 * δ < V)
    (hS : (S L (i - 1) : ℤ) ≤ R) : pi (V - δ) (R + δ) L i ≤ pi V R L i := by
  unfold pi
  have h1 : (S L (i - 1) : ℝ) ≤ R := by exact_mod_cast hS
  have h2 : (R : ℝ) + 2 * δ + 1 ≤ V := by exact_mod_cast hRV
  have h3 : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Certified pairs: decreasing `V` and increasing `D`. -/
theorem Certified.mono {t : ℕ} {V D V' D' : ℤ} (h : Certified t V D) (hV : V' ≤ V) (hD : D ≤ D') :
    Certified t V' D' := by
  rcases h with h | ⟨D0, hD0, k, L, hadm⟩
  · exact Or.inl (by omega)
  by_cases hc : V' ≤ D0
  · exact Or.inl (by omega)
  refine Or.inr ⟨D0, by omega, k, L, ?_⟩
  set δ := V - V' with hδ
  have hS : (S L (t - 3) : ℤ) ≤ 2 * D0 - V + 1 := hadm.2.2.1
  have hV' : V' = V - δ := by omega
  have hR' : 2 * D0 - V' + 1 = (2 * D0 - V + 1) + δ := by omega
  rw [hR', hV']
  refine hadm.mono (by omega) (by omega) ?_
  intro i h1 h2
  apply pi_down_le L i (by omega) (by omega)
  exact le_trans (by exact_mod_cast S_mono L (by omega)) hS

/-- Certified pairs: shifting `V` and `D` by `δ ≥ 0`. -/
theorem Certified.shift {t : ℕ} {V D : ℤ} (h : Certified t V D) (δ : ℤ) (hδ : 0 ≤ δ) :
    Certified t (V + δ) (D + δ) := by
  rcases h with h | ⟨D0, hD0, k, L, hadm⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨D0 + δ, by omega, k, L, ?_⟩
  have hS : (S L (t - 3) : ℤ) ≤ 2 * D0 - V + 1 := hadm.2.2.1
  have hRV : 2 * D0 - V + 1 < V := hadm.2.2.2.1
  have hR' : 2 * (D0 + δ) - (V + δ) + 1 = (2 * D0 - V + 1) + δ := by ring
  rw [hR']
  refine hadm.mono (by omega) (by omega) ?_
  intro i h1 h2
  apply pi_shift_le L i hδ hRV
  exact le_trans (by exact_mod_cast S_mono L (by omega)) hS

/-- A certified pair `(V_c, D_c)` covers `(V, D)` if `V ≤ V_c` and `D ≥ D_c`, or if `V ≥ V_c` and
`D ≥ D_c + (V - V_c)`. -/
theorem Certified.cover {t : ℕ} {Vc Dc : ℤ} (h : Certified t Vc Dc) {V D : ℤ}
    (hcov : (V ≤ Vc ∧ Dc ≤ D) ∨ (Vc ≤ V ∧ Dc + (V - Vc) ≤ D)) : Certified t V D := by
  rcases hcov with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h.mono h1 h2
  · have := h.shift (V - Vc) (by omega)
    rw [show Vc + (V - Vc) = V by ring] at this
    exact this.mono le_rfl h2

end KtMinor45
