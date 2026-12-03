import HadwigerConstant.BollobasThomason.PotentialMinimum

/-! # The small dense neighbourhood in the second actual minimum minor -/

namespace HadwigerConstant.BollobasThomason
open KtMinor45
open scoped BigOperators Classical
noncomputable section
universe u
variable {V W : Type u} [Fintype V] [Fintype W]

lemma exists_degree_mul_order_le_twice_edges (H : SimpleGraph W)
    (hn : 0 < Fintype.card W) :
    ∃ v : W, H.degree v*Fintype.card W ≤ 2*eC H := by
  have hnonempty : (Finset.univ : Finset W).Nonempty := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
    exact ⟨v, Finset.mem_univ _⟩
  have hs : (∑ v : W, H.degree v*Fintype.card W) ≤ ∑ _v : W, 2*eC H := by
    rw [← Finset.sum_mul, sum_degree_eq]
    simp [mul_comm]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le hnonempty hs
  exact ⟨v, hv⟩

namespace PotentialMinimum
variable {G : SimpleGraph V} {H : SimpleGraph W} {b : ℝ}
variable (h : PotentialMinimum G H b)
include h
omit [Fintype V]

/-- The chosen minimum-degree vertex has neighbourhood order below the
source logarithmic upper bound plus one. -/
lemma exists_neighbourhood_order_bound (hb : 1 < b) :
    ∃ u : W, (H.degree u : ℝ) < b*(Real.log ((Fintype.card W : ℝ)/b)+1)+1 := by
  have hn := h.order_gt hb
  have hn0 : 0 < Fintype.card W := by exact_mod_cast (show (0 : ℝ) < Fintype.card W by linarith)
  obtain ⟨u, hu⟩ := exists_degree_mul_order_le_twice_edges H hn0
  have huR : (H.degree u : ℝ)*(Fintype.card W : ℝ) ≤ 2*(eC H : ℝ) := by exact_mod_cast hu
  have hround := Nat.ceil_lt_add_one (h.potential_pos hb).le
  rw [← h.edges_eq_ceil hb] at hround
  dsimp [potential] at hround
  refine ⟨u, ?_⟩
  have hn2 : (2 : ℝ) < Fintype.card W := by linarith
  nlinarith

/-- The common-neighbour lower bound gives the exact source degree margin
inside the chosen neighbourhood, for every one of its actual vertices. -/
lemma neighbourhood_degree_margin (hb : 1 < b) (u : W)
    (hu : (H.degree u : ℝ) ≤ b*(Real.log ((Fintype.card W : ℝ)/b)+1)+1)
    (w : H.neighborSet u) :
    H.degree u+Nat.floor b ≤ 2*(H.induce (H.neighborSet u)).degree w+3 := by
  have hc := h.common_neighbours hb w.property
  have hn := h.order_gt hb
  have hm := core_degree_margin (by linarith : 0 < b) (by linarith)
    (by linarith) hc hu
  rw [← degree_induce_neighborSet H u w] at hm
  exact core_degree_integer_margin (by linarith) hm

end PotentialMinimum

/-- The first dense neighbourhood belongs to the source potential class. -/
lemma potentialClass_of_min_degree (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k)
    (hV : Nonempty V) (hdegree : ∀ v, k ≤ G.degree v) (horder : Fintype.card V ≤ 2*k) :
    PotentialClass (beta*k) (Fintype.card V) (eC G) := by
  let v : V := Classical.choice hV
  have hdeg := G.degree_lt_card_verts v
  have hkv := hdegree v
  have hkn : (k : ℝ) < Fintype.card V := by exact_mod_cast (show k < Fintype.card V by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn0 : (0 : ℝ) < Fintype.card V := hk0.trans hkn
  have hbeta := mul_lt_mul_of_pos_right beta_lt_one hk0
  have hn2 : (Fintype.card V : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast horder
  have hpot := initial_potential_bound hk0 hn0 hn2
  have hsum := min_degree_mul_le G k hdegree
  have hsumR : (k : ℝ)*(Fintype.card V : ℝ) ≤ 2*(eC G : ℝ) := by exact_mod_cast hsum
  exact ⟨by nlinarith, by nlinarith⟩

end
end HadwigerConstant.BollobasThomason
