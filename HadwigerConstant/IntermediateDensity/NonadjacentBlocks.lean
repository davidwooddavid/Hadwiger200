import HadwigerConstant.Probability.UniformTwoBlockHit
import HadwigerConstant.Probability.EventMonotonicity
import HadwigerConstant.Arithmetic.IntermediateDensityMargins

/-!
# The conditional nonadjacent-pair estimate

The second block is sampled in the unused population. If the first block
is suitable, every second-block vertex with no edge to the first lies in
its actual uncovered set. The exact falling-factorial estimate and the
source denominator correction give2exp(-alpha*b).
-/

namespace HadwigerConstant.IntermediateDensity
open Probability
open Arithmetic.IntermediateDensity
open scoped BigOperators Classical
noncomputable section
universe u v
variable {V : Type u} {K : Type v} [Fintype V] [Fintype K]
set_option maxHeartbeats 1500000

lemma uncovered_power_bound (N b U : ℕ) (alpha : ℝ)
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ N) (hb : b ≤ 35)
    (hU : (U : ℝ) ≤ (N : ℝ)*Real.exp (-alpha)) :
    ((U : ℝ)/((N-b : ℕ) : ℝ))^b ≤ 2*Real.exp (-alpha*(b : ℝ)) := by
  obtain ⟨hden,hratio⟩ := disjoint_sampling_ratio_at_source N b hN hb
  have hbN : b ≤ N := by exact_mod_cast (show (b : ℝ) ≤ N by linarith)
  rw [Nat.cast_sub hbN]
  have hfrac : (U : ℝ)/((N : ℝ)-b) ≤
      ((N : ℝ)/((N : ℝ)-b))*Real.exp (-alpha) := by
    apply (div_le_iff₀ hden).mpr
    have he : ((N : ℝ)/((N : ℝ)-b)*Real.exp (-alpha))*((N : ℝ)-b) =
        (N : ℝ)*Real.exp (-alpha) := by field_simp
    rw [he]
    exact hU
  calc
    _ ≤ (((N : ℝ)/((N : ℝ)-b))*Real.exp (-alpha))^b :=
      pow_le_pow_left₀ (by positivity) hfrac b
    _ = ((N : ℝ)/((N : ℝ)-b))^b * Real.exp (-alpha*(b : ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [show (b : ℝ)*(-alpha) = -alpha*(b : ℝ) by ring]
    _ ≤ _ := (mul_lt_mul_of_pos_right hratio (Real.exp_pos _)).le

def blockUncovered (G : SimpleGraph V) {b : ℕ} (f : Fin b ↪ V) : Finset V :=
  Finset.univ.filter (fun v => ∀ i, ¬ G.Adj v (f i))

def EmbeddingsNonadjacent (G : SimpleGraph V) {b : ℕ} (f g : Fin b ↪ V) : Prop :=
  ∀ i j, ¬ G.Adj (f i) (g j)

theorem two_good_blocks_nonadjacent_probability_le (G : SimpleGraph V) (b : ℕ)
    (a c : Fin b ↪ K) (hac : Disjoint (Set.range a) (Set.range c))
    (hK : Fintype.card K ≤ Fintype.card V)
    (Good : (Fin b ↪ V) → Prop) (alpha : ℝ)
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card V) (hb : b ≤ 35)
    (hGood : ∀ f, Good f → ((blockUncovered G f).card : ℝ) ≤
      (Fintype.card V : ℝ)*Real.exp (-alpha)) :
    eventProbability (uniformEmbedding hK) {e |
      Good (a.trans e) ∧ Good (c.trans e) ∧
        EmbeddingsNonadjacent G (a.trans e) (c.trans e)} ≤
      2*Real.exp (-alpha*(b : ℝ)) := by
  have hI : Fintype.card (Fin b) < Fintype.card V := by
    obtain ⟨hden,_⟩ := disjoint_sampling_ratio_at_source (Fintype.card V) b hN hb
    simpa only [Fintype.card_fin] using (show b < Fintype.card V by exact_mod_cast (show (b : ℝ) < Fintype.card V by linarith))
  have hh := two_block_hit_probability_le a c hac hK hI Good (blockUncovered G)
    (2*Real.exp (-alpha*(b : ℝ))) (by positivity) (fun f hf => by
      simpa only [Fintype.card_fin] using uncovered_power_bound (Fintype.card V) b
        (blockUncovered G f).card alpha hN hb (hGood f hf))
  apply (event_probability_mono (uniformEmbedding hK) ?_).trans hh
  intro e he
  refine ⟨he.1, ?_⟩
  intro j
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i hij
  exact he.2.2 i j hij.symm

end
end HadwigerConstant.IntermediateDensity
