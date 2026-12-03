import HadwigerConstant.Districts.MaderArithmetic
import HadwigerConstant.Districts.InducedCounts

/-!
# The minimum-order induced density candidate in Lemma dist:mader

The candidate satisfies |H|>=2k+1 and e(H)>mu(|H|-k). Its actual existence
comes from the original graph's density and complete-graph edge bound.
Minimum order excludes order 2k+1 and every vertex of degree at most mu.
The exact larger-root calculation gives the required retained density.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Mader

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The two inequalities in the paper's minimum-order choice. -/
def Candidate (G : SimpleGraph V) (μ : ℝ) (k : ℕ) (S : Finset V) : Prop :=
  2 * k + 1 ≤ S.card ∧ μ * ((S.card : ℝ) - k) < (insideEdges G S).card

lemma insideEdges_univ : insideEdges G Finset.univ = G.edgeFinset := by
  ext ⟨⟨x, y⟩⟩
  simp only [mem_insideEdges_pair, Finset.mem_univ, and_true, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

/-- The original graph itself is an actual candidate. -/
theorem initial_candidate [Nonempty V] (k : ℕ) (hk : 1 ≤ k) (μ : ℝ)
    (hμ : (2 : ℝ) * k ≤ μ) (hdense : μ ≤ density G) :
    Candidate G μ k Finset.univ := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hμ0 : 0 < μ := by linarith
  have hedges : μ * Fintype.card V ≤ (edgeCount G : ℝ) := (le_div_iff₀ hn).mp hdense
  have hcomplete := edgeCount_le_complete G
  have hmul := mul_le_mul_of_nonneg_right hμ hn.le
  have horder : (4 : ℝ) * k + 1 ≤ Fintype.card V := by
    by_contra h
    have hp := mul_neg_of_pos_of_neg hn
      (show (Fintype.card V : ℝ) - 1 - 4 * k < 0 by linarith)
    nlinarith
  have hnat : 4 * k + 1 ≤ Fintype.card V := by exact_mod_cast horder
  constructor
  · rw [Finset.card_univ]
    omega
  · rw [insideEdges_univ, Finset.card_univ]
    change μ * ((Fintype.card V : ℝ) - k) < (edgeCount G : ℝ)
    nlinarith [mul_pos hμ0 hk0]

/-- The minimum order is selected among actual inducing vertex sets. -/
theorem exists_minimum_candidate (μ : ℝ) (k : ℕ)
    (hex : ∃ S : Finset V, Candidate G μ k S) :
    ∃ S : Finset V, Candidate G μ k S ∧
      ∀ T : Finset V, Candidate G μ k T → S.card ≤ T.card := by
  have hexnat : ∃ n : ℕ, ∃ S : Finset V, Candidate G μ k S ∧ S.card = n := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S.card, S, hS, rfl⟩
  obtain ⟨S, hS, hcard⟩ := Nat.find_spec hexnat
  refine ⟨S, hS, fun T hT => ?_⟩
  rw [hcard]
  exact Nat.find_min' hexnat ⟨T, hT, rfl⟩

lemma candidate_order_large {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hμ : (2 : ℝ) * k ≤ μ)
    {S : Finset V} (hS : Candidate G μ k S) : 2 * k + 2 ≤ S.card := by
  by_contra hn
  have heq : S.card = 2 * k + 1 := by have h := hS.1; omega
  have heqreal : (S.card : ℝ) = 2 * k + 1 := by exact_mod_cast heq
  have hcomplete := insideEdges_le_complete (G := G) S
  have hprod := mul_le_mul_of_nonneg_right hμ (show 0 ≤ (S.card : ℝ) - k by rw [heqreal]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hedges := hS.2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  nlinarith

/-- Deleting an actual low-degree vertex would give a smaller candidate. -/
theorem minimum_candidate_degree {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hμ : (2 : ℝ) * k ≤ μ)
    (S : Finset V) (hS : Candidate G μ k S)
    (hmin : ∀ T : Finset V, Candidate G μ k T → S.card ≤ T.card)
    (v : (S : Set V)) : μ < ((G.induce (S : Set V)).degree v : ℝ) := by
  by_contra hdeg
  have hdeg' : ((G.induce (S : Set V)).degree v : ℝ) ≤ μ := le_of_not_gt hdeg
  have hlarge := candidate_order_large hk hμ hS
  have hcard := Finset.card_erase_add_one v.property
  have hcardreal : ((S.erase v.val).card : ℝ) + 1 = S.card := by exact_mod_cast hcard
  have hedge := insideEdges_vertex_deletion (G := G) S v
  have hedgereal : ((insideEdges G (S.erase v.val)).card : ℝ) +
      (G.induce (S : Set V)).degree v = (insideEdges G S).card := by exact_mod_cast hedge
  have hnew : Candidate G μ k (S.erase v.val) := by
    constructor
    · omega
    · have h := hS.2
      nlinarith
  have hmin' := hmin (S.erase v.val) hnew
  omega

/-- The exact strict psi bound for this same minimum-order induced graph. -/
theorem minimum_candidate_density {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hμ : (2 : ℝ) * k ≤ μ)
    (S : Finset V) (hS : Candidate G μ k S) :
    psi μ k < density (G.induce (S : Set V)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn : (2 : ℝ) * k < S.card := by exact_mod_cast (show 2 * k < S.card by have h := hS.1; omega)
  have h := extraction_density_bound hk0 hμ hn hS.2 (insideEdges_le_complete (G := G) S)
  unfold density
  rw [card_induced_finset, ← insideEdges_card]
  exact h

end HadwigerConstant.Districts.Mader
