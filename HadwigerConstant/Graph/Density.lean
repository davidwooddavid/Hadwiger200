import HadwigerConstant.Graph.Degeneracy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Density and greedy list-colouring bounds

The paper defines density as edges divided by vertices, with density zero
for the null graph. This file uses mathlib's degree-sum theorem to derive
the degeneracy consequences used after the extremal theorem in Section 3.1
and in the three-range argument of Lemma `finite:uniform`.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

open scoped Classical

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The edge count in Section 3.1. -/
noncomputable def edgeCount : ℕ := by
  classical
  exact G.edgeFinset.card

/-- Section 3.1: density is half the average degree, including the null convention. -/
noncomputable def density : ℝ := (edgeCount G : ℝ) / (Fintype.card V : ℝ)

@[simp] lemma density_of_isEmpty [IsEmpty V] : density G = 0 := by
  simp [density]

lemma density_nonneg : 0 ≤ density G := by
  unfold density
  positivity

/-- Mathlib's handshaking identity, with the paper's edge-count notation. -/
lemma sum_degrees_eq_twice_edgeCount : (∑ v, G.degree v) = 2 * edgeCount G := by
  classical
  exact G.sum_degrees_eq_twice_card_edges

/-- A non-null graph of density below `r` has a vertex of degree below `2r`. -/
theorem exists_degree_lt_of_density_lt [Nonempty V] {r : ℝ}
    (hd : density G < r) : ∃ v, (G.degree v : ℝ) < 2 * r := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum : (∑ v, (2 * r : ℝ)) ≤ ∑ v, (G.degree v : ℝ) :=
    Finset.sum_le_sum fun v _ => hnone v
  have hdegree : (∑ v, (G.degree v : ℝ)) = 2 * (edgeCount G : ℝ) := by
    exact_mod_cast sum_degrees_eq_twice_edgeCount G
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hedges : (edgeCount G : ℝ) < r * Fintype.card V :=
    (div_lt_iff₀ hcard).mp hd
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [hdegree] at hsum
  nlinarith

/-- Section 3.1: a density bound for every induced subgraph gives degeneracy. -/
theorem degenerate_of_induced_density_bound {r : ℝ} (hr : 0 ≤ r)
    (hsub : ∀ S : Set V, S.Nonempty → density (G.induce S) < r) :
    Degenerate G (2 * r) := by
  classical
  apply (degenerate_iff_induced _).mpr
  refine ⟨by positivity, ?_⟩
  intro S hS
  letI : Nonempty S := hS.to_subtype
  obtain ⟨v, hv⟩ := exists_degree_lt_of_density_lt (G.induce S) (hsub S hS)
  exact ⟨v, hv.le⟩

/-- The real density-to-list bound used after the extremal minor theorem. -/
theorem listChromaticNumber_le_of_induced_density_bound {r : ℝ} (hr : 0 ≤ r)
    (hsub : ∀ S : Set V, S.Nonempty → density (G.induce S) < r) :
    (listChromaticNumber G : ℝ) ≤ 2 * r + 1 :=
  (degenerate_of_induced_density_bound G hr hsub).listChromaticNumber_le

/-- Integer strict density bounds save the final one in the greedy bound.
This is the exact integrality step in the middle range of `finite:uniform`. -/
theorem choosable_of_induced_density_lt_half (k : ℕ) (hk : 0 < k)
    (hsub : ∀ S : Set V, S.Nonempty → density (G.induce S) < (k : ℝ) / 2) :
    Choosable G k := by
  classical
  have hc : Choosable G (k - 1 + 1) := by
    apply choosable_of_induced_degree_bound
    intro S hS
    letI : Nonempty S := hS.to_subtype
    obtain ⟨v, hv⟩ := exists_degree_lt_of_density_lt (G.induce S) (hsub S hS)
    have hv' : (Nat.card ((G.induce S).neighborSet v) : ℝ) < k := by
      simp only [degree_eq_nat_card_neighborSet] at hv
      linarith
    have hvnat : Nat.card ((G.induce S).neighborSet v) < k := by exact_mod_cast hv'
    refine ⟨v, ?_⟩
    rw [degree_eq_nat_card_neighborSet]
    omega
  simpa only [Nat.sub_add_cancel hk] using hc

/-- The corresponding integer list-chromatic bound, used with `k = 180t`. -/
theorem listChromaticNumber_le_of_induced_density_lt_half (k : ℕ) (hk : 0 < k)
    (hsub : ∀ S : Set V, S.Nonempty → density (G.induce S) < (k : ℝ) / 2) :
    listChromaticNumber G ≤ k :=
  listChromaticNumber_le_iff_choosable.mpr
    (choosable_of_induced_density_lt_half G k hk hsub)

end HadwigerConstant.Graph
