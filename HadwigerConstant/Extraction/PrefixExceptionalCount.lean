import HadwigerConstant.Graph.ManyNeighbours
import HadwigerConstant.Extraction.ReserveParameters
import Mathlib.Data.Nat.Choose.Cast

/-!
# The actual constrained vertices in the reserved-palette argument

The exceptional set consists precisely of the outside vertices with at
least h neighbours in the prefix. Lemma6.2 bounds this set by the pairs
of prefix vertices. The remaining inequalities supply the finite union
budget used by the actual reservation in Lemma7.4.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem prefix_constraint_count (D : Finset V) (h k : ℕ)
    (hh : 2 ≤ h) (hno : ¬ HasCliqueMinor G h)
    (hD : D.card ≤ 2 * k) (hk : (k : ℝ) ≤ 8 * h) :
    ((D.card + (manyNeighbourVertices (G := G) D h).card : ℕ) : ℝ) ≤
      144 * (h : ℝ) ^ 2 := by
  classical
  have hT := many_neighbours_bound (G := G) D h hh hno
  have hT' : ((manyNeighbourVertices (G := G) D h).card : ℝ) ≤
      (D.card.choose 2 : ℝ) := by exact_mod_cast hT
  rw [Nat.cast_choose_two] at hT'
  have hD' : (D.card : ℝ) ≤ 2 * k := by exact_mod_cast hD
  have hj0 : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hh1 : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hjh : (D.card : ℝ) ≤ 16 * h := by linarith
  have hsq : (D.card : ℝ) ^ 2 ≤ (16 * (h : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hj0 hjh 2
  have hh_sq : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
  push_cast
  nlinarith

theorem outside_prefix_neighbours_lt (D : Finset V) (h : ℕ) (v : V)
    (hvD : v ∉ D) (hvT : v ∉ manyNeighbourVertices (G := G) D h) :
    (D.filter (fun x => G.Adj v x)).card < h := by
  classical
  by_contra hn
  apply hvT
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvD⟩, ?_⟩
  rw [neighbour_intersection_eq_filter]
  omega

assert_no_sorry prefix_constraint_count
assert_no_sorry outside_prefix_neighbours_lt
#print axioms prefix_constraint_count
#print axioms outside_prefix_neighbours_lt

end HadwigerConstant.Extraction
