import HadwigerConstant.Paths.Systems
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distance levels along a shortest graph walk

Prefix subwalks of a shortest walk remain shortest. Their vertices
therefore have exactly their position as distance from the first vertex.
An edge changes this distance by at most one. These facts make the
three-neighbourhood packing in Section4 explicit.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths

universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V}

theorem shortest_walk_level (p : G.Walk x y) (hp : p.length = G.dist x y)
    (n : ℕ) (hn : n ≤ p.length) : G.dist x (p.getVert n) = n := by
  have h := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take n)
  simpa only [SimpleGraph.Walk.take_length, Nat.min_eq_left hn] using h.symm

theorem adjacent_distance_bounds (base : V) {u v : V} (huv : G.Adj u v) :
    G.dist base u ≤ G.dist base v + 1 ∧ G.dist base v ≤ G.dist base u + 1 := by
  rcases huv.diff_dist_adj (u := base) with h | h | h <;> omega

assert_no_sorry shortest_walk_level
assert_no_sorry adjacent_distance_bounds
#print axioms shortest_walk_level

end HadwigerConstant.Paths
