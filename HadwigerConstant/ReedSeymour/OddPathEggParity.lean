import HadwigerConstant.ReedSeymour.InducedConnector
import HadwigerConstant.ReedSeymour.Touching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# The two actual parity classes of an induced path

Reed--Seymour Claim(1) absorbs the heavier alternating class. The classes
are literal finite subsets of the path. Their independence, endpoint
membership, disjoint union and exact weight identity are proved here.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical BigOperators
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

noncomputable def pathVertexSet (p : GraphPath G) : Finset V := p.walk.support.toFinset
noncomputable def pathIndex (p : GraphPath G) (v : V) : ℕ := p.walk.support.idxOf v
noncomputable def pathParityClass (p : GraphPath G) (b : ℕ) : Finset V :=
  (pathVertexSet p).filter (fun v => pathIndex p v % 2 = b)

theorem pathIndex_le (p : GraphPath G) {v : V} (hv : v ∈ p.vertices) :
    pathIndex p v ≤ p.length := by
  have h := List.idxOf_lt_length_of_mem hv
  simpa only [pathIndex, GraphPath.length, SimpleGraph.Walk.length_support, Nat.lt_add_one_iff] using h

theorem getVert_pathIndex (p : GraphPath G) {v : V} (hv : v ∈ p.vertices) :
    p.walk.getVert (pathIndex p v) = v := p.walk.getVert_support_idxOf hv

theorem pathIndex_getVert (p : GraphPath G) (i : ℕ) (hi : i ≤ p.length) :
    pathIndex p (p.walk.getVert i) = i := by
  exact p.simple.getVert_injOn (pathIndex_le p (p.walk.getVert_mem_support i)) hi
    (getVert_pathIndex p (p.walk.getVert_mem_support i))

theorem chordless_path_indices {p : GraphPath G} (h : p.walk.IsChordless)
    {x y : V} (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) (hxy : G.Adj x y) :
    pathIndex p x + 1 = pathIndex p y ∨ pathIndex p y + 1 = pathIndex p x := by
  have ht : p.walk.toSubgraph.Adj x y :=
    SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr (h.mem_edges hx hy hxy)
  obtain ⟨k, he, hk⟩ := p.walk.toSubgraph_adj_iff.mp ht
  change k < p.length at hk
  have hix := getVert_pathIndex p hx
  have hiy := getVert_pathIndex p hy
  rcases Sym2.eq_iff.mp he with ⟨hkx, hky⟩ | ⟨hky, hkx⟩
  · have ha := p.simple.getVert_injOn (show k ≤ p.length by omega) (pathIndex_le p hx)
      (hkx.trans hix.symm)
    have hb := p.simple.getVert_injOn (show k + 1 ≤ p.length by omega) (pathIndex_le p hy)
      (hky.trans hiy.symm)
    exact Or.inl (by omega)
  · have ha := p.simple.getVert_injOn (show k ≤ p.length by omega) (pathIndex_le p hy)
      (hky.trans hiy.symm)
    have hb := p.simple.getVert_injOn (show k + 1 ≤ p.length by omega) (pathIndex_le p hx)
      (hkx.trans hix.symm)
    exact Or.inr (by omega)

theorem pathParityClass_subset (p : GraphPath G) (b : ℕ) :
    pathParityClass p b ⊆ pathVertexSet p := Finset.filter_subset _ _

theorem pathParityClass_independent (p : GraphPath G) (h : p.walk.IsChordless) (b : ℕ) :
    G.IsIndepSet (pathParityClass p b : Set V) := by
  intro x hx y hy _ hxy
  obtain ⟨hxP, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP, hyb⟩ := Finset.mem_filter.mp hy
  have hxV : x ∈ p.vertices := List.mem_toFinset.mp hxP
  have hyV : y ∈ p.vertices := List.mem_toFinset.mp hyP
  rcases chordless_path_indices h hxV hyV hxy with he | he <;> omega

theorem pathParityClasses_disjoint (p : GraphPath G) :
    Disjoint (pathParityClass p 0) (pathParityClass p 1) := by
  apply Finset.disjoint_left.mpr
  intro v hv0 hv1
  have h0 := (Finset.mem_filter.mp hv0).2
  have h1 := (Finset.mem_filter.mp hv1).2
  omega

theorem pathParityClasses_union (p : GraphPath G) :
    pathParityClass p 0 ∪ pathParityClass p 1 = pathVertexSet p := by
  ext v
  simp only [pathParityClass, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hv
    have hmod := Nat.mod_lt (pathIndex p v) (by omega : 0 < 2)
    by_cases h0 : pathIndex p v % 2 = 0
    · exact Or.inl ⟨hv, h0⟩
    · exact Or.inr ⟨hv, by omega⟩

theorem pathParityClasses_weight (p : GraphPath G) (w : V → ℝ) :
    vertexWeight w (pathParityClass p 0) + vertexWeight w (pathParityClass p 1) =
      vertexWeight w (pathVertexSet p) := by
  rw [← pathParityClasses_union p]
  simp only [vertexWeight, Finset.sum_union (pathParityClasses_disjoint p)]

theorem pathParityClass_one_avoids_start (p : GraphPath G) : p.start ∉ pathParityClass p 1 := by
  intro hv
  have h := (Finset.mem_filter.mp hv).2
  have he : pathIndex p p.start = 0 := by
    simpa only [SimpleGraph.Walk.getVert_zero] using pathIndex_getVert p 0 (Nat.zero_le _)
  omega

theorem pathParityClass_zero_avoids_finish (p : GraphPath G) (hOdd : Odd p.length) :
    p.finish ∉ pathParityClass p 0 := by
  intro hv
  have h := (Finset.mem_filter.mp hv).2
  have he : pathIndex p p.finish = p.length := by
    simpa only [GraphPath.length, SimpleGraph.Walk.getVert_length] using pathIndex_getVert p p.length le_rfl
  have ho := Nat.odd_iff.mp hOdd
  omega

end HadwigerConstant.ReedSeymour
