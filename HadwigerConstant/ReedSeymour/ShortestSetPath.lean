import HadwigerConstant.Paths.WeightedShortcut
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Actual minimum paths between two vertex sets

Reed--Seymour Section2 chooses minimum N_i--cycle arms. This module
constructs the paths by well ordering their actual lengths. It proves
their unique end-set contacts and excludes literal index shortcuts.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {U A B : Set V}

def IsShortestSetPath (p : GraphPath G) : Prop :=
  p.start ∈ A ∧ p.finish ∈ B ∧ p.vertices ⊆ U ∧
    ∀ q : GraphPath G, q.start ∈ A → q.finish ∈ B → q.vertices ⊆ U → p.length ≤ q.length

theorem exists_shortest_set_path (h : ∃ p : GraphPath G,
    p.start ∈ A ∧ p.finish ∈ B ∧ p.vertices ⊆ U) :
    ∃ p : GraphPath G, IsShortestSetPath (U := U) (A := A) (B := B) p := by
  have hex : ∃ n : ℕ, ∃ p : GraphPath G,
      p.start ∈ A ∧ p.finish ∈ B ∧ p.vertices ⊆ U ∧ p.length = n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.length, p, hp.1, hp.2.1, hp.2.2, rfl⟩
  obtain ⟨p, ha, hb, hp, hlen⟩ := Nat.find_spec hex
  refine ⟨p, ha, hb, hp, ?_⟩
  intro q hqa hqb hq
  rw [hlen]
  exact Nat.find_min' hex ⟨q, hqa, hqb, hq, rfl⟩

namespace IsShortestSetPath

theorem start_unique {p : GraphPath G} (h : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (x : V) (hx : x ∈ p.vertices) (hxA : x ∈ A) : x = p.start := by
  by_contra hne
  have hlen := h.2.2.2 (p.dropUntil x hx) hxA h.2.1
    ((p.vertices_dropUntil_subset x hx).trans h.2.2.1)
  exact (not_lt_of_ge hlen) (p.length_dropUntil_lt x hx hne)

theorem finish_unique {p : GraphPath G} (h : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (x : V) (hx : x ∈ p.vertices) (hxB : x ∈ B) : x = p.finish := by
  by_contra hne
  have hlen := h.2.2.2 (p.takeUntil x hx) h.1 hxB
    ((p.vertices_takeUntil_subset x hx).trans h.2.2.1)
  exact (not_lt_of_ge hlen) (p.length_takeUntil_lt x hx hne)

theorem index_adjacent {p : GraphPath G} (h : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (i j : ℕ) (hij : i < j) (hj : j ≤ p.length)
    (hadj : G.Adj (p.walk.getVert i) (p.walk.getVert j)) : i + 1 = j := by
  by_contra hne
  have hgap : i + 1 < j := by omega
  let w : G.Walk p.start p.finish :=
    (p.walk.take i).append (SimpleGraph.Walk.cons hadj (p.walk.drop j))
  have hw : ∀ x ∈ w.support, x ∈ p.vertices := by
    intro x hx
    simp only [w, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (p.walk.isSubwalk_take i).support_subset hx
    · exact p.walk.getVert_mem_support i
    · exact (p.walk.isSubwalk_drop j).support_subset hx
  have hbound := h.2.2.2 (GraphPath.ofWalk w) h.1 h.2.1
    (fun x hx => h.2.2.1 (hw x (GraphPath.ofWalk_vertices_subset w hx)))
  have herase := GraphPath.ofWalk_length_le w
  have hlength : w.length < p.length := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
    change min i p.length + (p.length - j + 1) < p.length
    omega
  exact (not_lt_of_ge hbound) (herase.trans_lt hlength)

end IsShortestSetPath
end HadwigerConstant.ReedSeymour
