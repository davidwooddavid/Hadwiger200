import HadwigerConstant.Paths.Systems
import HadwigerConstant.Graph.CliqueModel

/-!
# Splitting a nontrivial path into two rooted adjacent branches

The last paragraph of8.8 splits each matching path at one of its edges.
We choose its first edge. The initial branch is its first vertex and the
other branch is the remaining path, so both prescribed roots are retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The actual two connected branch supports obtained by splitting a path. -/
structure EndSplit (p : GraphPath G) where
  side : Bool → Set V
  connected : ∀ b, (G.induce (side b)).Connected
  disjoint : Disjoint (side false) (side true)
  start_mem : p.start ∈ side false
  finish_mem : p.finish ∈ side true
  within : ∀ b, side b ⊆ p.vertices
  adjacent : ∃ x ∈ side false, ∃ y ∈ side true, G.Adj x y

/-- Every simple path with distinct ends can be split at an actual edge. -/
theorem exists_end_split (p : GraphPath G) (hne : p.start ≠ p.finish) : Nonempty (EndSplit p) := by
  rcases p with ⟨a, b, w, hw⟩
  cases w with
  | nil => exact (hne rfl).elim
  | @cons a c b h w =>
      let q : GraphPath G := ⟨c, b, w, hw.of_cons⟩
      have ha : a ∉ w.support := (SimpleGraph.Walk.cons_isPath_iff h w).mp hw |>.2
      refine ⟨{
        side := fun z => match z with | false => {a} | true => q.vertices
        connected := ?_
        disjoint := ?_
        start_mem := Set.mem_singleton a
        finish_mem := q.finish_mem
        within := ?_
        adjacent := ⟨a, Set.mem_singleton a, c, q.start_mem, h⟩ }⟩
      · intro z
        cases z
        · exact (Graph.singletonCliqueModel G a).connected 0
        · exact q.connected_vertices
      · apply Set.disjoint_left.mpr
        intro v hv hvq
        have heq : v = a := Set.mem_singleton_iff.mp hv
        subst v
        exact ha hvq
      · intro z v hv
        cases z
        · have heq : v = a := Set.mem_singleton_iff.mp hv
          subst v
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem a hv

end HadwigerConstant.Paths
