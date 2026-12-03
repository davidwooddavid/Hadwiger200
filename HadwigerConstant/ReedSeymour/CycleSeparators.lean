import HadwigerConstant.ReedSeymour.CycleDeletion
import HadwigerConstant.ReedSeymour.ShortestSetPath

/-!
# The source separating index f(v) and its actual shortest arms

Every vertex on a cycle in a minimal connected transversal separates
some N_i from the entire cycle. Shortest arms touch the cycle only at
their last vertex, so these separating indices are all distinct.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} {N : I → Finset V} {U : Finset V}

abbrev CycleVertices {a : V} (c : G.Walk a a) := (c.support.toFinset : Set V)

theorem exists_shortest_cycle_arm (hU : ConnectedTransversal (G := G) N U)
    {a : V} (c : G.Walk a a) (hCU : ∀ x ∈ c.support, x ∈ U) (i : I) :
    ∃ p : GraphPath G, IsShortestSetPath (U := (U : Set V))
      (A := (N i : Set V)) (B := (c.support.toFinset : Set V)) p := by
  obtain ⟨x, hxU, hxN⟩ := hU.2 i
  obtain ⟨p, hstart, hfinish, hp⟩ := exists_path_within hU.1 hxU
    (hCU a c.start_mem_support)
  apply exists_shortest_set_path
  refine ⟨p, ?_, ?_, hp⟩
  · rwa [hstart]
  · rw [hfinish]
    exact List.mem_toFinset.mpr c.start_mem_support

/-- The literal f(v) property asserted in source Section2. -/
theorem cycle_vertex_separates (hU : IsMinimumTransversal (G := G) N U)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hCU : ∀ x ∈ c.support, x ∈ U) (v : CycleVertices c) :
    ∃ i : I, ∀ {x y : V} (p : G.Walk x y), x ∈ N i → y ∈ c.support →
      (∀ z ∈ p.support, z ∈ U) → v.val ∈ p.support := by
  have hv : v.val ∈ c.support := List.mem_toFinset.mp v.property
  have hsub : c.support.toFinset.erase v.val ⊆ U.erase v.val := by
    intro x hx
    obtain ⟨hxv, hxC⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hxv, hCU x (List.mem_toFinset.mp hxC)⟩
  obtain ⟨C, hC⟩ := connected_subset_component hsub (cycle_delete_vertex_connected c hc v.val hv)
  have htarget : c.support.toFinset ⊆ insert v.val C.val := by
    intro x hx
    by_cases hxv : x = v.val
    · exact Finset.mem_insert.mpr (Or.inl hxv)
    · exact Finset.mem_insert.mpr (Or.inr (hC (Finset.mem_erase.mpr ⟨hxv, hx⟩)))
  obtain ⟨i, hi⟩ := minimum_transversal_separator N hU v.val (hCU v.val hv) C htarget
  exact ⟨i, fun p hx hy hp => hi p hx (List.mem_toFinset.mpr hy) hp⟩

/-- The actual separating index, chosen once for each cycle vertex. -/
noncomputable def separatingIndex (hU : IsMinimumTransversal (G := G) N U)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hCU : ∀ x ∈ c.support, x ∈ U)
    (v : CycleVertices c) : I := (cycle_vertex_separates hU c hc hCU v).choose

theorem separatingIndex_separates (hU : IsMinimumTransversal (G := G) N U)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hCU : ∀ x ∈ c.support, x ∈ U)
    (v : CycleVertices c) {x y : V} (p : G.Walk x y)
    (hx : x ∈ N (separatingIndex hU c hc hCU v)) (hy : y ∈ c.support)
    (hp : ∀ z ∈ p.support, z ∈ U) : v.val ∈ p.support :=
  (cycle_vertex_separates hU c hc hCU v).choose_spec p hx hy hp

/-- The source shortest-path argument proves f injective, with no
assumption about how the indices were chosen beyond their separator property. -/
theorem separatingIndex_injective (hU : IsMinimumTransversal (G := G) N U)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hCU : ∀ x ∈ c.support, x ∈ U) :
    Function.Injective (separatingIndex hU c hc hCU) := by
  intro v w hvw
  obtain ⟨p, hp⟩ := exists_shortest_cycle_arm hU.1 c hCU (separatingIndex hU c hc hCU v)
  have hvP := separatingIndex_separates hU c hc hCU v p.walk hp.1
    (List.mem_toFinset.mp hp.2.1) hp.2.2.1
  have hwP := separatingIndex_separates hU c hc hCU w p.walk
    (by rw [← hvw]; exact hp.1) (List.mem_toFinset.mp hp.2.1) hp.2.2.1
  have hvEnd := hp.finish_unique v.val hvP v.property
  have hwEnd := hp.finish_unique w.val hwP w.property
  exact Subtype.ext (hvEnd.trans hwEnd.symm)

/-- Every cycle vertex has a literal shortest arm ending exactly there. -/
theorem exists_indexed_cycle_arms (hU : IsMinimumTransversal (G := G) N U)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hCU : ∀ x ∈ c.support, x ∈ U) :
    ∃ arms : CycleVertices c → GraphPath G, ∀ v,
      IsShortestSetPath (U := (U : Set V))
        (A := (N (separatingIndex hU c hc hCU v) : Set V))
        (B := (c.support.toFinset : Set V)) (arms v) ∧ (arms v).finish = v.val := by
  have hex (v : CycleVertices c) : ∃ p : GraphPath G,
      IsShortestSetPath (U := (U : Set V))
        (A := (N (separatingIndex hU c hc hCU v) : Set V))
        (B := (c.support.toFinset : Set V)) p ∧ p.finish = v.val := by
    obtain ⟨p, hp⟩ := exists_shortest_cycle_arm hU.1 c hCU (separatingIndex hU c hc hCU v)
    have hvP := separatingIndex_separates hU c hc hCU v p.walk hp.1
      (List.mem_toFinset.mp hp.2.1) hp.2.2.1
    exact ⟨p, hp, (hp.finish_unique v.val hvP v.property).symm⟩
  exact ⟨fun v => (hex v).choose, fun v => (hex v).choose_spec⟩

end HadwigerConstant.ReedSeymour
