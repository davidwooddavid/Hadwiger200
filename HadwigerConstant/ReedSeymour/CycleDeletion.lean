import HadwigerConstant.ReedSeymour.MinimalTransversal
import HadwigerConstant.Paths.ConnectedSupport

/-!
# Deleting a cycle vertex leaves a connected set

This is the concrete component used in Reed--Seymour's choice of f(v).
The remaining cycle vertices lie in one actual component of U minus v.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem cycle_delete_base_connected {a : V} (c : G.Walk a a) (hc : c.IsCycle) :
    (G.induce ((c.support.toFinset.erase a : Finset V) : Set V)).Connected := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons a b _ hab p =>
    have hp := ((SimpleGraph.Walk.cons_isCycle_iff p hab).mp hc).1
    have hlen : 0 < p.length := by
      have h3 := hc.three_le_length
      simp only [SimpleGraph.Walk.length_cons] at h3
      omega
    have hn : ¬ p.reverse.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr
      (by simpa only [SimpleGraph.Walk.length_reverse] using hlen)
    let q := p.reverse.tail
    have hcons : a :: q.support = p.reverse.support := SimpleGraph.Walk.cons_support_tail hn
    have ha : a ∉ q.support := by
      have hnodup := hp.reverse.support_nodup
      rw [← hcons] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    have hmem (x : V) : x ∈ p.support ↔ x = a ∨ x ∈ q.support := by
      calc
        x ∈ p.support ↔ x ∈ p.reverse.support := by
          simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        _ ↔ x = a ∨ x ∈ q.support := by rw [← hcons, List.mem_cons]
    have heq : ({x | x ∈ q.support} : Set V) =
        ((SimpleGraph.Walk.cons hab p).support.toFinset.erase a : Set V) := by
      ext x
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_erase, List.mem_toFinset,
        SimpleGraph.Walk.support_cons, List.mem_cons, hmem]
      constructor
      · intro hx
        exact ⟨fun he => ha (he ▸ hx), Or.inr (Or.inr hx)⟩
      · rintro ⟨hne, hx | hx | hx⟩
        · exact (hne hx).elim
        · exact (hne hx).elim
        · exact hx
    rw [← heq]
    exact q.connected_induce_support

theorem cycle_delete_vertex_connected {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (v : V) (hv : v ∈ c.support) :
    (G.induce ((c.support.toFinset.erase v : Finset V) : Set V)).Connected := by
  have hrot := (SimpleGraph.Walk.isCycle_rotate hv).mpr hc
  have hconn := cycle_delete_base_connected (c.rotate v hv) hrot
  have heq : (c.rotate v hv).support.toFinset.erase v = c.support.toFinset.erase v := by
    ext x
    simp only [Finset.mem_erase, List.mem_toFinset, SimpleGraph.Walk.mem_support_rotate_iff]
  rwa [heq] at hconn

theorem connected_subset_component {X Z : Finset V} (hZX : Z ⊆ X)
    (hZ : (G.induce (Z : Set V)).Connected) :
    ∃ C : (inducedComponentPartition G X).parts, Z ⊆ C.val := by
  obtain ⟨z⟩ := hZ.nonempty
  obtain ⟨C, hC, hzC⟩ := (inducedComponentPartition G X).exists_mem (hZX z.property)
  refine ⟨⟨C, hC⟩, ?_⟩
  intro w hw
  obtain ⟨p, hstart, hfinish, hp⟩ := exists_path_within hZ z.property hw
  have hs : p.start ∈ C := by rwa [hstart]
  have hlast := part_walk_closed (inducedComponentPartition G X)
    (inducedComponentPartition_anticomplete G X) ⟨C, hC⟩ p.walk
    (fun x hx => hZX (hp hx)) hs
  rwa [hfinish] at hlast

end HadwigerConstant.ReedSeymour
