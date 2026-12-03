import HadwigerConstant.Knitting.InducedPaths
import HadwigerConstant.Graph.ConnectedUnions
import HadwigerConstant.Knitting.TerminalTrees

/-!
# The selected-neighbour replacement in the first forest exchange

A shortest path from a terminal to the external vertex's neighbours
contains no other neighbour. Joining these paths to the external vertex
gives an actual connected candidate. Its only old neighbours are the
selected endpoints, of which there is at most one per terminal.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open scoped Classical
open Paths Graph

universe u
variable {V : Type u} {G : SimpleGraph V}

structure FirstNeighborPath (G : SimpleGraph V) (A : Finset V) (u r : V) where
  path : GraphPath G
  start_eq : path.start = r
  subset : path.vertices ⊆ (A : Set V)
  finish_adj : G.Adj u path.finish
  only_neighbor : ∀ v ∈ path.vertices, G.Adj u v → v = path.finish

theorem exists_firstNeighborPath (A : Finset V) (u r : V) (hr : r ∈ A)
    (hA : (G.induce (A : Set V)).Connected) (hactive : ∃ z ∈ A, G.Adj u z) :
    Nonempty (FirstNeighborPath G A u r) := by
  let ar : (A : Set V) := ⟨r, hr⟩
  obtain ⟨z, hz, huz⟩ := hactive
  let az : (A : Set V) := ⟨z, hz⟩
  obtain ⟨walk, hwalk⟩ := hA.exists_isPath ar az
  let q : GraphPath (G.induce (A : Set V)) := ⟨ar, az, walk, hwalk⟩
  let A₀ : Set (A : Set V) := {ar}
  let B₀ : Set (A : Set V) := {x | G.Adj u x.val}
  let Q : PathSystem (G.induce (A : Set V)) A₀ B₀ 1 := {
    path := fun _ => q
    start_mem := by intro i; exact Set.mem_singleton ar
    finish_mem := by intro i; exact huz
    disjoint := by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim }
  obtain ⟨Q', hQ'⟩ := PathSystem.exists_minimum ⟨Q⟩
  let i : Fin 1 := ⟨0, by omega⟩
  let p := liftInducedPath (Q'.path i)
  have hs : (Q'.path i).start = ar := Set.mem_singleton_iff.mp (Q'.start_mem i)
  refine ⟨⟨p, ?_, ?_, ?_, ?_⟩⟩
  · exact congrArg Subtype.val hs
  · intro v hv
    obtain ⟨x, _, rfl⟩ := liftInducedPath_vertices (Q'.path i) ▸ hv
    exact x.property
  · exact Q'.finish_mem i
  · intro v hv hadj
    obtain ⟨x, hx, rfl⟩ := liftInducedPath_vertices (Q'.path i) ▸ hv
    exact congrArg Subtype.val (hQ'.finish_unique Q' i x hx hadj)

variable [Fintype V]

noncomputable def prunedStar {A R : Finset V} {u : V} (paths : ∀ r : R, FirstNeighborPath G A u r.val) : Finset V :=
  insert u (Finset.univ.biUnion (fun r : R => (paths r).path.vertices.toFinset))

noncomputable def selectedNeighbors {A R : Finset V} {u : V} (paths : ∀ r : R, FirstNeighborPath G A u r.val) : Finset V :=
  Finset.univ.image (fun r : R => (paths r).path.finish)

omit [Fintype V] in
theorem selectedNeighbors_card {A R : Finset V} {u : V} (paths : ∀ r : R, FirstNeighborPath G A u r.val) :
    (selectedNeighbors paths).card ≤ R.card := by
  exact (Finset.card_image_le).trans_eq (by simp)

theorem prunedStar_contains {A R : Finset V} {u : V} (paths : ∀ r : R, FirstNeighborPath G A u r.val) :
    R ⊆ prunedStar paths := by
  intro r hr
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨r, hr⟩, Finset.mem_univ _, ?_⟩
  apply Set.mem_toFinset.mpr
  have h := (paths ⟨r, hr⟩).path.start_mem
  rw [(paths ⟨r, hr⟩).start_eq] at h
  exact h

theorem prunedStar_subset {A R : Finset V} {u : V} (paths : ∀ r : R, FirstNeighborPath G A u r.val) :
    prunedStar paths ⊆ insert u A := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact Finset.mem_insert_self _ _
  · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_insert_of_mem ((paths r).subset (Set.mem_toFinset.mp hr))

theorem prunedStar_only_selected {A R : Finset V} {u : V}
    (paths : ∀ r : R, FirstNeighborPath G A u r.val) (v : V)
    (hv : v ∈ prunedStar paths) (hadj : G.Adj u v) : v ∈ selectedNeighbors paths := by
  rcases Finset.mem_insert.mp hv with hv | hv
  · exact (hadj.ne hv.symm).elim
  · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ((paths r).only_neighbor v (Set.mem_toFinset.mp hr) hadj).symm⟩

theorem prunedStar_connected {A R : Finset V} {u : V}
    (paths : ∀ r : R, FirstNeighborPath G A u r.val) :
    (G.induce (prunedStar paths : Set V)).Connected := by
  apply G.induce_connected_of_patches u (Finset.mem_insert_self _ _)
  intro v hv
  rcases Finset.mem_insert.mp hv with hv | hv
  · subst v
    exact ⟨{u}, by intro x hx; exact Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp hx)),
      Set.mem_singleton _, Set.mem_singleton _, SimpleGraph.Reachable.refl _⟩
  · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hv
    have hbase : (G.induce ({u} : Set V)).Connected := (singletonCliqueModel G u).connected 0
    have hconn := SimpleGraph.connected_induce_union hbase.preconnected
      (paths r).path.connected_vertices.preconnected (Set.mem_singleton u)
      (paths r).path.finish_mem (paths r).finish_adj
    refine ⟨{u} ∪ (paths r).path.vertices, ?_, Or.inl (Set.mem_singleton _),
      Or.inr (Set.mem_toFinset.mp hr), hconn.preconnected _ _⟩
    intro x hx
    rcases hx with hx | hx
    · exact Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp hx))
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_univ _, Set.mem_toFinset.mpr hx⟩)

theorem selectedNeighbors_subset {A R : Finset V} {u : V}
    (paths : ∀ r : R, FirstNeighborPath G A u r.val) :
    selectedNeighbors paths ⊆ G.neighborFinset u ∩ A := by
  intro v hv
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr (paths r).finish_adj,
    (paths r).subset (paths r).path.finish_mem⟩

/-- The replacement omits every unselected neighbour and adds only the outside vertex. -/
theorem prunedStar_card_bound {A R : Finset V} {u : V}
    (paths : ∀ r : R, FirstNeighborPath G A u r.val) (hu : u ∉ A) :
    (prunedStar paths).card + (G.neighborFinset u ∩ A).card ≤ A.card + 1 + R.card := by
  let bad := (G.neighborFinset u ∩ A) \ selectedNeighbors paths
  have hbA : bad ⊆ A := by intro v hv; exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
  have hsub : prunedStar paths ⊆ insert u (A \ bad) := by
    intro v hv
    rcases Finset.mem_insert.mp ((prunedStar_subset paths) hv) with rfl | hvA
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_sdiff.mpr
      refine ⟨hvA, ?_⟩
      intro hvbad
      obtain ⟨hvN, hvsel⟩ := Finset.mem_sdiff.mp hvbad
      exact hvsel (prunedStar_only_selected paths v hv ((G.mem_neighborFinset u _).mp (Finset.mem_inter.mp hvN).1))
  have hnot : u ∉ A \ bad := fun h => hu (Finset.mem_sdiff.mp h).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  have hcA := Finset.card_sdiff_add_card_eq_card hbA
  have hcN := Finset.card_sdiff_add_card_eq_card (selectedNeighbors_subset paths)
  have hsel := selectedNeighbors_card paths
  change (A \ bad).card + bad.card = A.card at hcA
  change bad.card + (selectedNeighbors paths).card = (G.neighborFinset u ∩ A).card at hcN
  omega

theorem exists_pruned_terminalTree {A R : Finset V} {u : V} (hR : R.Nonempty) (hu : u ∉ A)
    (paths : ∀ r : R, FirstNeighborPath G A u r.val) :
    ∃ T : TerminalTree G R, T.vertices ⊆ insert u A ∧
      T.vertices.card + (G.neighborFinset u ∩ A).card ≤ A.card + 1 + R.card := by
  obtain ⟨T, hT⟩ := exists_terminalTree R (prunedStar paths) hR
    (prunedStar_contains paths) (prunedStar_connected paths)
  refine ⟨T, hT.trans (prunedStar_subset paths), ?_⟩
  have hc := prunedStar_card_bound paths hu
  have hle := Finset.card_le_card hT
  omega

assert_no_sorry exists_firstNeighborPath
assert_no_sorry prunedStar_only_selected
assert_no_sorry prunedStar_connected
assert_no_sorry exists_pruned_terminalTree
#print axioms prunedStar_connected

end HadwigerConstant.Knitting
