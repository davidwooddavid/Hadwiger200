import HadwigerConstant.Wollan.BoundaryPieces
import HadwigerConstant.ReedSeymour.PartWalkClosure

/-!
# Every outside component has an actual boundary neighbour

For a branch connected in the separator completion, every component
outside the separator touches a boundary vertex by an original edge.
This supplies the actual assignments used to split Wollan's branches.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph ReedSeymour
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {S B : Finset V}

theorem component_has_boundary_neighbour (hBS : B ⊆ S) (hB : B.Nonempty)
    (hS : (H.induce (S : Set V)).Connected)
    (hOriginal : ∀ x ∈ S \ B, ∀ y ∈ S, H.Adj x y → G.Adj x y)
    (C : (inducedComponentPartition G (S \ B)).parts) :
    ∃ b : B, ∃ z ∈ C.val, G.Adj b.val z := by
  obtain ⟨x, hx⟩ := (inducedComponentPartition G (S \ B)).nonempty_of_mem_parts C.property
  obtain ⟨b, hb⟩ := hB
  have hxSB := (inducedComponentPartition G (S \ B)).subset C.property hx
  have hxS := (Finset.mem_sdiff.mp hxSB).1
  have hbC : b ∉ C.val := by
    intro h
    exact (Finset.mem_sdiff.mp ((inducedComponentPartition G (S \ B)).subset C.property h)).2 hb
  obtain ⟨p⟩ := hS.preconnected ⟨x, hxS⟩ ⟨b, hBS hb⟩
  obtain ⟨d, _hd, hFirst, hLast⟩ := p.exists_boundary_dart
    {v : (S : Set V) | v.val ∈ C.val} hx hbC
  have hFirstSB := (inducedComponentPartition G (S \ B)).subset C.property hFirst
  have hEdge : G.Adj d.fst.val d.snd.val :=
    hOriginal _ hFirstSB _ d.snd.property d.adj
  have hLastB : d.snd.val ∈ B := by
    by_contra hn
    have hLastSB : d.snd.val ∈ S \ B := Finset.mem_sdiff.mpr ⟨d.snd.property, hn⟩
    have hLastC := part_closed_of_adj (inducedComponentPartition G (S \ B))
      (inducedComponentPartition_anticomplete G (S \ B)) C hFirst hLastSB hEdge
    exact hLast hLastC
  exact ⟨⟨d.snd.val, hLastB⟩, d.fst.val, hFirst, hEdge.symm⟩

noncomputable def componentBoundaryOwner (hBS : B ⊆ S) (hB : B.Nonempty)
    (hS : (H.induce (S : Set V)).Connected)
    (hOriginal : ∀ x ∈ S \ B, ∀ y ∈ S, H.Adj x y → G.Adj x y)
    (C : (inducedComponentPartition G (S \ B)).parts) : B :=
  (component_has_boundary_neighbour hBS hB hS hOriginal C).choose

theorem componentBoundaryOwner_edge (hBS : B ⊆ S) (hB : B.Nonempty)
    (hS : (H.induce (S : Set V)).Connected)
    (hOriginal : ∀ x ∈ S \ B, ∀ y ∈ S, H.Adj x y → G.Adj x y)
    (C : (inducedComponentPartition G (S \ B)).parts) :
    ∃ z ∈ C.val, G.Adj (componentBoundaryOwner hBS hB hS hOriginal C).val z :=
  (component_has_boundary_neighbour hBS hB hS hOriginal C).choose_spec

end HadwigerConstant.Wollan
