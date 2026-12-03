import HadwigerConstant.ReedSeymour.Components
import HadwigerConstant.ReedSeymour.PartitionMap
import HadwigerConstant.Graph.InducedFlatten

/-!
# Residual components as actual original vertex sets

Both Reed--Seymour refinements split a residual induced subgraph into
connected components. These are mapped back to the original vertices.
The resulting actual finite partition is connected and anticomplete.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def subtypeVertexEmbedding (X : Finset V) : (X : Set V) ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem map_univ_subtype (X : Finset V) :
    Finset.univ.map (subtypeVertexEmbedding X) = X := by
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩

noncomputable def inducedComponentPartition (X : Finset V) : Finpartition X :=
  (mapPartition (componentPartition (G.induce (X : Set V))) (subtypeVertexEmbedding X)).copy
    (map_univ_subtype X)

theorem inducedComponentPartition_parts (X : Finset V) :
    (inducedComponentPartition G X).parts =
      (componentPartition (G.induce (X : Set V))).parts.image
        (fun A => A.map (subtypeVertexEmbedding X)) := rfl

theorem inducedComponentPartition_connected (X : Finset V) :
    ConnectedParts G (inducedComponentPartition G X) := by
  intro i
  obtain ⟨A, hA, he⟩ := Finset.mem_image.mp i.property
  have hc := componentPartition_connected (G.induce (X : Set V)) ⟨A, hA⟩
  have heflat : flatSet X A = i.val := by
    letI : DecidableEq V := Classical.decEq V
    calc
      flatSet X A = A.map (subtypeVertexEmbedding X) := by
        ext v
        constructor
        · intro hv
          obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hv
          exact Finset.mem_map.mpr ⟨a, ha, he⟩
        · intro hv
          obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hv
          exact Finset.mem_image.mpr ⟨a, ha, he⟩
      _ = i.val := he
  rw [← heflat]
  exact hc.map (flattenIso G X A).toHom (flattenIso G X A).surjective

theorem inducedComponentPartition_anticomplete (X : Finset V)
    (i j : (inducedComponentPartition G X).parts) (hij : i ≠ j)
    (x : V) (hx : x ∈ i.val) (y : V) (hy : y ∈ j.val) : ¬ G.Adj x y := by
  obtain ⟨A, hA, heA⟩ := Finset.mem_image.mp i.property
  obtain ⟨B, hB, heB⟩ := Finset.mem_image.mp j.property
  rw [← heA] at hx
  rw [← heB] at hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  intro hab
  have hne : (⟨A, hA⟩ : (componentPartition (G.induce (X : Set V))).parts) ≠ ⟨B, hB⟩ := by
    intro h
    have he : A = B := congrArg Subtype.val h
    apply hij
    exact Subtype.ext (heA.symm.trans ((congrArg (fun C => C.map (subtypeVertexEmbedding X)) he).trans heB))
  have hedge : (touchingGraph (G := G.induce (X : Set V))
      (componentPartition (G.induce (X : Set V)))).Adj ⟨A, hA⟩ ⟨B, hB⟩ :=
    ⟨hne, a, ha, b, hb, hab⟩
  rw [component_touching_eq_bot] at hedge
  exact hedge

end HadwigerConstant.ReedSeymour
