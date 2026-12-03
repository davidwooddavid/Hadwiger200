import HadwigerConstant.IntermediateDensity.ConnectorSelection
import HadwigerConstant.SmallGraphs.ConnectedAttachments

/-!
# Actual connected enlarged branches for the 90t proof

Each non-root component is joined to the chosen root component by its
own reserve vertex and two actual edges. The resulting branch contains
the entire original set and only the connectors allocated to that set.
-/
set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t : ℕ}

noncomputable def enlargedBranch (B : Fin t→Finset V) (r : ∀ i,(B i : Set V))
    (f : ConnectorIndex G B r→V) (i : Fin t) : Set V :=
  (B i : Set V) ∪ {v | ∃ C : OtherComponent G (B i) (r i),v=f ⟨i,C⟩}

theorem enlargedBranch_connected (B : Fin t→Finset V) (r : ∀ i,(B i : Set V))
    (f : ConnectorIndex G B r→V)
    (hRoot : ∀ c,G.Adj (r c.1).val (f c))
    (hRep : ∀ c,G.Adj (componentRepresentative G (B c.1) c.2.val).val (f c))
    (i : Fin t) : (G.induce (enlargedBranch B r f i)).Connected := by
  let H := G.induce (B i : Set V)
  let base : Set V := Subtype.val '' (rootComponent G (B i) (r i)).supp
  let piece (C : OtherComponent G (B i) (r i)) : Set V :=
    (Subtype.val '' C.val.supp) ∪ {f ⟨i,C⟩}
  have hBase : (G.induce base).Connected := component_ambient_connected G (B i) _
  have hPiece (C : OtherComponent G (B i) (r i)) : (G.induce (piece C)).Connected := by
    have hc := component_ambient_connected G (B i) C.val
    have hs : (G.induce ({f ⟨i,C⟩} : Set V)).Connected := by simp
    exact SimpleGraph.connected_induce_union hc.preconnected hs.preconnected
      (⟨componentRepresentative G (B i) C.val,
        componentRepresentative_mem G (B i) C.val,rfl⟩)
      (Set.mem_singleton _) (hRep ⟨i,C⟩)
  have hEdge (C : OtherComponent G (B i) (r i)) :
      ∃ x ∈ base,∃ y ∈ piece C,G.Adj x y := by
    refine ⟨(r i).val,⟨r i,?_,rfl⟩,f ⟨i,C⟩,Or.inr rfl,hRoot ⟨i,C⟩⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hConn := SmallGraphs.connected_union_with_edges base piece hBase hPiece hEdge
  have heq : base ∪ {v | ∃ C,v ∈ piece C}=enlargedBranch B r f i := by
    ext v
    constructor
    · rintro (⟨w,_hw,rfl⟩ | ⟨C,(⟨w,_hw,rfl⟩ | hv)⟩)
      · exact Or.inl w.property
      · exact Or.inl w.property
      · exact Or.inr ⟨C,hv⟩
    · rintro (hv | ⟨C,rfl⟩)
      · let w : (B i : Set V) := ⟨v,hv⟩
        let C := H.connectedComponentMk w
        by_cases hc : C=rootComponent G (B i) (r i)
        · left
          refine ⟨w,?_,rfl⟩
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hc
        · right
          refine ⟨⟨C,hc⟩,Or.inl ⟨w,?_,rfl⟩⟩
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
      · exact Or.inr ⟨C,Or.inr rfl⟩
  rwa [heq] at hConn

end HadwigerConstant.IntermediateDensity
