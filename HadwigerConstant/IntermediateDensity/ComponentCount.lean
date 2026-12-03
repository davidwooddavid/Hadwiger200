import HadwigerConstant.Graph.ComponentDegrees
import HadwigerConstant.Graph.GroupPorts

/-!
# The actual small sets in the 90t proof have at most five components

Every component of a graph with minimum degree at least 5 contains at
least 6 vertices. Disjoint component representatives give an injection
from six copies of the component set into the actual vertex set.
-/
set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

theorem component_count_le_five (hn : Fintype.card V ≤ 35) (hd : ∀ v,5 ≤ G.degree v) :
    Nat.card G.ConnectedComponent ≤ 5 := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have he (C : G.ConnectedComponent) : Nonempty (Fin 6 ↪ C.supp) :=
    Function.Embedding.nonempty_of_card_le (by
      have hc : 6 ≤ Nat.card C.supp := by
        simpa only [←Nat.card_eq_fintype_card,Nat.reduceAdd] using component_order_lower G C 5 hd
      simpa only [Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.card_fin] using hc)
  let e (C : G.ConnectedComponent) : Fin 6 ↪ C.supp := Classical.choice (he C)
  let f : G.ConnectedComponent × Fin 6→V := fun x => (e x.1 x.2).val
  have hf : Function.Injective f := by
    rintro ⟨C,i⟩ ⟨D,j⟩ h
    change (e C i).val=(e D j).val at h
    have hCD : C=D := by
      have hx := (C.mem_supp_iff _).mp (e C i).property
      have hy := (D.mem_supp_iff _).mp (e D j).property
      rw [h] at hx
      exact hx.symm.trans hy
    subst D
    have hij : i=j := (e C).injective (Subtype.ext h)
    subst j
    rfl
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  rw [Nat.card_eq_fintype_card]
  omega

/-- The component is mapped to literal ambient vertices of the original
induced set. No connectivity information is lost at the subtype boundary. -/
theorem component_ambient_connected (B : Finset V)
    (C : (G.induce (B : Set V)).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected :=
  connected_induce_subtype_image C.connected_toSimpleGraph

end HadwigerConstant.IntermediateDensity
