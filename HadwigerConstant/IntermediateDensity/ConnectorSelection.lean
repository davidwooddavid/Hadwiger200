import HadwigerConstant.IntermediateDensity.ComponentChoices
import HadwigerConstant.Graph.ContractionCounts

/-! # Greedy distinct reserve vertices for the actual component pairs -/
set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t : ℕ}

theorem exists_component_connectors (S R : Finset V) (B : Fin t→Finset V)
    (r : ∀ i,(B i : Set V))
    (hB : ∀ i,B i ⊆ S) (hn : ∀ i,(B i).card ≤ 35)
    (hd : ∀ i v,5 ≤ (G.induce (B i : Set V)).degree v)
    (hcommon : ∀ v ∈ S,∀ w ∈ S,v ≠ w→5*t<(R ∩ commonNeighbours G v w).card) :
    ∃ f : ConnectorIndex G B r→V,Function.Injective f ∧
      ∀ c,f c ∈ R ∧ G.Adj (r c.1).val (f c) ∧
        G.Adj (componentRepresentative G (B c.1) c.2.val).val (f c) := by
  letI : Fintype (ConnectorIndex G B r) := Fintype.ofFinite _
  let L (c : ConnectorIndex G B r) := R ∩ commonNeighbours G (r c.1).val
    (componentRepresentative G (B c.1) c.2.val).val
  have hCount : Fintype.card (ConnectorIndex G B r) ≤ 4*t := by
    simpa only [←Nat.card_eq_fintype_card] using connector_index_card G B r hn hd
  have hSize (c : ConnectorIndex G B r) : Fintype.card (ConnectorIndex G B r) ≤ (L c).card := by
    have hc := hcommon (r c.1).val (hB c.1 (r c.1).property)
      (componentRepresentative G (B c.1) c.2.val).val
      (hB c.1 (componentRepresentative G (B c.1) c.2.val).property)
      (root_ne_componentRepresentative G (B c.1) (r c.1) c.2)
    change 5*t<(L c).card at hc
    omega
  obtain ⟨f,hf,hmem⟩ := Combinatorics.greedy_distinct_representatives L hSize
  refine ⟨f,hf,?_⟩
  intro c
  have hc := Finset.mem_inter.mp (hmem c)
  have hAdj := (mem_commonNeighbours G _ _ _).mp hc.2
  exact ⟨hc.1,hAdj.1,hAdj.2⟩

end HadwigerConstant.IntermediateDensity
