import HadwigerConstant.IntermediateDensity.ConnectedBranches
import HadwigerConstant.Graph.MinorTransport

/-!
# The actual clique model obtained by connecting the small sets

Every component connector is chosen by the preceding finite greedy
construction. Its reserve membership prevents overlap with every old
set. Global injectivity prevents overlap between different enlarged
branches. All original inter-set edges remain in the clique model.
-/
set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t : ℕ}

theorem enlargedBranch_pairwise_disjoint (S R : Finset V) (hSR : Disjoint S R)
    (B : Fin t→Finset V) (r : ∀ i,(B i : Set V))
    (hB : ∀ i,B i ⊆ S) (hBD : Pairwise (fun i j => Disjoint (B i) (B j)))
    (f : ConnectorIndex G B r→V) (hf : Function.Injective f) (hR : ∀ c,f c ∈ R) :
    Pairwise (fun i j => Disjoint (enlargedBranch B r f i) (enlargedBranch B r f j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvi hvj
  change v ∈ (B i : Set V) ∨ _ at hvi
  change v ∈ (B j : Set V) ∨ _ at hvj
  rcases hvi with hvi|⟨C,hC⟩
  · rcases hvj with hvj|⟨D,hD⟩
    · exact Finset.disjoint_left.mp (hBD hij) hvi hvj
    · rw [hD] at hvi
      exact Finset.disjoint_left.mp hSR (hB i hvi) (hR ⟨j,D⟩)
  · rcases hvj with hvj|⟨D,hD⟩
    · rw [hC] at hvj
      exact Finset.disjoint_left.mp hSR (hB j hvj) (hR ⟨i,C⟩)
    · have he := hf (hC.symm.trans hD)
      exact hij (congrArg Sigma.fst he)

/-- The final deterministic construction in Lemma 12.2. All hypotheses
are actual graph/finite-set bounds. No model or connector is assumed. -/
theorem clique_minor_of_small_sets_with_reserve (S R : Finset V) (hSR : Disjoint S R)
    (B : Fin t→Finset V) (hB : ∀ i,B i ⊆ S)
    (hBD : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hSize : ∀ i,(B i).card ≤ 35)
    (hMin : ∀ i,5 ≤ (G.induce (B i : Set V)).minDegree)
    (hEdges : ∀ i j,i ≠ j→∃ x ∈ B i,∃ y ∈ B j,G.Adj x y)
    (hCommon : ∀ v ∈ S,∀ w ∈ S,v ≠ w→5*t<(R ∩ commonNeighbours G v w).card) :
    HasCliqueMinor G t := by
  have hNonempty (i : Fin t) : (B i).Nonempty := by
    by_contra hn
    letI : IsEmpty (B i : Set V) := ⟨fun x => hn ⟨x.val,x.property⟩⟩
    have hm := hMin i
    simpa using hm
  let r (i : Fin t) : (B i : Set V) := ⟨(hNonempty i).choose,(hNonempty i).choose_spec⟩
  have hDegree (i : Fin t) (v : (B i : Set V)) : 5 ≤ (G.induce (B i : Set V)).degree v :=
    (hMin i).trans ((G.induce (B i : Set V)).minDegree_le_degree v)
  obtain ⟨f,hf,hData⟩ := exists_component_connectors S R B r hB hSize hDegree hCommon
  refine ⟨{
    branch := enlargedBranch B r f
    connected := enlargedBranch_connected B r f (fun c => (hData c).2.1) (fun c => (hData c).2.2)
    disjoint := enlargedBranch_pairwise_disjoint S R hSR B r hB hBD f hf (fun c => (hData c).1)
    adjacent := ?_
  }⟩
  intro i j hij
  obtain ⟨x,hx,y,hy,hxy⟩ := hEdges i j hij
  exact ⟨x,Or.inl hx,y,Or.inl hy,hxy⟩

assert_no_sorry clique_minor_of_small_sets_with_reserve
#print axioms clique_minor_of_small_sets_with_reserve
end HadwigerConstant.IntermediateDensity
