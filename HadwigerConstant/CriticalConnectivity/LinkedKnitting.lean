import HadwigerConstant.Graph.JunctionPreparation
import HadwigerConstant.Knitting.UniversalTransport

/-! # The linked-piece partition realisation in the connectivity proof -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph Knitting
open scoped Classical
universe u v

lemma pairBudget_le_terminals {I : Type v} [Fintype I] (size : I → ℕ)
    (hpos : ∀ i, 1 ≤ size i) : JunctionStarCounts.pairBudget size ≤ JunctionStarCounts.terminals size := by
  have hparts := JunctionStarCounts.part_count_le_terminals size hpos
  have hsing : JunctionStarCounts.singletons size ≤ Fintype.card I := by
    unfold JunctionStarCounts.singletons
    exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  unfold JunctionStarCounts.pairBudget
  omega

/-- Every terminal partition on at most m vertices is realised in an
m-linked graph of minimum degree at least2m, by the actual linked stars. -/
theorem universal_of_linked {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m) (hlinked : Linked G m)
    (hdegree : 2*m ≤ G.minDegree) : Universal G m m m := by
  refine ⟨(by have := hlinked.1; omega), fun S hS P _hAdmissible => ?_⟩
  let groups (i : P.parts) : Finset V := i.val
  have hne : ∀ i, (groups i).Nonempty := by
    intro i
    exact Finset.nonempty_iff_ne_empty.mpr (P.ne_empty i.property)
  have hd : Pairwise fun i j => Disjoint (groups i) (groups j) := by
    intro i j hij
    exact P.disjoint i.property j.property (fun he => hij (Subtype.ext he))
  have hsum : JunctionStarCounts.terminals (fun i => (groups i).card) = S.card := by
    unfold JunctionStarCounts.terminals
    change (∑ i : P.parts, i.val.card) = S.card
    simpa only [Finset.sum_coe_sort] using P.sum_card_parts
  have hbudget := pairBudget_le_terminals (fun i => (groups i).card)
    (fun i => Finset.card_pos.mpr (hne i))
  have hbudget' : JunctionStarCounts.pairBudget (fun i => (groups i).card) ≤ m := by omega
  exact JunctionPreparation.junction_stars groups hne hd m hm hlinked hdegree hbudget'

end HadwigerConstant.CriticalConnectivity
