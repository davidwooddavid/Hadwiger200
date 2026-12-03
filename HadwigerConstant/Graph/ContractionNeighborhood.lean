import HadwigerConstant.Graph.SetContractionInsert
import HadwigerConstant.Graph.SetContractionDegrees

/-!
# The original-neighbour graph after a failed weighted contraction extension

These are the actual graph counts in the last paragraph of dist:extraction.
Common neighbours after contracting U map injectively to old neighbours
of z in X or in R=N(U) minus X. Exact contraction-loss subtraction then
gives degree in G[R] greater than at-1. The order of R is bounded by the
actual degree weight of U.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- External neighbours, with all vertices of the original set removed. -/
noncomputable def externalNeighborhood (G : SimpleGraph V) (U : Finset V) : Finset V :=
  (U.biUnion (fun u => G.neighborFinset u)) \ U

lemma mem_externalNeighborhood (U : Finset V) (v : V) :
    v ∈ externalNeighborhood G U ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := by
  simp only [externalNeighborhood, Finset.mem_sdiff, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
  tauto

lemma externalNeighborhood_weight (U : Finset V) :
    ((externalNeighborhood G U).card : ℝ) ≤ degreeWeight G U := by
  have hc : (externalNeighborhood G U).card ≤ ∑ u ∈ U, G.degree u := by
    have hs := Finset.card_le_card (Finset.sdiff_subset (s := U.biUnion fun u => G.neighborFinset u) (t := U))
    exact hs.trans (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
      (Finset.card_biUnion_le (s := U) (t := fun u => G.neighborFinset u)))
  unfold degreeWeight
  exact_mod_cast hc

lemma common_contractSet_vertex (U : Finset V) (z : {v : V // v ∉ U})
    (q : Option {v : V // v ∉ U}) (hq : q ∈ commonNeighbours (contractSet G U) none (some z)) :
    ∃ v : {v : V // v ∉ U}, q = some v ∧ G.Adj z.val v.val ∧ v.val ∈ externalNeighborhood G U := by
  obtain ⟨hq₁, hq₂⟩ := (mem_commonNeighbours (contractSet G U) none (some z) q).mp hq
  cases q with
  | none => exact ((contractSet G U).loopless.irrefl none hq₁).elim
  | some v => exact ⟨v, rfl, hq₂, (mem_externalNeighborhood U v.val).mpr ⟨v.property, hq₁⟩⟩

/-- Every contracted common neighbour contributes an actual old X or R neighbour. -/
theorem common_contractSet_bound (U X : Finset V) (z : {v : V // v ∉ U}) :
    (commonNeighbours (contractSet G U) none (some z)).card ≤
      (G.neighborFinset z.val ∩ X).card +
        (G.neighborFinset z.val ∩ (externalNeighborhood G U \ X)).card := by
  let C := commonNeighbours (contractSet G U) none (some z)
  let f : Option {v : V // v ∉ U} → V := fun q => q.elim z.val Subtype.val
  have hinj : Set.InjOn f (C : Set _) := by
    intro q hq r hr heq
    obtain ⟨v, rfl, _, _⟩ := common_contractSet_vertex U z q hq
    obtain ⟨w, rfl, _, _⟩ := common_contractSet_vertex U z r hr
    change v.val = w.val at heq
    exact congrArg Option.some (Subtype.ext heq)
  have hsub : C.image f ⊆ (G.neighborFinset z.val ∩ X) ∪
      (G.neighborFinset z.val ∩ (externalNeighborhood G U \ X)) := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, rfl, hzv, hv⟩ := common_contractSet_vertex U z q hq
    have hvN := (G.mem_neighborFinset z.val v.val).mpr hzv
    by_cases hvX : v.val ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvN, hvX⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvN, Finset.mem_sdiff.mpr ⟨hv, hvX⟩⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  exact hc.trans (Finset.card_union_le _ _)

lemma degreeWeight_insert (U : Finset V) (z : {v : V // v ∉ U}) :
    degreeWeight G (insert z.val U) = degreeWeight G U + (G.degree z.val : ℝ) := by
  unfold degreeWeight
  rw [Finset.sum_insert z.property]
  exact add_comm _ _

/-- The exact local dense-neighbourhood deduction used after maximising U. -/
theorem dense_neighborhood_of_failed_extension (a t : ℝ) (U X : Finset V)
    (z : {v : V // v ∉ U}) (haz : (contractSet G U).Adj none (some z))
    (hU : setContractionLoss G U ≤ a * t * ((U.card : ℝ) - 1) + degreeWeight G U / a)
    (hfail : a * t * (((insert z.val U).card : ℝ) - 1) + degreeWeight G (insert z.val U) / a <
      setContractionLoss G (insert z.val U))
    (hX : ((G.neighborFinset z.val ∩ X).card : ℝ) < (G.degree z.val : ℝ) / a) :
    a * t - 1 < ((G.neighborFinset z.val ∩ (externalNeighborhood G U \ X)).card : ℝ) := by
  have hLoss := setContractionLoss_insert (G := G) U z haz
  have hcard := Finset.card_insert_of_notMem z.property
  have hfailed' : a * t * ((U.card : ℝ) - 1) + degreeWeight G U / a +
      a * t + (G.degree z.val : ℝ) / a < setContractionLoss G (insert z.val U) := by
    convert hfail using 1
    rw [hcard, Nat.cast_add, Nat.cast_one, degreeWeight_insert, add_div]
    ring
  have hcommon := common_contractSet_bound (G := G) U X z
  have hcommonreal : ((commonNeighbours (contractSet G U) none (some z)).card : ℝ) ≤
      (G.neighborFinset z.val ∩ X).card +
        (G.neighborFinset z.val ∩ (externalNeighborhood G U \ X)).card := by exact_mod_cast hcommon
  linarith

end HadwigerConstant.Graph
