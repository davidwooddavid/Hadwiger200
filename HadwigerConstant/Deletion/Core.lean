import HadwigerConstant.Deletion.Incidence

/-!
# The actual largest core and its peeling property

The largest core in paper6.7 is the union of all subsets that satisfy
the defining degree condition. Its maximality supplies a low-degree
vertex in every nonempty subset of the remaining sparse vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] (G : SimpleGraph V)

def IsCore (X Y : Finset V) (d : ℝ) (Q : Finset V) : Prop :=
  Q ⊆ Y ∧ ∀ v ∈ Q, d ≤ ((X ∪ Q).filter (fun w => G.Adj v w)).card

noncomputable def largestCore (X Y : Finset V) (d : ℝ) : Finset V :=
  (Y.powerset.filter (IsCore G X Y d)).biUnion id

omit [DecidableEq V] in
theorem core_neighbour_monotone {S T : Finset V} (hST : S ⊆ T) (v : V) :
    (S.filter (fun w => G.Adj v w)).card ≤ (T.filter (fun w => G.Adj v w)).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hwS, hvw⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hST hwS, hvw⟩

theorem core_subset_largest {X Y Q : Finset V} {d : ℝ} (hQ : IsCore G X Y d Q) :
    Q ⊆ largestCore G X Y d := by
  intro v hv
  apply Finset.mem_biUnion.mpr
  exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩, hv⟩

theorem largestCore_isCore (X Y : Finset V) (d : ℝ) :
    IsCore G X Y d (largestCore G X Y d) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hQ).2.1 hvQ
  · intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.mp hv
    have hc := (Finset.mem_filter.mp hQ).2
    exact (hc.2 v hvQ).trans (by exact_mod_cast (core_neighbour_monotone G
      (Finset.union_subset_union_right (core_subset_largest G hc)) v))

theorem core_union_extension {X Y Q S : Finset V} {d : ℝ}
    (hQ : IsCore G X Y d Q) (hSY : S ⊆ Y)
    (hS : ∀ v ∈ S, d ≤ (((X ∪ Q) ∪ S).filter (fun w => G.Adj v w)).card) :
    IsCore G X Y d (Q ∪ S) := by
  refine ⟨Finset.union_subset hQ.1 hSY, ?_⟩
  intro v hv
  rcases Finset.mem_union.mp hv with hvQ | hvS
  · exact (hQ.2 v hvQ).trans (by exact_mod_cast (core_neighbour_monotone G
      (Finset.union_subset_union_right (Finset.subset_union_left : Q ⊆ Q ∪ S)) v))
  · simpa only [Finset.union_assoc] using hS v hvS

theorem largestCore_peeling (X Y : Finset V) (d : ℝ) :
    ∀ S ⊆ Y \ largestCore G X Y d, S.Nonempty →
      ∃ v ∈ S, ((((X ∪ largestCore G X Y d) ∪ S).filter
        (fun w => G.Adj v w)).card : ℝ) < d := by
  intro S hS hSne
  by_contra hn
  push Not at hn
  have hQ := largestCore_isCore G X Y d
  have hQS := core_union_extension G hQ
    (hS.trans Finset.sdiff_subset) hn
  obtain ⟨v, hv⟩ := hSne
  have hvQ := core_subset_largest G hQS (Finset.mem_union_right _ hv)
  exact (Finset.mem_sdiff.mp (hS hv)).2 hvQ

assert_no_sorry core_neighbour_monotone
assert_no_sorry core_subset_largest
assert_no_sorry largestCore_isCore
assert_no_sorry core_union_extension
assert_no_sorry largestCore_peeling
#print axioms largestCore_peeling
end HadwigerConstant.Deletion
