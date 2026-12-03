import HadwigerConstant.Wollan.NeighbourMatching
import HadwigerConstant.Graph.VertexConnectivity

/-! # Actual maximal matchings across a fixed vertex cut -/

namespace HadwigerConstant.SmallGraphs
open Graph Wollan
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An oriented representation of the actual crossing matching edges. -/
def IsCrossMatching (G : SimpleGraph V) (S : Finset V) (M : Finset (V × V)) : Prop :=
  PairMatching M ∧ ∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2

def matchingEnds (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

omit [Fintype V] in
lemma PairMatching.insert_fresh {M : Finset (V × V)} (h : PairMatching M) (a b : V)
    (ha : ∀ e ∈ M, e.1 ≠ a) (hb : ∀ e ∈ M, e.2 ≠ b) : PairMatching (insert (a,b) M) := by
  constructor
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hf with rfl | hf
    · rfl
    · exact (ha f hf hef.symm).elim
    · exact (ha e he hef).elim
    · exact h.left_unique e he f hf hef
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hf with rfl | hf
    · rfl
    · exact (hb f hf hef.symm).elim
    · exact (hb e he hef).elim
    · exact h.right_unique e he f hf hef

omit [Fintype V] [DecidableEq V] in
lemma IsCrossMatching.mono {S : Finset V} {M N : Finset (V × V)}
    (h : IsCrossMatching G S M) (hNM : N ⊆ M) : IsCrossMatching G S N := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he f hf hef
    exact h.1.left_unique e (hNM he) f (hNM hf) hef
  · intro e he f hf hef
    exact h.1.right_unique e (hNM he) f (hNM hf) hef
  · intro e he
    exact h.2 e (hNM he)

omit [Fintype V] in
lemma IsCrossMatching.ends_card {S : Finset V} {M : Finset (V × V)}
    (h : IsCrossMatching G S M) : (matchingEnds M).card = 2 * M.card := by
  have hleft : (M.image Prod.fst).card = M.card := Finset.card_image_iff.mpr (by
    intro e he f hf hef
    exact h.1.left_unique e he f hf hef)
  have hright : (M.image Prod.snd).card = M.card := Finset.card_image_iff.mpr (by
    intro e he f hf hef
    exact h.1.right_unique e he f hf hef)
  have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨e, he, hev⟩ := Finset.mem_image.mp hv
    obtain ⟨f, hf, hfv⟩ := Finset.mem_image.mp hw
    exact (h.2 f hf).2.1 (hfv ▸ hev ▸ (h.2 e he).1)
  rw [matchingEnds, Finset.card_union_of_disjoint hd, hleft, hright]
  omega

/-- Literal finite maximisation supplies a matching whose unmatched
vertices have no crossing edge. -/
theorem exists_maximum_cross_matching (G : SimpleGraph V) (S : Finset V) :
    ∃ M : Finset (V × V), IsCrossMatching G S M ∧
      (∀ N : Finset (V × V), IsCrossMatching G S N → N.card ≤ M.card) ∧
      ∀ a ∈ S, ∀ b ∉ S, G.Adj a b → a ∈ matchingEnds M ∨ b ∈ matchingEnds M := by
  let C := (Finset.univ : Finset (Finset (V × V))).filter (IsCrossMatching G S)
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨⟨by simp, by simp⟩, by simp⟩
  obtain ⟨M, hM, hmax⟩ := C.exists_max_image Finset.card hC
  have hMatch := (Finset.mem_filter.mp hM).2
  have hMax : ∀ N : Finset (V × V), IsCrossMatching G S N → N.card ≤ M.card := by
    intro N hN
    exact hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
  refine ⟨M, hMatch, hMax, ?_⟩
  intro a ha b hb hab
  by_contra! hn
  have hleft : ∀ e ∈ M, e.1 ≠ a := by
    intro e he hea
    exact hn.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, hea⟩))
  have hright : ∀ e ∈ M, e.2 ≠ b := by
    intro e he heb
    exact hn.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, heb⟩))
  have hNew : IsCrossMatching G S (insert (a,b) M) := by
    refine ⟨PairMatching.insert_fresh hMatch.1 a b hleft hright, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨ha, hb, hab⟩
    · exact hMatch.2 e he
  have hne : (a,b) ∉ M := fun he => hleft (a,b) he rfl
  have h := hMax _ hNew
  rw [Finset.card_insert_of_notMem hne] at h
  omega

end
end HadwigerConstant.SmallGraphs
