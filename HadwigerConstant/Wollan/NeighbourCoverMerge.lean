import HadwigerConstant.Wollan.NeighbourMatching

/-!
# Joining the two actual matching colours across a Hall-deficient block

Wollan Lemma3.1 colours the matching covering N(D) red, and retains the
inductively coloured matching outside D and N(D). The actual endpoint
disjointness and neighbourhood-cover alternatives are proved here.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

noncomputable def NeighbourCoverMatching.prepend_red (r : A → B → Prop)
    (S D : Finset A) (T N : Finset B) (hDS : D ⊆ S) (hNT : N ⊆ T)
    (f : N → A) (hf : Function.Injective f) (hrel : ∀ b, f b ∈ D ∧ r (f b) b.val)
    (hDN : ∀ a ∈ D, ∀ b ∈ T, r a b → b ∈ N)
    (M : NeighbourCoverMatching r (S \ D) (T \ N)) : NeighbourCoverMatching r S T where
  red := rightPairs N f ∪ M.red
  blue := M.blue
  colours_disjoint := by
    apply Finset.disjoint_left.mpr
    intro e he hb
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨b, rfl⟩ := (mem_rightPairs N f e).mp he
      have hnot := (Finset.mem_sdiff.mp (M.allowed _ (Finset.mem_union_right _ hb)).2.1).2
      exact hnot b.property
    · exact Finset.disjoint_left.mp M.colours_disjoint he hb
  matching := by
    rw [Finset.union_assoc]
    apply PairMatching.union (rightPairs_matching N f hf) M.matching
    · intro e he g hg hEq
      obtain ⟨b, rfl⟩ := (mem_rightPairs N f e).mp he
      have hgD := (Finset.mem_sdiff.mp (M.allowed g hg).1).2
      exact hgD (hEq ▸ (hrel b).1)
    · intro e he g hg hEq
      obtain ⟨b, rfl⟩ := (mem_rightPairs N f e).mp he
      have hgN := (Finset.mem_sdiff.mp (M.allowed g hg).2.1).2
      exact hgN (hEq ▸ b.property)
  allowed := by
    intro e he
    rw [Finset.union_assoc] at he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨b, rfl⟩ := (mem_rightPairs N f e).mp he
      exact ⟨hDS (hrel b).1, hNT b.property, (hrel b).2⟩
    · have h := M.allowed e he
      exact ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2.1).1, h.2.2⟩
  covers := by
    intro a ha
    by_cases haD : a ∈ D
    · left
      intro b hb hab
      have hbN := hDN a haD b hb hab
      exact ⟨f ⟨b, hbN⟩, Finset.mem_union_left _
        ((mem_rightPairs N f _).mpr ⟨⟨b, hbN⟩, rfl⟩)⟩
    · rcases M.covers a (Finset.mem_sdiff.mpr ⟨ha, haD⟩) with hRed | hBlue
      · left
        intro b hb hab
        by_cases hbN : b ∈ N
        · exact ⟨f ⟨b, hbN⟩, Finset.mem_union_left _
            ((mem_rightPairs N f _).mpr ⟨⟨b, hbN⟩, rfl⟩)⟩
        · obtain ⟨x, hx⟩ := hRed b (Finset.mem_sdiff.mpr ⟨hb, hbN⟩) hab
          exact ⟨x, Finset.mem_union_right _ hx⟩
      · exact Or.inr hBlue

end HadwigerConstant.Wollan
