import HadwigerConstant.Probability.UniformEmbeddingRestriction

/-!
# Exact exposure of two disjoint blocks of an ordered sample

The first block is uniform. Conditional on its entire value, the second
block is uniform in the unused vertices. This is a full joint averaging
identity, including functions that depend on both blocks.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v w z
variable {I : Type u} {J : Type v} {K : Type w} {V : Type z}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype V]

def twoBlockEmbedding (a : I ↪ K) (b : J ↪ K)
    (h : Disjoint (Set.range a) (Set.range b)) : I ⊕ J ↪ K :=
  Equiv.sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(a,b),h⟩

omit [Fintype I] [Fintype J] [Fintype K] in
@[simp] lemma twoBlockEmbedding_inl (a : I ↪ K) (b : J ↪ K)
    (h : Disjoint (Set.range a) (Set.range b)) (i : I) :
    twoBlockEmbedding a b h (Sum.inl i) = a i := rfl

omit [Fintype I] [Fintype J] [Fintype K] in
@[simp] lemma twoBlockEmbedding_inr (a : I ↪ K) (b : J ↪ K)
    (h : Disjoint (Set.range a) (Set.range b)) (j : J) :
    twoBlockEmbedding a b h (Sum.inr j) = b j := rfl

lemma expect_uniformEmbedding_two_blocks (a : I ↪ K) (b : J ↪ K)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hK : Fintype.card K ≤ Fintype.card V) (F : (I ↪ V) → (J ↪ V) → ℝ) :
    expect (uniformEmbedding hK) (fun e => F (a.trans e) (b.trans e)) =
    expect (uniformEmbedding ((Fintype.card_le_of_embedding a).trans hK))
      (fun f => expect (uniformEmbedding (by
        rw [Fintype.card_compl_set, Fintype.card_range]
        have hc := (Fintype.card_le_of_embedding (twoBlockEmbedding a b hab)).trans hK
        rw [Fintype.card_sum] at hc
        omega : Fintype.card J ≤ Fintype.card ↥(Set.range f)ᶜ))
        (fun g => F f (g.trans (Function.Embedding.subtype _)))) := by
  let c := twoBlockEmbedding a b hab
  have hc : Fintype.card I+Fintype.card J ≤ Fintype.card V := by
    have hh := (Fintype.card_le_of_embedding c).trans hK
    simpa only [Fintype.card_sum] using hh
  have hr := uniformEmbedding_map_restrict c hK
  have he := expect_map (uniformEmbedding hK) (fun e => c.trans e)
    (fun e => F (Function.Embedding.inl.trans e) (Function.Embedding.inr.trans e))
  rw [hr, expect_uniformEmbedding_sum hc] at he
  convert he.symm using 1 <;> congr!

end
end HadwigerConstant.Probability
