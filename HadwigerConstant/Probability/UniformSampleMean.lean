import HadwigerConstant.Probability.UniformEmbeddingRestriction
import HadwigerConstant.Probability.UniformSubsetEvent
import HadwigerConstant.Probability.BernoulliProduct

/-! # Exact marked-element means for uniform sampling without replacement -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v
variable {I : Type u} {V : Type v} [Fintype I] [Fintype V]

lemma uniformEmbedding_map_eval (h : Fintype.card I ≤ Fintype.card V) (i : I) :
    (uniformEmbedding h).map (fun f => f i) =
    finiteUniform V (by
      have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      omega) := by
  let a : Unit ↪ I := ⟨fun _ => i, by intro x y _; exact Subsingleton.elim _ _⟩
  have hr := uniformEmbedding_map_restrict a h
  have he := finiteUniform_map_equiv (Equiv.uniqueEmbeddingEquivResult (α := Unit) (β := V))
    (embedding_card_pos ((Fintype.card_le_of_embedding a).trans h))
    (by have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩; omega)
  change (uniformEmbedding ((Fintype.card_le_of_embedding a).trans h)).map _ = _ at he
  rw [← hr, PMF.map_comp] at he
  exact he

def embeddingMarkedCount (A : Finset V) (f : I ↪ V) : ℝ :=
  ((embeddingSet f ∩ A).card : ℝ)

omit [Fintype V] in
lemma embeddingMarkedCount_eq_sum (A : Finset V) (f : I ↪ V) :
    embeddingMarkedCount A f = ∑ i : I, if f i ∈ A then (1 : ℝ) else 0 := by
  have he : embeddingSet f ∩ A = (Finset.univ.filter (fun i => f i ∈ A)).image f := by
    ext v
    simp only [Finset.mem_inter, mem_embeddingSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
  rw [embeddingMarkedCount, he, Finset.card_image_of_injective _ f.injective]
  exact (Finset.sum_boole (R := ℝ) (fun i => f i ∈ A) Finset.univ).symm

lemma expect_embeddingMarkedCount (h : Fintype.card I ≤ Fintype.card V) (A : Finset V) :
    expect (uniformEmbedding h) (embeddingMarkedCount A) =
      (Fintype.card I : ℝ)*(A.card : ℝ)/(Fintype.card V : ℝ) := by
  change expect (uniformEmbedding h) (fun f => embeddingMarkedCount A f) = _
  simp_rw [embeddingMarkedCount_eq_sum]
  rw [expect_finset_sum]
  have he (i : I) : expect (uniformEmbedding h) (fun f => if f i ∈ A then (1 : ℝ) else 0) =
      (A.card : ℝ)/(Fintype.card V : ℝ) := by
    rw [← expect_map (uniformEmbedding h) (fun f => f i) (fun v => if v ∈ A then (1 : ℝ) else 0),
      uniformEmbedding_map_eval h i, expect_finiteUniform]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma expect_uniformSubset_inter_card (m : ℕ) (hm : m ≤ Fintype.card V) (A : Finset V) :
    expect (uniformSubset m hm) (fun S => ((S.val ∩ A).card : ℝ)) =
      (m : ℝ)*(A.card : ℝ)/(Fintype.card V : ℝ) := by
  have h := uniformEmbedding_map_subset (I := Fin m) (by simpa only [Fintype.card_fin] using hm)
  have he := expect_map (uniformEmbedding (I := Fin m) (by simpa only [Fintype.card_fin] using hm))
    embeddingSubset (fun S => ((S.val ∩ A).card : ℝ))
  rw [h] at he
  calc
    _ = expect (uniformEmbedding (I := Fin m) (by simpa only [Fintype.card_fin] using hm))
        (embeddingMarkedCount A) := by
      convert he using 1 <;> congr! <;> simp only [Fintype.card_fin]
    _ = _ := by
      simpa only [Fintype.card_fin] using expect_embeddingMarkedCount (I := Fin m)
        (by simpa only [Fintype.card_fin] using hm) A

end
end HadwigerConstant.Probability
