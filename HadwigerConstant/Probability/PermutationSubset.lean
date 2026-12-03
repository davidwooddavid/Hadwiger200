import HadwigerConstant.Probability.PermutationPrefix
import HadwigerConstant.Probability.UniformSampleMean

/-!
# Exact prefix-to-subset law and hypergeometric mean

The prefix of a uniform permutation is precisely the native uniform
fixed-size subset, and the marked count has its literal hypergeometric
mean m|A|/N. No mean or conditional sampling law is postulated.
-/

namespace HadwigerConstant.Probability.Hypergeometric
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma selected_eq_embeddingSet {N m : ℕ} (hm : m ≤ N) (σ : Equiv.Perm (Fin N)) :
    selected m σ = embeddingSet ((Fin.castLEEmb hm).trans σ.toEmbedding) := by
  ext v
  simp only [selected, Finset.mem_image, prefixPositions, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_embeddingSet, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i,hi,hiv⟩
    refine ⟨⟨i.val,hi⟩, ?_⟩
    exact hiv
  · rintro ⟨i,hiv⟩
    exact ⟨Fin.castLEEmb hm i,i.isLt,hiv⟩

lemma selected_card {N m : ℕ} (hm : m ≤ N) (σ : Equiv.Perm (Fin N)) :
    (selected m σ).card = m := by
  rw [selected_eq_embeddingSet hm, embeddingSet_card, Fintype.card_fin]

def selectedSubset {N : ℕ} (m : ℕ) (hm : m ≤ N) (σ : Equiv.Perm (Fin N)) :
    SizedSubset (Fin N) m := ⟨selected m σ, selected_card hm σ⟩

lemma uniformPermutation_map_selected {N m : ℕ} (hm : m ≤ N) :
    (uniformPermutation N).map (selectedSubset m hm) =
      uniformSubset m (by simpa only [Fintype.card_fin] using hm) := by
  let e : SizedSubset (Fin N) (Fintype.card (Fin m)) ≃ SizedSubset (Fin N) m :=
    { toFun := fun S => ⟨S.val, S.property.trans (Fintype.card_fin m)⟩
      invFun := fun S => ⟨S.val, S.property.trans (Fintype.card_fin m).symm⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  have h := congrArg (fun p => p.map e) (uniformPermutation_map_subset (Fin.castLEEmb hm))
  rw [PMF.map_comp] at h
  have he : (uniformSubset (Fintype.card (Fin m)) (Fintype.card_le_of_embedding
      (Fin.castLEEmb hm))).map e = uniformSubset m (by simpa only [Fintype.card_fin] using hm) :=
    finiteUniform_map_equiv e (sizedSubset_card_pos (Fintype.card_le_of_embedding
      (Fin.castLEEmb hm))) (sizedSubset_card_pos (by simpa only [Fintype.card_fin] using hm))
  rw [he] at h
  rw [← h]
  apply congrArg₂ (fun (f : Equiv.Perm (Fin N) → SizedSubset (Fin N) m)
      (p : PMF (Equiv.Perm (Fin N))) => p.map f)
  · funext σ
    apply Subtype.ext
    exact selected_eq_embeddingSet hm σ
  · unfold uniformPermutation
    have hi (F₁ F₂ : Fintype (Equiv.Perm (Fin N)))
        (h₁ : 0 < @Fintype.card _ F₁) (h₂ : 0 < @Fintype.card _ F₂) :
        @finiteUniform _ F₁ h₁ = @finiteUniform _ F₂ h₂ := by
      have hi : F₁ = F₂ := Subsingleton.elim _ _
      subst F₂
      rfl
    exact hi _ _ _ _

lemma expect_prefix_count {N m : ℕ} (hm : m ≤ N) (A : Finset (Fin N)) :
    expect (uniformPermutation N) (fun σ => (count A m σ : ℝ)) =
      (m : ℝ)*(A.card : ℝ)/(N : ℝ) := by
  have he := expect_map (uniformPermutation N) (selectedSubset m hm)
    (fun S => ((S.val ∩ A).card : ℝ))
  rw [uniformPermutation_map_selected hm] at he
  have hmean := expect_uniformSubset_inter_card m
    (by simpa only [Fintype.card_fin] using hm : m ≤ Fintype.card (Fin N)) A
  calc
    _ = expect (uniformPermutation N) (fun σ => ((selected m σ ∩ A).card : ℝ)) := by
      congr 1
      funext σ
      rw [count_eq_card, Finset.inter_comm]
    _ = expect (uniformSubset m (by simpa only [Fintype.card_fin] using hm))
        (fun S => ((S.val ∩ A).card : ℝ)) := by
      convert he.symm using 1; congr!
    _ = _ := by
      convert hmean using 1; congr!; simp only [Fintype.card_fin]

end
end HadwigerConstant.Probability.Hypergeometric
