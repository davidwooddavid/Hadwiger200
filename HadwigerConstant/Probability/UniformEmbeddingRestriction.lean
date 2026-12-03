import HadwigerConstant.Probability.UniformSubset
import Mathlib.Data.Fintype.EquivFin

/-!
# Restricting a uniformly chosen ordered sample

Any prescribed group of positions has the full uniform injection law.
In particular, restricting a uniform permutation gives exactly uniform
sampling without replacement, and its image is a uniform fixed-size set.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v w
variable {I : Type u} {K : Type v} {V : Type w}
variable [Fintype I] [Fintype K] [Fintype V]

lemma uniformEmbedding_map_precompose_equiv (e : I ≃ K)
    (hK : Fintype.card K ≤ Fintype.card V) :
    (uniformEmbedding hK).map (fun f : K ↪ V => e.toEmbedding.trans f) =
      uniformEmbedding (by rw [Fintype.card_congr e]; exact hK) := by
  exact finiteUniform_map_equiv
    (Equiv.embeddingCongr e.symm (Equiv.refl V)) _ _

lemma uniformEmbedding_map_restrict (a : I ↪ K)
    (hK : Fintype.card K ≤ Fintype.card V) :
    (uniformEmbedding hK).map (fun f : K ↪ V => a.trans f) =
      uniformEmbedding ((Fintype.card_le_of_embedding a).trans hK) := by
  let J := ↥(Set.range a)ᶜ
  let e : I ⊕ J ≃ K :=
    (Equiv.sumCongr (Equiv.ofInjective a a.injective) (Equiv.refl J)).trans
      (Equiv.Set.sumCompl (Set.range a))
  have hsum : Fintype.card I+Fintype.card J ≤ Fintype.card V := by
    rw [← Fintype.card_sum, Fintype.card_congr e]
    exact hK
  have he := uniformEmbedding_map_precompose_equiv e hK
  have hfirst := uniformEmbedding_sum_map_inl hsum
  rw [← he, PMF.map_comp] at hfirst
  convert hfirst using 1
  congr 1

lemma uniformPermutation_map_embedding :
    (finiteUniform (Equiv.Perm V) (by simp only [Fintype.card_perm]; exact Nat.factorial_pos _)).map
      Equiv.toEmbedding = uniformEmbedding (le_refl (Fintype.card V)) := by
  exact finiteUniform_map_equiv (Equiv.embeddingEquivOfFinite V).symm _ _

lemma uniformPermutation_map_restrict (a : I ↪ V) :
    (finiteUniform (Equiv.Perm V) (by simp only [Fintype.card_perm]; exact Nat.factorial_pos _)).map
      (fun p => a.trans p.toEmbedding) = uniformEmbedding (Fintype.card_le_of_embedding a) := by
  have h := uniformEmbedding_map_restrict a (le_refl (Fintype.card V))
  rw [← uniformPermutation_map_embedding, PMF.map_comp] at h
  exact h

lemma uniformPermutation_map_subset (a : I ↪ V) :
    (finiteUniform (Equiv.Perm V) (by simp only [Fintype.card_perm]; exact Nat.factorial_pos _)).map
      (fun p => embeddingSubset (a.trans p.toEmbedding)) =
      uniformSubset (Fintype.card I) (Fintype.card_le_of_embedding a) := by
  have h := congrArg (fun p : PMF (I ↪ V) => p.map embeddingSubset)
    (uniformPermutation_map_restrict a)
  rw [PMF.map_comp, uniformEmbedding_map_subset] at h
  exact h

end
end HadwigerConstant.Probability
