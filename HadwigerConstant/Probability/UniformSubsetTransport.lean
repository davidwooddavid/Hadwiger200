import HadwigerConstant.Probability.UniformSubset

/-! # Relabelling and complementing the actual fixed-size uniform sample -/

namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]

def sizedSubsetEquiv (e : V ≃ W) (m : ℕ) : SizedSubset V m ≃ SizedSubset W m where
  toFun S := ⟨S.val.map e.toEmbedding, by rw [Finset.card_map]; exact S.property⟩
  invFun T := ⟨T.val.map e.symm.toEmbedding, by rw [Finset.card_map]; exact T.property⟩
  left_inv S := by apply Subtype.ext; simp only [Finset.map_map]; ext v; simp
  right_inv T := by apply Subtype.ext; simp only [Finset.map_map]; ext w; simp

lemma uniformSubset_map_equiv (e : V ≃ W) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (uniformSubset m hm).map (sizedSubsetEquiv e m) =
      uniformSubset m (by rw [← Fintype.card_congr e]; exact hm) := by
  exact finiteUniform_map_equiv (sizedSubsetEquiv e m) _ _

def sizedSubsetComplement (m : ℕ) (hm : m ≤ Fintype.card V) :
    SizedSubset V m ≃ SizedSubset V (Fintype.card V-m) where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]⟩
  invFun T := ⟨T.valᶜ, by rw [Finset.card_compl, T.property, Nat.sub_sub_self hm]⟩
  left_inv S := by apply Subtype.ext; exact compl_compl S.val
  right_inv T := by apply Subtype.ext; exact compl_compl T.val

lemma uniformSubset_map_complement (m : ℕ) (hm : m ≤ Fintype.card V) :
    (uniformSubset m hm).map (sizedSubsetComplement m hm) =
      uniformSubset (Fintype.card V-m) (Nat.sub_le _ _) := by
  exact finiteUniform_map_equiv (sizedSubsetComplement m hm) _ _

end
end HadwigerConstant.Probability
