import HadwigerConstant.Probability.UniformFinite
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Uniform injections and their literal remaining-vertex law

An ordered sample without replacement is a uniformly chosen embedding.
Mathlib's sum-domain equivalence splits it into the first embedding and
an embedding of the remaining positions into the unused vertices. The
second fibre has constant cardinality, so the exact conditional law is
uniform on all unused choices.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v w
variable {I : Type u} {J : Type v} {V : Type w}
variable [Fintype I] [Fintype J] [Fintype V]

lemma embedding_card_pos (h : Fintype.card I ≤ Fintype.card V) :
    0 < Fintype.card (I ↪ V) := by
  rw [Fintype.card_embedding_eq]
  exact Nat.descFactorial_pos.mpr h

def uniformEmbedding (h : Fintype.card I ≤ Fintype.card V) : PMF (I ↪ V) :=
  finiteUniform (I ↪ V) (embedding_card_pos h)

lemma unused_embedding_card (f : I ↪ V) :
    Fintype.card (J ↪ ↥(Set.range f)ᶜ) =
      (Fintype.card V-Fintype.card I).descFactorial (Fintype.card J) := by
  rw [Fintype.card_embedding_eq, Fintype.card_compl_set, Fintype.card_range]

lemma expect_uniformEmbedding_sum
    (h : Fintype.card I+Fintype.card J ≤ Fintype.card V)
    (F : (I ⊕ J ↪ V) → ℝ) :
    expect (uniformEmbedding (by simpa only [Fintype.card_sum] using h)) F =
    expect (uniformEmbedding (by omega : Fintype.card I ≤ Fintype.card V))
      (fun f => expect (uniformEmbedding (by
        rw [Fintype.card_compl_set, Fintype.card_range]
        omega : Fintype.card J ≤ Fintype.card ↥(Set.range f)ᶜ))
        (fun g => F (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted.symm ⟨f,g⟩))) := by
  let e := (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
    (α := I) (β := J) (γ := V))
  have hI : Fintype.card I ≤ Fintype.card V := by omega
  have hJ (f : I ↪ V) : Fintype.card J ≤ Fintype.card ↥(Set.range f)ᶜ := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    omega
  have hSigma : 0 < Fintype.card (Σ f : I ↪ V, J ↪ ↥(Set.range f)ᶜ) := by
    rw [← Fintype.card_congr e]
    exact embedding_card_pos (by simpa only [Fintype.card_sum] using h)
  change expect (finiteUniform (I ⊕ J ↪ V) _) F = _
  rw [expect_finiteUniform_equiv e.symm hSigma]
  exact expect_finiteUniform_sigma (embedding_card_pos hI)
    (fun f => embedding_card_pos (hJ f)) (fun f f' => by rw [unused_embedding_card, unused_embedding_card])
    (fun s => F (e.symm s))

/-- Forgetting the later positions preserves the full uniform first-block law. -/
lemma uniformEmbedding_sum_map_inl
    (h : Fintype.card I+Fintype.card J ≤ Fintype.card V) :
    (uniformEmbedding (by simpa only [Fintype.card_sum] using h)).map
      (fun f : I ⊕ J ↪ V => Function.Embedding.inl.trans f) =
    uniformEmbedding (by omega : Fintype.card I ≤ Fintype.card V) := by
  apply pmf_eq_of_expect_eq
  intro F
  rw [expect_map, expect_uniformEmbedding_sum h]
  congr 1
  funext f
  change expect _ (fun _ => F f) = F f
  exact expect_const _ _

end
end HadwigerConstant.Probability
