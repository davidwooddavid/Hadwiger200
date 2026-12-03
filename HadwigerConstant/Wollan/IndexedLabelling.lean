import HadwigerConstant.Wollan.ExtendLabelling

/-!
# Preserving labels on an injectively indexed boundary subset

Wollan Lemma3.2 first labels anchors and matched ports. This form of the
finite extension theorem accepts those actual injective indices directly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open scoped Classical
universe u v w
variable {I : Type u} {A : Type v} {B : Type w}
  [Fintype I] [Fintype A] [Fintype B]

theorem exists_embedding_extending_indexed (hcard : Fintype.card A ≤ Fintype.card B)
    (a : I ↪ A) (b : I ↪ B) : ∃ e : A ↪ B, ∀ i, e (a i) = b i := by
  let S := Finset.univ.image a
  let E : I ≃ S := Equiv.ofBijective
    (fun i => ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨by
      intro i j hij
      exact a.injective (congrArg Subtype.val hij), by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  obtain ⟨e, he⟩ := exists_embedding_extending_subtype hcard S (E.symm.toEmbedding.trans b)
  refine ⟨e, ?_⟩
  intro i
  have h := he (E i)
  change e (a i) = b (E.symm (E i)) at h
  simpa only [E.symm_apply_apply] using h

end HadwigerConstant.Wollan
