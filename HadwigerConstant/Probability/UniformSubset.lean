import HadwigerConstant.Probability.UniformEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# The exact uniform set obtained from an ordered sample

Every fixed-size subset has exactly m! orderings. This proves equality
of the whole subset law, rather than only equality of vertex marginals.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v
variable {I : Type u} {V : Type v} [Fintype I] [Fintype V]

abbrev SizedSubset (V : Type v) [Fintype V] (m : ℕ) := {S : Finset V // S.card = m}

def embeddingSet (f : I ↪ V) : Finset V := Finset.univ.image f

omit [Fintype V] in
lemma embeddingSet_card (f : I ↪ V) : (embeddingSet f).card = Fintype.card I := by
  rw [embeddingSet, Finset.card_image_of_injective _ f.injective, Finset.card_univ]

omit [Fintype V] in
lemma mem_embeddingSet (f : I ↪ V) (v : V) : v ∈ embeddingSet f ↔ ∃ i, f i = v := by
  simp [embeddingSet]

def embeddingSubset (f : I ↪ V) : SizedSubset V (Fintype.card I) :=
  ⟨embeddingSet f, embeddingSet_card f⟩

def embeddingFibreEquiv (S : SizedSubset V (Fintype.card I)) :
    {f : I ↪ V // embeddingSubset f = S} ≃ (I ≃ S.val) where
  toFun f := Equiv.ofBijective
    (fun i => ⟨f.val i, by
      have he := congrArg Subtype.val f.property
      rw [← he]
      exact (mem_embeddingSet f.val _).mpr ⟨i,rfl⟩⟩)
    ⟨(by intro i j hij; exact f.val.injective (congrArg Subtype.val hij)), (by
      intro v
      have he := congrArg Subtype.val f.property
      change embeddingSet f.val = S.val at he
      have hv : v.val ∈ embeddingSet f.val := by rw [he]; exact v.property
      obtain ⟨i,hi⟩ := (mem_embeddingSet f.val v.val).mp hv
      exact ⟨i, Subtype.ext hi⟩)⟩
  invFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      obtain ⟨i,rfl⟩ := (mem_embeddingSet _ _).mp hv
      exact (e i).property
    · intro hv
      obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
      exact (mem_embeddingSet _ _).mpr ⟨i, congrArg Subtype.val hi⟩⟩
  left_inv f := by apply Subtype.ext; ext i; rfl
  right_inv e := by ext i; rfl

lemma embeddingFibre_natcard (S : SizedSubset V (Fintype.card I)) :
    Nat.card {f : I ↪ V // embeddingSubset f = S} = (Fintype.card I).factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (embeddingFibreEquiv S)]
  have hc : Fintype.card I = Fintype.card S.val := by simpa only [Fintype.card_coe] using S.property.symm
  exact Fintype.card_equiv (Fintype.equivOfCardEq hc)

lemma sizedSubset_card_pos (hm : m ≤ Fintype.card V) : 0 < Fintype.card (SizedSubset V m) := by
  obtain ⟨S,hS⟩ := (Finset.powersetCard_nonempty.mpr (by simpa using hm) :
    ((Finset.univ : Finset V).powersetCard m).Nonempty)
  exact Fintype.card_pos_iff.mpr ⟨⟨S,(Finset.mem_powersetCard.mp hS).2⟩⟩

def uniformSubset (m : ℕ) (hm : m ≤ Fintype.card V) : PMF (SizedSubset V m) :=
  finiteUniform _ (sizedSubset_card_pos hm)

/-- The entire image law of uniform sampling without replacement is uniform. -/
lemma uniformEmbedding_map_subset (h : Fintype.card I ≤ Fintype.card V) :
    (uniformEmbedding h).map embeddingSubset = uniformSubset (Fintype.card I) h := by
  letI : DecidableEq (SizedSubset V (Fintype.card I)) := fun a b => Classical.propDecidable (a = b)
  apply finiteUniform_map_of_constant_fibre
  · intro S
    rw [← @Nat.card_eq_fintype_card {a : I ↪ V // embeddingSubset a = S} _, embeddingFibre_natcard]
    exact Nat.factorial_pos _
  · intro S T
    rw [← @Nat.card_eq_fintype_card {a : I ↪ V // embeddingSubset a = S} _,
      ← @Nat.card_eq_fintype_card {a : I ↪ V // embeddingSubset a = T} _,
      embeddingFibre_natcard, embeddingFibre_natcard]

end
end HadwigerConstant.Probability
