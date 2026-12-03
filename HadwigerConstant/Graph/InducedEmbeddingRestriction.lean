import HadwigerConstant.Graph.VertexDeletionConnectivity
import HadwigerConstant.Graph.IsoInvariants
import HadwigerConstant.Graph.OrdinaryDeletion

/-! # Restricting to the exact retained original vertices of a minor model -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V]
variable {G : SimpleGraph V} {H : SimpleGraph W}

lemma chromaticNumberNat_iso (e : G ≃g H) : chromaticNumberNat G = chromaticNumberNat H := by
  apply Nat.le_antisymm
  · obtain ⟨c⟩ := colorable_chromaticNumberNat H
    exact chromaticNumberNat_le_iff_colorable.mpr ⟨c.comap e.toHom⟩
  · obtain ⟨c⟩ := colorable_chromaticNumberNat G
    exact chromaticNumberNat_le_iff_colorable.mpr ⟨c.comap e.symm.toHom⟩

noncomputable def omittedEmbedding (f : W ↪ V) : Finset V := (Finset.univ.image f)ᶜ

lemma omittedEmbedding_card (f : W ↪ V) :
    (omittedEmbedding f).card = Fintype.card V-Fintype.card W := by
  rw [omittedEmbedding, Finset.card_compl, Finset.card_image_of_injective _ f.injective, Finset.card_univ]

noncomputable def embeddingDeletionIso (G : SimpleGraph V) (f : W ↪ V) :
    G.comap f ≃g G.induce {x | x ∉ omittedEmbedding f} := by
  let g : W → {x : V // x ∉ omittedEmbedding f} := fun w => ⟨f w, by
    intro h
    exact (Finset.mem_compl.mp h) (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact f.injective (congrArg (fun v : {x : V // x ∉ omittedEmbedding f} => v.val) h)
    · intro x
      have hx : x.val ∈ Finset.univ.image f := by
        by_contra hn
        exact x.property (Finset.mem_compl.mpr hn)
      obtain ⟨w, _hw, he⟩ := Finset.mem_image.mp hx
      exact ⟨w, Subtype.ext he⟩
  exact { toEquiv := Equiv.ofBijective g hg, map_rel_iff' := Iff.rfl }

lemma VertexConnected.comap_embedding {k : ℕ} (hG : VertexConnected G k) (f : W ↪ V)
    (hLoss : Fintype.card V-Fintype.card W ≤ k) :
    VertexConnected (G.comap f) (k-(Fintype.card V-Fintype.card W)) := by
  have hD : (omittedEmbedding f).card ≤ k := by rw [omittedEmbedding_card]; exact hLoss
  have h := (hG.delete (omittedEmbedding f) hD).iso (embeddingDeletionIso G f).symm
  simpa only [omittedEmbedding_card] using h

lemma chromatic_comap_embedding_lower (G : SimpleGraph V) (f : W ↪ V) :
    chromaticNumberNat G-(Fintype.card V-Fintype.card W) ≤ chromaticNumberNat (G.comap f) := by
  have h := chromaticNumberNat_sub_card_le_delete G (omittedEmbedding f : Set V)
  have hSet : (omittedEmbedding f : Set V)ᶜ = {x | x ∉ omittedEmbedding f} := by ext x; rfl
  rw [hSet] at h
  have hIso := chromaticNumberNat_iso (embeddingDeletionIso G f)
  rw [← hIso] at h
  have hCard : Fintype.card (omittedEmbedding f : Set V) = (omittedEmbedding f).card := Fintype.card_coe _
  simp only [← Nat.card_eq_fintype_card] at h hCard
  rw [hCard, omittedEmbedding_card] at h
  exact h

assert_no_sorry chromaticNumberNat_iso
assert_no_sorry embeddingDeletionIso
assert_no_sorry VertexConnected.comap_embedding
assert_no_sorry chromatic_comap_embedding_lower
#print axioms chromatic_comap_embedding_lower
end HadwigerConstant.Graph
