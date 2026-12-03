import HadwigerConstant.Wollan.NeighbourCoverMerge

/-!
# The complete neighbourhood-cover matching of Wollan Lemma3.1

The proof follows the source Hall-deficient-block induction. Both colours
and all matching edges are actual finite endpoint pairs.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [Fintype B] [DecidableEq B]

theorem full_matching_of_hall (r : A → B → Prop) (S : Finset A) (T : Finset B)
    (hHall : ∀ D ⊆ S, D.card ≤ (hallNeighbours (fun a b => r a b ∧ b ∈ T) D).card) :
    ∃ f : S → B, Function.Injective f ∧ ∀ a, f a ∈ T ∧ r a.val (f a) := by
  let C : S → Finset B := fun a => T.filter (r a.val)
  have hCard : ∀ D : Finset S, D.card ≤ (D.biUnion C).card := by
    intro D
    let E := D.image Subtype.val
    have hES : E ⊆ S := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact x.property
    have hc : E.card = D.card := Finset.card_image_of_injective _ Subtype.val_injective
    have heq : hallNeighbours (fun a b => r a b ∧ b ∈ T) E = D.biUnion C := by
      ext b
      simp only [mem_hallNeighbours, E, Finset.mem_image, Finset.mem_biUnion, C, Finset.mem_filter]
      aesop
    have h := hHall E hES
    rwa [hc, heq] at h
  obtain ⟨f, hf, hrel⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective C).mp hCard
  exact ⟨f, hf, fun a => Finset.mem_filter.mp (hrel a)⟩

/-- Wollan Lemma3.1, including edgeless/empty bipartite graphs. -/
theorem exists_neighbour_cover_matching (r : A → B → Prop) (S : Finset A) (T : Finset B) :
    Nonempty (NeighbourCoverMatching r S T) := by
  revert T
  refine Finset.strongInductionOn S ?_
  intro S ih T
  by_cases hHall : ∀ D ⊆ S, D.card ≤ (hallNeighbours (fun a b => r a b ∧ b ∈ T) D).card
  · obtain ⟨f, hf, hrel⟩ := full_matching_of_hall r S T hHall
    exact ⟨neighbourCover_of_full r S T f hf hrel⟩
  · push Not at hHall
    obtain ⟨D₀, hD₀S, hD₀⟩ := hHall
    obtain ⟨D, hDD₀, hD⟩ := exists_critical_deficient (fun a b => r a b ∧ b ∈ T) D₀ hD₀
    let N := hallNeighbours (fun a b => r a b ∧ b ∈ T) D
    have hDS : D ⊆ S := hDD₀.trans hD₀S
    have hNT : N ⊆ T := by
      intro b hb
      obtain ⟨a, _, hab⟩ := (mem_hallNeighbours _ D b).mp hb
      exact hab.2
    obtain ⟨f, hf, hrel⟩ := critical_neighbour_matching (fun a b => r a b ∧ b ∈ T) hD
    have hDne : D.Nonempty := Finset.card_pos.mp (by have hd := hD.1; omega)
    have hStrict : S \ D ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro he
      obtain ⟨a, ha⟩ := hDne
      have ha' : a ∈ S \ D := he.symm ▸ hDS ha
      exact (Finset.mem_sdiff.mp ha').2 ha
    obtain ⟨M⟩ := ih (S \ D) hStrict (T \ N)
    exact ⟨M.prepend_red r S D T N hDS hNT f hf
      (fun b => ⟨(hrel b).1, (hrel b).2.1⟩)
      (fun a ha b hb hab => (mem_hallNeighbours _ D b).mpr ⟨a, ha, hab, hb⟩)⟩

end HadwigerConstant.Wollan
