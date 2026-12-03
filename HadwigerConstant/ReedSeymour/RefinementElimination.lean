import HadwigerConstant.ReedSeymour.PatternRefinements

/-! # Elimination through a literal embedded core

The new residual components in the source refinements are simplicial.
This lemma transports the old core without requiring the original and
refined partition types to have the same vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {G : SimpleGraph A} {H : SimpleGraph B}

omit [DecidableEq A] in
theorem elimination_of_embedded_core (f : A ↪ B)
    (hrel : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b)
    (hG : HasSimplicialElimination G)
    (hout : ∀ b, (∀ a, f a ≠ b) → SimplicialOn H Finset.univ b) :
    HasSimplicialElimination H := by
  intro S hS
  by_cases ho : ∃ b ∈ S, ∀ a, f a ≠ b
  · obtain ⟨b, hb, hbf⟩ := ho
    exact ⟨b, hb, (hout b hbf).mono (Finset.subset_univ _)⟩
  · have hpre : ∀ b ∈ S, ∃ a, f a = b := by
      intro b hb
      by_contra! h
      exact ho ⟨b, hb, h⟩
    let T := Finset.univ.filter (fun a => f a ∈ S)
    have hT : T.Nonempty := by
      obtain ⟨b, hb⟩ := hS
      obtain ⟨a, rfl⟩ := hpre b hb
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    obtain ⟨a, ha, hsim⟩ := hG T hT
    refine ⟨f a, (Finset.mem_filter.mp ha).2, ?_⟩
    intro b hb c hc hbc hab hac
    obtain ⟨b', rfl⟩ := hpre b hb
    obtain ⟨c', rfl⟩ := hpre c hc
    exact (hrel b' c').mpr (hsim b'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) c'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      (fun he => hbc (congrArg f he)) ((hrel a b').mp hab) ((hrel a c').mp hac))

end HadwigerConstant.ReedSeymour
