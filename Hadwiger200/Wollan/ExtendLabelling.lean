import Mathlib.Data.Fintype.Sum

/-!
# Extending the actual partial target labelling of a separator

Wollan Lemma3.2 assigns target labels first to branch anchors and matched
ports, then extends injectively to all unused separator vertices. The
finite extension preserves every already assigned label.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

/-- The swap extension used by mathlib's equal-cardinality finset
extension theorem also preserves an embedding into a larger target. -/
theorem exists_embedding_extending (hcard : Fintype.card A ≤ Fintype.card B)
    (S : Finset A) (f : A → B) (hf : Set.InjOn f (S : Set A)) :
    ∃ e : A ↪ B, ∀ a ∈ S, e a = f a := by
  induction S using Finset.induction generalizing f with
  | empty =>
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨e, by simp⟩
  | @insert a S ha ih =>
    have hfS : Set.InjOn f (S : Set A) := hf.mono (Finset.subset_insert _ _)
    obtain ⟨e, he⟩ := ih f hfS
    let e' := e.trans (Equiv.swap (f a) (e a)).toEmbedding
    refine ⟨e', ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [e']
    · have hxa : x ≠ a := fun he => ha (he ▸ hx)
      have h₁ : e x ≠ f a := by
        rw [he x hx]
        exact fun h => hxa (hf (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) h)
      have h₂ : e x ≠ e a := fun h => hxa (e.injective h)
      change Equiv.swap (f a) (e a) (e x) = f x
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, he x hx]

theorem exists_embedding_extending_subtype (hcard : Fintype.card A ≤ Fintype.card B)
    (S : Finset A) (f : S ↪ B) :
    ∃ e : A ↪ B, ∀ a : S, e a.val = f a := by
  obtain ⟨base⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g : A → B := fun a => if ha : a ∈ S then f ⟨a, ha⟩ else base a
  have g_on (a : A) (ha : a ∈ S) : g a = f ⟨a, ha⟩ := by simp only [g, dif_pos ha]
  have hg : Set.InjOn g (S : Set A) := by
    intro a ha b hb h
    rw [g_on a ha, g_on b hb] at h
    exact congrArg Subtype.val (f.injective h)
  obtain ⟨e, he⟩ := exists_embedding_extending hcard S g hg
  refine ⟨e, ?_⟩
  intro a
  exact (he a.val a.property).trans (g_on a.val a.property)

end HadwigerConstant.Wollan
