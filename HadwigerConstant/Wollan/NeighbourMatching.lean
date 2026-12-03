import HadwigerConstant.Wollan.CriticalHall

/-!
# Actual two-coloured neighbourhood-cover matchings

Wollan Lemma3.1 uses red edges covering a neighbourhood and blue edges
covering the remaining left vertices. The two colours together form a
literal bipartite matching, represented by finite endpoint pairs.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

structure PairMatching (M : Finset (A × B)) : Prop where
  left_unique : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f
  right_unique : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f

theorem PairMatching.union {M N : Finset (A × B)} (hM : PairMatching M) (hN : PairMatching N)
    (hLeft : ∀ e ∈ M, ∀ f ∈ N, e.1 ≠ f.1)
    (hRight : ∀ e ∈ M, ∀ f ∈ N, e.2 ≠ f.2) : PairMatching (M ∪ N) := by
  constructor
  · intro e he f hf hEq
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact hM.left_unique e he f hf hEq
    · exact (hLeft e he f hf hEq).elim
    · exact (hLeft f hf e he hEq.symm).elim
    · exact hN.left_unique e he f hf hEq
  · intro e he f hf hEq
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact hM.right_unique e he f hf hEq
    · exact (hRight e he f hf hEq).elim
    · exact (hRight f hf e he hEq.symm).elim
    · exact hN.right_unique e he f hf hEq

noncomputable def leftPairs (S : Finset A) (f : S → B) : Finset (A × B) :=
  Finset.univ.image (fun a => (a.val, f a))

noncomputable def rightPairs (T : Finset B) (f : T → A) : Finset (A × B) :=
  Finset.univ.image (fun b => (f b, b.val))

theorem mem_leftPairs (S : Finset A) (f : S → B) (e : A × B) :
    e ∈ leftPairs S f ↔ ∃ a : S, (a.val, f a) = e := by
  simp only [leftPairs, Finset.mem_image, Finset.mem_univ, true_and]

theorem mem_rightPairs (T : Finset B) (f : T → A) (e : A × B) :
    e ∈ rightPairs T f ↔ ∃ b : T, (f b, b.val) = e := by
  simp only [rightPairs, Finset.mem_image, Finset.mem_univ, true_and]

theorem leftPairs_matching (S : Finset A) (f : S → B) (hf : Function.Injective f) :
    PairMatching (leftPairs S f) := by
  constructor
  · intro e he g hg hEq
    obtain ⟨a, rfl⟩ := (mem_leftPairs S f e).mp he
    obtain ⟨b, rfl⟩ := (mem_leftPairs S f g).mp hg
    exact congrArg (fun x : S => (x.val, f x)) (Subtype.ext hEq)
  · intro e he g hg hEq
    obtain ⟨a, rfl⟩ := (mem_leftPairs S f e).mp he
    obtain ⟨b, rfl⟩ := (mem_leftPairs S f g).mp hg
    exact congrArg (fun x : S => (x.val, f x)) (hf hEq)

theorem rightPairs_matching (T : Finset B) (f : T → A) (hf : Function.Injective f) :
    PairMatching (rightPairs T f) := by
  constructor
  · intro e he g hg hEq
    obtain ⟨a, rfl⟩ := (mem_rightPairs T f e).mp he
    obtain ⟨b, rfl⟩ := (mem_rightPairs T f g).mp hg
    exact congrArg (fun x : T => (f x, x.val)) (hf hEq)
  · intro e he g hg hEq
    obtain ⟨a, rfl⟩ := (mem_rightPairs T f e).mp he
    obtain ⟨b, rfl⟩ := (mem_rightPairs T f g).mp hg
    exact congrArg (fun x : T => (f x, x.val)) (Subtype.ext hEq)

structure NeighbourCoverMatching (r : A → B → Prop) (S : Finset A) (T : Finset B) where
  red : Finset (A × B)
  blue : Finset (A × B)
  colours_disjoint : Disjoint red blue
  matching : PairMatching (red ∪ blue)
  allowed : ∀ e ∈ red ∪ blue, e.1 ∈ S ∧ e.2 ∈ T ∧ r e.1 e.2
  covers : ∀ a ∈ S, (∀ b ∈ T, r a b → ∃ x, (x, b) ∈ red) ∨ ∃ b, (a, b) ∈ blue

noncomputable def neighbourCover_of_full (r : A → B → Prop) (S : Finset A) (T : Finset B)
    (f : S → B) (hf : Function.Injective f) (hrel : ∀ a, f a ∈ T ∧ r a.val (f a)) :
    NeighbourCoverMatching r S T where
  red := ∅
  blue := leftPairs S f
  colours_disjoint := Finset.disjoint_empty_left _
  matching := by simpa only [Finset.empty_union] using leftPairs_matching S f hf
  allowed := by
    intro e he
    simp only [Finset.empty_union] at he
    obtain ⟨a, rfl⟩ := (mem_leftPairs S f e).mp he
    exact ⟨a.property, (hrel a).1, (hrel a).2⟩
  covers := by
    intro a ha
    exact Or.inr ⟨f ⟨a, ha⟩, (mem_leftPairs S f _).mpr ⟨⟨a, ha⟩, rfl⟩⟩

end HadwigerConstant.Wollan
