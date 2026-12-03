import HadwigerConstant.Paths.WeightedAssignment

/-!
# Interchangeable sinks with prescribed source choices

This is the source-constrained version of the free-endpoint sink
relabelling. The W supplies remain fixed and only C supplies may choose
their starts. Sink labels are artificial copies of the same terminal.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.FreeSinks

open MinCost
open scoped Classical

universe u v
variable {V : Type u} {I : Type v} {R : V → V → Prop} {starts : I → Set V} {T : Finset V}

def Allowed (R : V → V → Prop) (starts : I → Set V) (T : Finset V) :
    (V ⊕ I) → (V ⊕ ↥T) → Prop
  | .inl v, .inl w => v = w ∨ R v w
  | .inl v, .inr _ => v ∈ T
  | .inr i, .inl w => w ∈ starts i
  | .inr _, .inr _ => False

noncomputable def ownSink (f : Assignment (Allowed R starts T)) : (V ⊕ I) → V ⊕ ↥T
  | .inl v => if hv : v ∈ T then
      match f.map (.inl v) with
      | .inl w => .inl w
      | .inr _ => .inr ⟨v, hv⟩
    else f.map (.inl v)
  | .inr i => f.map (.inr i)

theorem ownSink_original_iff (f : Assignment (Allowed R starts T)) (x : V ⊕ I) (v : V) :
    ownSink f x = .inl v ↔ f.map x = .inl v := by
  cases x with
  | inl w => by_cases hwT : w ∈ T <;> cases he : f.map (.inl w) <;> simp [ownSink, hwT, he]
  | inr i => rfl

theorem ownSink_sink_imp (f : Assignment (Allowed R starts T)) {x : V ⊕ I} {b : T}
    (h : ownSink f x = .inr b) : x = .inl b.val := by
  cases x with
  | inl v =>
      have hvT : v ∈ T := by
        by_contra hvT
        have he : f.map (.inl v) = .inr b := by simpa [ownSink, hvT] using h
        exact hvT (by simpa [he, Allowed] using f.admissible (.inl v))
      cases he : f.map (.inl v) with
      | inl w => simp [ownSink, hvT, he] at h
      | inr c =>
          have h' : (⟨v, hvT⟩ : T) = b := by simpa [ownSink, hvT, he] using h
          exact congrArg Sum.inl (congrArg Subtype.val h')
  | inr i =>
      have he : f.map (.inr i) = .inr b := h
      have hbad := f.admissible (.inr i)
      simp [he, Allowed] at hbad

theorem ownSink_injective (f : Assignment (Allowed R starts T)) : Function.Injective (ownSink f) := by
  intro x y hxy
  cases he : ownSink f x with
  | inl v =>
      apply f.injective
      exact ((ownSink_original_iff f x v).mp he).trans
        ((ownSink_original_iff f y v).mp (hxy.symm.trans he)).symm
  | inr b =>
      exact (ownSink_sink_imp f he).trans (ownSink_sink_imp f (hxy.symm.trans he)).symm

theorem ownSink_allowed (f : Assignment (Allowed R starts T)) (x : V ⊕ I) :
    RelativeAssignment.Allowed R starts T x (ownSink f x) := by
  cases x with
  | inl v =>
      cases he : f.map (.inl v) with
      | inl w =>
          rw [(ownSink_original_iff f (.inl v) w).mpr he]
          simpa [he, RelativeAssignment.Allowed, Allowed] using f.admissible (.inl v)
      | inr b =>
          have hvT : v ∈ T := by simpa [he, Allowed] using f.admissible (.inl v)
          simp [ownSink, hvT, he, RelativeAssignment.Allowed]
  | inr i =>
      cases he : f.map (.inr i) with
      | inl v => simpa [ownSink, he, RelativeAssignment.Allowed, Allowed] using f.admissible (.inr i)
      | inr b => have h := f.admissible (.inr i); simp [he, Allowed] at h

noncomputable def toOwn (f : Assignment (Allowed R starts T)) :
    Assignment (RelativeAssignment.Allowed R starts T) :=
  ⟨ownSink f, ownSink_injective f, ownSink_allowed f⟩

variable [Fintype V] [Fintype I]

theorem toOwn_cost (weight : V → ℝ) (f : Assignment (Allowed R starts T)) :
    (toOwn f).totalCost (sourceVertexCost weight) = f.totalCost (sourceVertexCost weight) := by
  apply Finset.sum_congr rfl
  intro x _
  cases x with
  | inl v => by_cases hvT : v ∈ T <;> cases he : f.map (.inl v) <;>
      simp [toOwn, ownSink, hvT, he, sourceVertexCost]
  | inr i => simp [sourceVertexCost]

def ofOwn (f : Assignment (RelativeAssignment.Allowed R starts T)) : Assignment (Allowed R starts T) where
  map := f.map
  injective := f.injective
  admissible := by
    intro x
    have h := f.admissible x
    cases x with
    | inl v =>
        cases he : f.map (.inl v) with
        | inl w => simpa [he, RelativeAssignment.Allowed, Allowed] using h
        | inr b =>
            change v ∈ T
            have hvb : v = b.val := by simpa [he, RelativeAssignment.Allowed] using h
            exact hvb.symm ▸ b.property
    | inr i =>
        cases he : f.map (.inr i) with
        | inl v => simpa [he, RelativeAssignment.Allowed, Allowed] using h
        | inr b => simp [he, RelativeAssignment.Allowed] at h

theorem ofOwn_cost (weight : V → ℝ) (f : Assignment (RelativeAssignment.Allowed R starts T)) :
    (ofOwn f).totalCost (sourceVertexCost weight) = f.totalCost (sourceVertexCost weight) := rfl

/-- Freeing only artificial sink labels preserves the proved minimum, including all fixed supplies. -/
theorem minimum_of_own (weight : V → ℝ) (f : Assignment (RelativeAssignment.Allowed R starts T))
    (hmin : f.IsMinimum (sourceVertexCost weight)) :
    (ofOwn f).IsMinimum (sourceVertexCost weight) := by
  intro g
  have h := hmin (toOwn g)
  rw [ofOwn_cost]
  rw [toOwn_cost] at h
  exact h

assert_no_sorry minimum_of_own
#print axioms minimum_of_own

end HadwigerConstant.Paths.RelativeAugmentation.FreeSinks
