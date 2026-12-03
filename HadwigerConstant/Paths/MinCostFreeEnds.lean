import HadwigerConstant.Paths.MinCostPathEncoding

/-!
# Interchangeable source and sink copies

The paper's flow has one source and one sink, so sink-copy labels carry
no graph information. This file allows any B endpoint to use any sink
copy, proves the exact relabelling equivalence with the earlier Hall
encoding, and preserves the full objective for every vertex weight.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost.FreeEnds

open Menger
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {q : ℕ}

/-- Both endpoint choices are free. Sink labels are artificial copies of the common sink. -/
def Allowed : (V ⊕ Fin q) → (V ⊕ ↥B) → Prop
  | .inl v, .inl w => v = w ∨ G.Adj v w
  | .inl v, .inr _ => v ∈ B
  | .inr _, .inl w => w ∈ A
  | .inr _, .inr _ => False

noncomputable def ownSink (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q)))
    : (V ⊕ Fin q) → V ⊕ ↥B
  | .inl v => if hv : v ∈ B then
      match f.map (.inl v) with
      | .inl w => .inl w
      | .inr _ => .inr ⟨v, hv⟩
    else f.map (.inl v)
  | .inr i => f.map (.inr i)

omit [Fintype V] in
/-- Relabelling sinks does not change any original transition, including identity matches. -/
theorem ownSink_original_iff
    (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q)))
    (x : V ⊕ Fin q) (v : V) : ownSink f x = .inl v ↔ f.map x = .inl v := by
  cases x with
  | inl w =>
      by_cases hwB : w ∈ B <;> cases he : f.map (.inl w) <;> simp [ownSink, hwB, he]
  | inr i => rfl

omit [Fintype V] in
theorem ownSink_sink_imp
    (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q)))
    {x : V ⊕ Fin q} {b : B} (h : ownSink f x = .inr b) : x = .inl b.val := by
  cases x with
  | inl v =>
      have hvB : v ∈ B := by
        by_contra hvB
        have he : f.map (.inl v) = .inr b := by simpa [ownSink, hvB] using h
        have ha := f.admissible (.inl v)
        exact hvB (by simpa [he, Allowed] using ha)
      cases he : f.map (.inl v) with
      | inl w => simp [ownSink, hvB, he] at h
      | inr c =>
          have h' : (⟨v, hvB⟩ : B) = b := by simpa [ownSink, hvB, he] using h
          have hvb : v = b.val := by
            exact congrArg Subtype.val h'
          exact congrArg Sum.inl hvb
  | inr i =>
      have he : f.map (.inr i) = .inr b := h
      have hbad := f.admissible (.inr i)
      simp [he, Allowed] at hbad

omit [Fintype V] in
theorem ownSink_injective
    (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q))) :
    Function.Injective (ownSink f) := by
  intro x y hxy
  cases he : ownSink f x with
  | inl v =>
      apply f.injective
      have hx := (ownSink_original_iff f x v).mp he
      have hy := (ownSink_original_iff f y v).mp (hxy.symm.trans he)
      exact hx.trans hy.symm
  | inr b =>
      have hx := ownSink_sink_imp f he
      have hy := ownSink_sink_imp f (hxy.symm.trans he)
      exact hx.trans hy.symm

omit [Fintype V] in
theorem ownSink_allowed
    (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q))) (x : V ⊕ Fin q) :
    Hall.Allowed G A B q x (ownSink f x) := by
  cases x with
  | inl v =>
      cases he : f.map (.inl v) with
      | inl w =>
          have ho := (ownSink_original_iff f (.inl v) w).mpr he
          rw [ho]
          simpa [he, Hall.Allowed, Allowed] using f.admissible (.inl v)
      | inr b =>
          have hvB : v ∈ B := by simpa [he, Allowed] using f.admissible (.inl v)
          simp [ownSink, hvB, he, Hall.Allowed]
  | inr i =>
      cases he : f.map (.inr i) with
      | inl v => simpa [ownSink, he, Hall.Allowed, Allowed] using f.admissible (.inr i)
      | inr b => have h := f.admissible (.inr i); simp [he, Allowed] at h

/-- A free-sink assignment gives an own-sink assignment with exactly the same original arcs. -/
noncomputable def toOwn (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q))) :
    Assignment (Hall.Allowed G A B q) :=
  ⟨ownSink f, ownSink_injective f, ownSink_allowed f⟩

omit [Fintype V] in
theorem ownSink_vertexCost (weight : V → ℝ)
    (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q))) (x : V ⊕ Fin q) :
    vertexCost weight x (ownSink f x) = vertexCost weight x (f.map x) := by
  cases x with
  | inl v =>
      by_cases hvB : v ∈ B <;> cases he : f.map (.inl v) <;> simp [ownSink, hvB, he, vertexCost]
  | inr i => simp [vertexCost]

/-- Relabelling has no cost, for arbitrary weights and with no approximation. -/
theorem toOwn_cost (weight : V → ℝ)
    (f : Assignment (Allowed (G := G) (A := A) (B := B) (q := q))) :
    (toOwn f).totalCost (vertexCost weight) = f.totalCost (vertexCost weight) := by
  apply Finset.sum_congr rfl
  intro x _
  exact ownSink_vertexCost weight f x

def ofOwn (f : Assignment (Hall.Allowed G A B q)) :
    Assignment (Allowed (G := G) (A := A) (B := B) (q := q)) where
  map := f.map
  injective := f.injective
  admissible := by
    intro x
    have h := f.admissible x
    cases x with
    | inl v =>
        cases he : f.map (.inl v) with
        | inl w => simpa [he, Hall.Allowed, Allowed] using h
        | inr b =>
            change v ∈ B
            have hvb : v = b.val := by simpa [he, Hall.Allowed] using h
            exact hvb.symm ▸ b.property
    | inr i =>
        cases he : f.map (.inr i) with
        | inl v => simpa [he, Hall.Allowed, Allowed] using h
        | inr b => simp [he, Hall.Allowed] at h

theorem ofOwn_cost (weight : V → ℝ) (f : Assignment (Hall.Allowed G A B q)) :
    (ofOwn f).totalCost (vertexCost weight) = f.totalCost (vertexCost weight) := rfl

/-- The exact saved system remains optimal when the artificial sink labels are freed. -/
theorem minimum_of_minimum_system (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hQ : Q.IsMinimum) :
    (ofOwn (PathEncoding.assignment Q)).IsMinimum (vertexCost (fun _ => (1 : ℝ))) := by
  intro f
  have h := PathEncoding.minimum_assignment_of_minimum_system Q hQ (toOwn f)
  rw [ofOwn_cost]
  rw [toOwn_cost] at h
  exact h

assert_no_sorry toOwn_cost
assert_no_sorry minimum_of_minimum_system
#print axioms minimum_of_minimum_system

end HadwigerConstant.Paths.MinCost.FreeEnds
