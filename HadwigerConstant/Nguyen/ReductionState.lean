import HadwigerConstant.Nguyen.BlockColours
import HadwigerConstant.Nguyen.IndependentPieceExtension

/-!
# The actual colouring state at a critical landmark

Nguyen Claim4.7 colours a growing prefix while keeping one carry part
uncoloured. The state retains the original vertex colours on the fixed
base, actual forbidden avoidance and the exact bound on colours used in
the current original independent class.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {F : V → Finset ℕ} {P B : Finset V} {base : V → ℕ} {k : ℕ}

/-- A literal prefix colouring at one critical landmark. -/
structure LandmarkColouring (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    (P B : Finset V) (base : V → ℕ)
    (Q : CriticalFitSequence P (fun v => (F v).card) k) (r : Fin Q.landmarkCount) where
  perm : Equiv.Perm (Fin Q.n)
  tail_fixed : ∀ i, (Q.landmark r).val < i.val → perm i = i
  colour : V → ℕ
  proper : IsPartialColoring G (fun _ => C)
    (B ∪ prefixVertices Q.part perm (Q.landmark r).val) colour
  base_fixed : ∀ x ∈ B, colour x = base x
  forbidden : ∀ x ∈ prefixVertices Q.part perm (Q.landmark r).val, colour x ∉ F x
  free : ∀ x ∈ prefixVertices Q.part perm (Q.landmark r).val, colour x ∉ B.image base
  colour_bound : ((prefixVertices Q.part perm (Q.landmark r).val).image colour).card ≤ Q.landmarkQ r

/-- Every actual permuted prefix remains inside the original independent class. -/
theorem CriticalFitSequence.prefixVertices_subset {weight : V → ℕ}
    (Q : CriticalFitSequence P weight k) (p : Equiv.Perm (Fin Q.n)) (m : ℕ) :
    prefixVertices Q.part p m ⊆ P := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
  exact Q.subset (p i) hxi

/-- The first landmark has an empty coloured prefix, so the original base
colouring is the actual initial state with zero new colours. -/
theorem initial_landmark_colouring (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    (P B : Finset V) (base : V → ℕ)
    (Q : CriticalFitSequence P (fun v => (F v).card) k)
    (hbase : IsPartialColoring G (fun _ => C) B base) :
    Nonempty (LandmarkColouring G C F P B base Q ⟨0, Q.landmarkCount_pos⟩) := by
  refine ⟨{
    perm := Equiv.refl _
    tail_fixed := fun _ _ => rfl
    colour := base
    proper := ?_
    base_fixed := fun _ _ => rfl
    forbidden := ?_
    free := ?_
    colour_bound := ?_ }⟩
  · simpa [prefixVertices, prefixIndices] using hbase
  · simp [prefixVertices, prefixIndices]
  · simp [prefixVertices, prefixIndices]
  · simp [prefixVertices, prefixIndices]

end

end HadwigerConstant.Nguyen
