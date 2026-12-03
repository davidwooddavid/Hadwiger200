import HadwigerConstant.Nguyen.AdvanceLandmark

/-! # Induction through every critical landmark -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {F : V → Finset ℕ} {P B : Finset V} {base : V → ℕ} {k : ℕ}

/-- Every landmark is reached by the actual prefix-painting construction. -/
theorem all_landmark_colourings
    (Q : CriticalFitSequence P (fun v => (F v).card) k) (hk : 1 ≤ k)
    (hP : G.IsIndepSet (P : Set V)) (hBP : Disjoint B P)
    (hfree : k ≤ (C \ B.image base).card)
    (hbase : IsPartialColoring G (fun _ => C) B base)
    (r : Fin Q.landmarkCount) :
    Nonempty (LandmarkColouring G C F P B base Q r) := by
  have h : ∀ m (hm : m < Q.landmarkCount),
      Nonempty (LandmarkColouring G C F P B base Q ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact initial_landmark_colouring G C F P B base Q hbase
    | succ m ih =>
      intro hm
      obtain ⟨state⟩ := ih (by omega)
      exact advance_landmark_colouring Q hk hP hBP hfree ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl state
  exact h r.val r.isLt

end
end HadwigerConstant.Nguyen
