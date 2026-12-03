import HadwigerConstant.Nguyen.ChromaticContext

/-! # Exact precoloured intersection sums for Nguyen Claim4.10 -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ}

namespace ChromaticContext
variable (D : ChromaticContext G C U k m)

theorem sum_precoloured_intersections :
    (∑ i : Fin m, (D.template.precoloured ∩ D.originalClass i).card) =
      D.template.precoloured.card := by
  have hdisjoint : Pairwise fun i j : Fin m =>
      Disjoint (D.template.precoloured ∩ D.originalClass i)
        (D.template.precoloured ∩ D.originalClass j) := by
    intro i j hij
    exact (D.original_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcover : Finset.univ.biUnion (fun i => D.template.precoloured ∩ D.originalClass i) =
      D.template.precoloured := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hvi).1
    · intro hv
      have hvU := D.template.precoloured_subset hv
      rw [← colourClass_cover U D.original] at hvU
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvU
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hv, hvi⟩⟩
  have h := Finset.card_biUnion (s := Finset.univ) (fun i _ j _ hij => hdisjoint hij)
  rw [hcover] at h
  exact h.symm

end ChromaticContext
end
end HadwigerConstant.Nguyen
