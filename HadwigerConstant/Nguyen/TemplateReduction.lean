import HadwigerConstant.Nguyen.FamilyReduction
import HadwigerConstant.Nguyen.ColourClasses

/-! # Nguyen's reduction for the actual good template -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- Full Lemma4.5 on the original graph, with the original template and
the actual colour classes of its induced graph. -/
theorem reduce_good_template (T : Template G C U) (k : ℕ) (hk : 1 ≤ k)
    (hC : 3 * k - 1 ≤ C.card) (hT : T.Witness k) (hGood : T.Good k)
    {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m)) :
    Nonempty (FamilyReduction G C T.forbidden (uncolouredClass U T.precoloured c)
      T.precoloured T.colour k) := by
  have hP (i : Fin m) : G.IsIndepSet
      ((uncolouredClass U T.precoloured c i : Finset V) : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy hne
    exact G.isIndepSet_iff.mp (colourClass_independent U c i)
      (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
  have hweight (i : Fin m) (x : V) (hx : x ∈ uncolouredClass U T.precoloured c i) :
      (T.forbidden x).card < k := by
    obtain ⟨hxClass, hxS⟩ := Finset.mem_sdiff.mp hx
    exact hGood x (Finset.mem_sdiff.mpr ⟨colourClass_subset U c i hxClass, hxS⟩)
  have hBP (i : Fin m) : Disjoint T.precoloured (uncolouredClass U T.precoloured c i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxP
    exact (Finset.mem_sdiff.mp hxP).2 hx
  have hbudget := precoloured_add_floor_weights_le T k hk hT
    (uncolouredClass U T.precoloured c) (uncolouredClass_disjoint U T.precoloured c)
    (uncolouredClass_cover U T.precoloured c)
  have himage : (T.precoloured.image T.colour).card ≤ T.precoloured.card := Finset.card_image_le
  exact reduce_independent_family G C T.forbidden k hk hC m
    (uncolouredClass U T.precoloured c) T.precoloured T.colour hP
    (uncolouredClass_disjoint U T.precoloured c) hweight hBP T.proper (by omega)

end
end HadwigerConstant.Nguyen
