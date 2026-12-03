import HadwigerConstant.SmallGraphs.CrossMatching

/-! # Counting the actual ends that cover matching edges -/

namespace HadwigerConstant.SmallGraphs
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma IsCrossMatching.endpoint_unique {S : Finset V} {M : Finset (V × V)}
    (h : IsCrossMatching G S M) {e f : V × V} (he : e ∈ M) (hf : f ∈ M)
    {v : V} (hve : v = e.1 ∨ v = e.2) (hvf : v = f.1 ∨ v = f.2) : e = f := by
  rcases hve with rfl | rfl <;> rcases hvf with hleft | hright
  · exact h.1.left_unique e he f hf hleft
  · exact ((h.2 f hf).2.1 (hright ▸ (h.2 e he).1)).elim
  · exact ((h.2 e he).2.1 (hleft.symm ▸ (h.2 f hf).1)).elim
  · exact h.1.right_unique e he f hf hright

omit [Fintype V] in
/-- Every matching edge covered by U or Z can be charged to a distinct
matching end in U union Z. -/
theorem IsCrossMatching.card_le_ends_cover {S : Finset V} {M : Finset (V × V)}
    (h : IsCrossMatching G S M) (U Z : Finset V)
    (hcover : ∀ e ∈ M, e.1 ∈ U ∪ Z ∨ e.2 ∈ U ∪ Z) :
    M.card ≤ (matchingEnds M ∩ U).card + Z.card := by
  let f : M → V := fun e => if e.val.1 ∈ U ∪ Z then e.val.1 else e.val.2
  have hfends (e : M) : f e = e.val.1 ∨ f e = e.val.2 := by
    by_cases he : e.val.1 ∈ U ∪ Z
    · exact Or.inl (if_pos he)
    · exact Or.inr (if_neg he)
  have hfcover (e : M) : f e ∈ U ∪ Z := by
    by_cases he : e.val.1 ∈ U ∪ Z
    · simpa only [f, if_pos he] using he
    · simpa only [f, if_neg he] using (hcover e.val e.property).resolve_left he
  have hfmatch (e : M) : f e ∈ matchingEnds M := by
    rcases hfends e with he | he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.val, e.property, he.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.val, e.property, he.symm⟩)
  let target := matchingEnds M ∩ (U ∪ Z)
  let g : M → target := fun e => ⟨f e, Finset.mem_inter.mpr ⟨hfmatch e, hfcover e⟩⟩
  have hginj : Function.Injective g := by
    intro e f' he
    have hval : f e = f f' := congrArg Subtype.val he
    apply Subtype.ext
    exact h.endpoint_unique e.property f'.property (hfends e)
      (hval.symm ▸ hfends f')
  have hcard : M.card ≤ target.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  have htarget : target ⊆ (matchingEnds M ∩ U) ∪ Z := by
    intro v hv
    obtain ⟨hm, hu | hz⟩ := Finset.mem_inter.mp hv |>.imp_right Finset.mem_union.mp
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hm, hu⟩)
    · exact Finset.mem_union_right _ hz
  exact hcard.trans ((Finset.card_le_card htarget).trans (Finset.card_union_le _ _))

end
end HadwigerConstant.SmallGraphs
