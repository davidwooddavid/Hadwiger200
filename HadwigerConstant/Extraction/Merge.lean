import HadwigerConstant.Extraction.Separator
import HadwigerConstant.Extraction.PartialColoring

/-!
# Merging the two separator colourings

The final step in the nonconnected case of paper7.1 uses agreement on
the separator and the absence of edges between the open sides.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V]
  {G : SimpleGraph V} {U : Finset V} {L : V → Finset Color}

/-- Merge the two actual side colourings, preserving each on its entire side. -/
theorem merge_split (S : VertexSplit G U) (f g : V → Color)
    (hf : IsPartialColoring G L (S.left ∪ S.cut) f)
    (hg : IsPartialColoring G L (S.right ∪ S.cut) g)
    (hagree : ∀ x ∈ S.cut, f x = g x) :
    ∃ c : V → Color, IsPartialColoring G L U c ∧
      (∀ x ∈ S.left ∪ S.cut, c x = f x) ∧
      (∀ x ∈ S.right ∪ S.cut, c x = g x) := by
  classical
  let c (x : V) := if x ∈ S.left ∪ S.cut then f x else g x
  have hright : ∀ x ∈ S.right ∪ S.cut, c x = g x := by
    intro x hx
    by_cases hxF : x ∈ S.left ∪ S.cut
    · have hxZ : x ∈ S.cut := by
        rcases Finset.mem_union.mp hxF with hxL | hxZ
        · rcases Finset.mem_union.mp hx with hxR | hxZ
          · exact (Finset.disjoint_left.mp S.disjoint_lr hxL hxR).elim
          · exact hxZ
        · exact hxZ
      change (if x ∈ S.left ∪ S.cut then f x else g x) = g x
      rw [if_pos hxF]
      exact hagree x hxZ
    · change (if x ∈ S.left ∪ S.cut then f x else g x) = g x
      rw [if_neg hxF]
  have hleft : ∀ x ∈ S.left ∪ S.cut, c x = f x := by
    intro x hx
    change (if x ∈ S.left ∪ S.cut then f x else g x) = f x
    rw [if_pos hx]
  have hcover (x : V) (hx : x ∈ U) : x ∈ S.left ∪ S.cut ∨ x ∈ S.right ∪ S.cut := by
    have hx' : x ∈ (S.left ∪ S.right) ∪ S.cut := by rw [S.cover]; exact hx
    simp only [Finset.mem_union] at hx' ⊢
    tauto
  refine ⟨c, ⟨?_, ?_⟩, hleft, hright⟩
  · intro x hx
    rcases hcover x hx with hxF | hxR
    · rw [hleft x hxF]
      exact hf.1 x hxF
    · rw [hright x hxR]
      exact hg.1 x hxR
  · intro x hx y hy hxy heq
    by_cases hxF : x ∈ S.left ∪ S.cut
    · by_cases hyF : y ∈ S.left ∪ S.cut
      · apply hf.2 x hxF y hyF hxy
        simpa [hleft x hxF, hleft y hyF] using heq
      · have hyR := (hcover y hy).resolve_left hyF
        by_cases hxZ : x ∈ S.cut
        · have hxR : x ∈ S.right ∪ S.cut := Finset.mem_union_right _ hxZ
          apply hg.2 x hxR y hyR hxy
          simpa [hright x hxR, hright y hyR] using heq
        · have hxL := (Finset.mem_union.mp hxF).resolve_right hxZ
          have hyZ : y ∉ S.cut := fun h => hyF (Finset.mem_union_right _ h)
          have hyRO := (Finset.mem_union.mp hyR).resolve_right hyZ
          exact S.no_cross x hxL y hyRO hxy
    · have hxR := (hcover x hx).resolve_left hxF
      by_cases hyF : y ∈ S.left ∪ S.cut
      · by_cases hyZ : y ∈ S.cut
        · have hyR : y ∈ S.right ∪ S.cut := Finset.mem_union_right _ hyZ
          apply hg.2 x hxR y hyR hxy
          simpa [hright x hxR, hright y hyR] using heq
        · have hyL := (Finset.mem_union.mp hyF).resolve_right hyZ
          have hxZ : x ∉ S.cut := fun h => hxF (Finset.mem_union_right _ h)
          have hxRO := (Finset.mem_union.mp hxR).resolve_right hxZ
          exact S.no_cross y hyL x hxRO hxy.symm
      · have hyR := (hcover y hy).resolve_left hyF
        apply hg.2 x hxR y hyR hxy
        simpa [hright x hxR, hright y hyR] using heq

end HadwigerConstant.Extraction
