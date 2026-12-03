import HadwigerConstant.Extraction.PartialColoring
import HadwigerConstant.Extraction.PrefixLoss

/-!
# Complete a partial colouring using its actual neighbour losses

The improved template needs only colours used on adjacent prefix
vertices, counted once in each remaining list. This is the same actual
reduced-list construction as the basic completion helper.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph
universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {L : V → Finset Color}

/-- Colour the remaining vertices from reduced lists after a prefix
has been precoloured, as in the connected case of Lemma7.1. The reduced
lists avoid every forbidden colour and every neighbour colour lost
to the prefix. -/
theorem complete_of_choosable_with_losses (U A : Finset V) (f : V → Color)
    (h : IsPartialColoring G L A f) (B : V → Finset Color) (m : ℕ)
    (hchoosable : Choosable (G.induce (U : Set V)) m)
    (hsize : ∀ x ∈ U \ A, m + (B x).card +
      (lostColours G A L (fun y => f y.val) x).card ≤ (L x).card) :
    ∃ g : V → Color, IsPartialColoring G L U g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ U \ A, g x ∉ B x := by
  classical
  let W : Set ↥U := {x | x.val ∉ A}
  let residual (x : W) : Finset Color := L x.val.val \ (B x.val.val ∪ lostColours G A L (fun y => f y.val) x.val.val)
  have hcard (x : W) : m ≤ (residual x).card := by
    have hx : x.val.val ∈ U \ A := Finset.mem_sdiff.mpr ⟨x.val.property, x.property⟩
    have hs := hsize x.val.val hx
    have hu := Finset.card_union_le (B x.val.val) (lostColours G A L (fun y => f y.val) x.val.val)
    have hbound : m + (B x.val.val ∪ lostColours G A L (fun y => f y.val) x.val.val).card ≤ (L x.val.val).card := by omega
    exact (Nat.le_sub_of_add_le hbound).trans (Finset.le_card_sdiff _ _)
  obtain ⟨c, hc⟩ := (hchoosable.induce W).listColorable residual hcard
  have hres (x : W) : c x ∈ L x.val.val ∧ c x ∉ B x.val.val ∪ lostColours G A L (fun y => f y.val) x.val.val :=
    Finset.mem_sdiff.mp (hc x)
  let g (x : V) : Color :=
    if hxA : x ∈ A then f x else if hxU : x ∈ U then c ⟨⟨x, hxU⟩, hxA⟩ else f x
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hxU
    by_cases hxA : x ∈ A
    · simpa [g, hxA] using h.1 x hxA
    · simpa [g, hxA, hxU] using (hres ⟨⟨x, hxU⟩, hxA⟩).1
  · intro x hxU y hyU hxy heq
    by_cases hxA : x ∈ A
    · by_cases hyA : y ∈ A
      · apply h.2 x hxA y hyA hxy
        simpa [g, hxA, hyA] using heq
      · have hc := (hres ⟨⟨y, hyU⟩, hyA⟩).1
        have hcolor : f x = c ⟨⟨y, hyU⟩, hyA⟩ := by
          simpa [g, hxA, hyA, hyU] using heq
        apply (hres ⟨⟨y, hyU⟩, hyA⟩).2
        apply Finset.mem_union_right
        apply Finset.mem_inter.mpr
        refine ⟨?_, Finset.mem_image.mpr ⟨⟨x, hxA⟩, ?_, hcolor⟩⟩
        · exact hc
        · simp only [prefixNeighbourIndices, Finset.mem_filter, Finset.mem_attach, true_and]
          exact hxy.symm
    · by_cases hyA : y ∈ A
      · have hc := (hres ⟨⟨x, hxU⟩, hxA⟩).1
        have hcolor : f y = c ⟨⟨x, hxU⟩, hxA⟩ := by
          simpa [g, hxA, hyA, hxU] using heq.symm
        apply (hres ⟨⟨x, hxU⟩, hxA⟩).2
        apply Finset.mem_union_right
        apply Finset.mem_inter.mpr
        refine ⟨hc, Finset.mem_image.mpr ⟨⟨y, hyA⟩, ?_, hcolor⟩⟩
        simp only [prefixNeighbourIndices, Finset.mem_filter, Finset.mem_attach, true_and]
        exact hxy
      · apply c.valid (show ((G.induce (U : Set V)).induce W).Adj
          ⟨⟨x, hxU⟩, hxA⟩ ⟨⟨y, hyU⟩, hyA⟩ from hxy)
        simpa [g, hxA, hyA, hxU, hyU] using heq
  · intro x hxA
    simp [g, hxA]
  · intro x hx
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    have hnot : c (⟨⟨x, hxU⟩, hxA⟩ : W) ∉ B x :=
      fun hb => (hres ⟨⟨x, hxU⟩, hxA⟩).2 (Finset.mem_union_left _ hb)
    simpa [g, hxA, hxU] using hnot


assert_no_sorry complete_of_choosable_with_losses
#print axioms complete_of_choosable_with_losses
end HadwigerConstant.Extraction
