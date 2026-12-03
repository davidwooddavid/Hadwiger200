import HadwigerConstant.Extraction.PrefixLoss

/-!
# Completing a colouring from the actual remaining induced graph

Deletion only assumes choosability of the undeleted graph. The reduced
lists remove precisely the colours used on deleted neighbours. This
construction checks every edge joining the two colourings.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph Extraction
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [Fintype V] [DecidableEq V] [DecidableEq Color]

theorem complete_from_complement (G : SimpleGraph V) (D : Finset V)
    (L : V → Finset Color) (f : V → Color) (hf : IsPartialColoring G L D f) (m : ℕ)
    (hchoose : Choosable (G.induce ((Dᶜ : Finset V) : Set V)) m)
    (hsize : ∀ x ∉ D, m + (lostColours G D L (fun y => f y.val) x).card ≤ (L x).card) :
    ∃ g : V → Color, IsPartialColoring G L Finset.univ g ∧ ∀ x ∈ D, g x = f x := by
  let R : Set V := (Dᶜ : Finset V)
  let residual (x : R) := L x.val \ lostColours G D L (fun y => f y.val) x.val
  have hcard (x : R) : m ≤ (residual x).card := by
    have hx : x.val ∉ D := Finset.mem_compl.mp x.property
    exact (Nat.le_sub_of_add_le (hsize x.val hx)).trans (Finset.le_card_sdiff _ _)
  obtain ⟨c, hc⟩ := hchoose.listColorable residual hcard
  have hres (x : R) : c x ∈ L x.val ∧ c x ∉ lostColours G D L (fun y => f y.val) x.val :=
    Finset.mem_sdiff.mp (hc x)
  let g (x : V) : Color := if hx : x ∈ D then f x else c ⟨x, Finset.mem_compl.mpr hx⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro x _
    by_cases hx : x ∈ D
    · simpa only [g, dif_pos hx] using hf.1 x hx
    · simpa only [g, dif_neg hx] using (hres ⟨x, Finset.mem_compl.mpr hx⟩).1
  · intro x _ y _ hxy heq
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · exact hf.2 x hx y hy hxy (by simpa only [g, dif_pos hx, dif_pos hy] using heq)
      · have hr := hres (⟨y, Finset.mem_compl.mpr hy⟩ : R)
        have hcolor : f x = c ⟨y, Finset.mem_compl.mpr hy⟩ := by
          simpa only [g, dif_pos hx, dif_neg hy] using heq
        apply hr.2
        refine Finset.mem_inter.mpr ⟨hr.1, Finset.mem_image.mpr ⟨⟨x, hx⟩, ?_, hcolor⟩⟩
        simp only [prefixNeighbourIndices, Finset.mem_filter, Finset.mem_attach, true_and]
        exact hxy.symm
    · by_cases hy : y ∈ D
      · have hr := hres (⟨x, Finset.mem_compl.mpr hx⟩ : R)
        have hcolor : f y = c ⟨x, Finset.mem_compl.mpr hx⟩ := by
          simpa only [g, dif_neg hx, dif_pos hy] using heq.symm
        apply hr.2
        refine Finset.mem_inter.mpr ⟨hr.1, Finset.mem_image.mpr ⟨⟨y, hy⟩, ?_, hcolor⟩⟩
        simp only [prefixNeighbourIndices, Finset.mem_filter, Finset.mem_attach, true_and]
        exact hxy
      · exact c.valid (show (G.induce R).Adj ⟨x, Finset.mem_compl.mpr hx⟩
          ⟨y, Finset.mem_compl.mpr hy⟩ from hxy)
          (by simpa only [g, dif_neg hx, dif_neg hy] using heq)
  · intro x hx
    exact dif_pos hx

assert_no_sorry complete_from_complement
#print axioms complete_from_complement
end HadwigerConstant.Deletion
