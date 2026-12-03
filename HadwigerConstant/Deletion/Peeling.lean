import HadwigerConstant.Extraction.PartialColoring

/-!
# Colouring the actual peeling remainder after a fixed boundary

The finite induction removes a vertex of small current degree, colours
the smaller remainder, and adds that vertex back. It preserves every
boundary colour and allows a different available list at each vertex,
as required for the reserved vertices N* in paper6.7.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph Extraction
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {L : V → Finset Color}

theorem partial_insert_neighbours {A : Finset V} {f : V → Color}
    (hf : IsPartialColoring G L A f) (x : V) (hx : x ∉ A) (c : Color)
    (hcL : c ∈ L x) (hcN : c ∉ (A.filter (fun y => G.Adj x y)).image f) :
    IsPartialColoring G L (insert x A) (Function.update f x c) ∧
      ∀ y ∈ A, Function.update f x c y = f y := by
  classical
  have hold (y : V) (hy : y ∈ A) : y ≠ x := fun he => hx (he ▸ hy)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using hcL
    · simpa only [Function.update_of_ne (hold y hy)] using hf.1 y hy
  · intro y hy z hz hyz heq
    by_cases hyx : y = x
    · subst y
      have hzx := hyz.ne.symm
      have hzA : z ∈ A := (Finset.mem_insert.mp hz).resolve_left hzx
      apply hcN
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzA, hyz⟩,
        by simpa [hzx] using heq.symm⟩
    · by_cases hzx : z = x
      · subst z
        have hyA : y ∈ A := (Finset.mem_insert.mp hy).resolve_left hyx
        apply hcN
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA, hyz.symm⟩,
          by simpa [hyx] using heq⟩
      · have hyA : y ∈ A := (Finset.mem_insert.mp hy).resolve_left hyx
        have hzA : z ∈ A := (Finset.mem_insert.mp hz).resolve_left hzx
        exact hf.2 y hyA z hzA hyz (by simpa [hyx, hzx] using heq)
  · intro y hy
    exact Function.update_of_ne (hold y hy) c f

theorem peeling_extension (A Y : Finset V) (hAY : Disjoint A Y) (f : V → Color)
    (hf : IsPartialColoring G L A f)
    (hpeel : ∀ S ⊆ Y, S.Nonempty → ∃ x ∈ S,
      ((A ∪ S).filter (fun y => G.Adj x y)).card < (L x).card) :
    ∃ g : V → Color, IsPartialColoring G L (A ∪ Y) g ∧ ∀ x ∈ A, g x = f x := by
  classical
  revert hAY hpeel
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro hAY hpeel
    by_cases hY : Y.Nonempty
    · obtain ⟨x, hxY, hxdegree⟩ := hpeel Y Finset.Subset.rfl hY
      have hxA : x ∉ A := fun hx => Finset.disjoint_left.mp hAY hx hxY
      have hAY' : Disjoint A (Y.erase x) := hAY.mono_right (Finset.erase_subset x Y)
      have hpeel' : ∀ S ⊆ Y.erase x, S.Nonempty → ∃ y ∈ S,
          ((A ∪ S).filter (fun z => G.Adj y z)).card < (L y).card :=
        fun S hS hSne => hpeel S (hS.trans (Finset.erase_subset x Y)) hSne
      obtain ⟨g, hg, hgf⟩ := ih (Y.erase x) (Finset.erase_ssubset hxY) hAY' hpeel'
      let N := (A ∪ Y.erase x).filter (fun y => G.Adj x y)
      have hN : N.card ≤ ((A ∪ Y).filter (fun y => G.Adj x y)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨hyU, hxy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr
          ⟨(Finset.union_subset_union_right (Finset.erase_subset x Y)) hyU, hxy⟩
      have hforbid : (N.image g).card < (L x).card :=
        Finset.card_image_le.trans_lt (hN.trans_lt hxdegree)
      obtain ⟨c, hcL, hcN⟩ := Finset.exists_mem_notMem_of_card_lt_card hforbid
      have hxU : x ∉ A ∪ Y.erase x := by simp [hxA]
      obtain ⟨hg', hold⟩ := partial_insert_neighbours hg x hxU c hcL hcN
      have hcover : insert x (A ∪ Y.erase x) = A ∪ Y := by
        ext y
        by_cases hyx : y = x
        · subst y
          simp [hxY]
        · simp [hyx]
      refine ⟨Function.update g x c, by simpa only [hcover] using hg', ?_⟩
      intro y hy
      exact (hold y (Finset.mem_union_left _ hy)).trans (hgf y hy)
    · have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
      exact ⟨f, by simpa only [hY0, Finset.union_empty] using hf, fun _ _ => rfl⟩

assert_no_sorry partial_insert_neighbours
assert_no_sorry peeling_extension
#print axioms peeling_extension
end HadwigerConstant.Deletion
