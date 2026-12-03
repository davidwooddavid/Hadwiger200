import HadwigerConstant.Extraction.PartialColoring

/-!
# Neighbour-specific ordinary precolouring extensions

Nguyen's minimal-template degree arguments prescribe one old precolour or
choose a new colour avoiding the actual neighbour colours. These elementary
extensions preserve every old value and require no avoidance of colours at
nonadjacent vertices.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}

/-- Insert a specified safe colour while retaining every actual old precolour. -/
theorem partial_insert_neighbour_safe {A : Finset V} {f : V → ℕ}
    (hf : IsPartialColoring G (fun _ => C) A f) (v : V) (hv : v ∉ A) (c : ℕ) (hc : c ∈ C)
    (hsafe : ∀ w ∈ A, G.Adj v w → c ≠ f w) :
    IsPartialColoring G (fun _ => C) (insert v A) (Function.update f v c) ∧
      ∀ w ∈ A, Function.update f v c w = f w := by
  have hold (w : V) (hw : w ∈ A) : w ≠ v := fun h => hv (h ▸ hw)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa only [Function.update_self] using hc
    · simpa only [Function.update_of_ne (hold w hw)] using hf.1 w hw
  · intro x hx y hy hxy heq
    by_cases hxv : x = v
    · subst x
      have hyv : y ≠ v := hxy.ne.symm
      have hyA : y ∈ A := (Finset.mem_insert.mp hy).resolve_left hyv
      apply hsafe y hyA hxy
      simpa only [Function.update_self, Function.update_of_ne hyv] using heq
    · by_cases hyv : y = v
      · subst y
        have hxA : x ∈ A := (Finset.mem_insert.mp hx).resolve_left hxv
        apply hsafe x hxA hxy.symm
        simpa only [Function.update_self, Function.update_of_ne hxv] using heq.symm
      · have hxA : x ∈ A := (Finset.mem_insert.mp hx).resolve_left hxv
        have hyA : y ∈ A := (Finset.mem_insert.mp hy).resolve_left hyv
        apply hf.2 x hxA y hyA hxy
        simpa only [Function.update_of_ne hxv, Function.update_of_ne hyv] using heq
  · intro w hw
    exact Function.update_of_ne (hold w hw) c f

/-- The actual forbidden set and actual neighbour count suffice to choose
one new colour. The output preserves every old colour exactly. -/
theorem extend_one_avoiding_neighbours {A : Finset V} {f : V → ℕ}
    (hf : IsPartialColoring G (fun _ => C) A f) (v : V) (hv : v ∉ A) (F : Finset ℕ)
    (hsize : F.card + (A.filter (fun w => G.Adj v w)).card < C.card) :
    ∃ g : V → ℕ, IsPartialColoring G (fun _ => C) (insert v A) g ∧
      (∀ w ∈ A, g w = f w) ∧ g v ∉ F := by
  let N := A.filter (fun w => G.Adj v w)
  have hcard : (F ∪ N.image f).card < C.card := by
    have h₁ := Finset.card_union_le F (N.image f)
    have h₂ : (N.image f).card ≤ N.card := Finset.card_image_le
    change F.card + N.card < C.card at hsize
    omega
  obtain ⟨c, hc, havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hcF : c ∉ F := fun h => havoid (Finset.mem_union_left _ h)
  have hcN : c ∉ N.image f := fun h => havoid (Finset.mem_union_right _ h)
  have hsafe : ∀ w ∈ A, G.Adj v w → c ≠ f w := by
    intro w hw hAdj heq
    apply hcN
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hAdj⟩, heq.symm⟩
  obtain ⟨hproper, hold⟩ := partial_insert_neighbour_safe hf v hv c hc hsafe
  exact ⟨Function.update f v c, hproper, hold, by simpa only [Function.update_self] using hcF⟩

end

end HadwigerConstant.Nguyen
