import HadwigerConstant.Extraction.PartialColoring
import HadwigerConstant.Extraction.Cost

/-!
# The low-degree deletion branch of the connectivity templates

This is the literal delete, induct and extend step in7.1 and7.6. The
new vertex avoids only colours on its actual neighbours and its own
forbidden set. The degree is counted in the current induced graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]

noncomputable def lowDegreeVertices (G : SimpleGraph V) (U : Finset V) (d : ℕ) : Finset V :=
  U.filter (fun x => (U.filter (fun y => G.Adj x y)).card < d)

theorem extend_low_degree (G : SimpleGraph V) (U A : Finset V) (L B : V → Finset Color)
    (x : V) (_hxU : x ∈ U) (hxA : x ∉ A) (f g : V → Color) (k u : ℕ)
    (hg : IsPartialColoring G L (U.erase x) g)
    (hgf : ∀ y ∈ A, g y = f y) (hgB : ∀ y ∈ U.erase x \ A, g y ∉ B y)
    (hL : u ≤ (L x).card) (hB : (B x).card < k)
    (hdegree : (U.filter (fun y => G.Adj x y)).card < u - k) :
    ∃ g' : V → Color, IsPartialColoring G L U g' ∧
      (∀ y ∈ A, g' y = f y) ∧ ∀ y ∈ U \ A, g' y ∉ B y := by
  classical
  let N := U.filter (fun y => G.Adj x y)
  let F := B x ∪ N.image g
  have hF : F.card < (L x).card := by
    change (B x ∪ N.image g).card < (L x).card
    have h₁ := Finset.card_union_le (B x) (N.image g)
    have h₂ : (N.image g).card ≤ N.card := Finset.card_image_le
    change N.card < u - k at hdegree
    omega
  obtain ⟨c, hcL, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
  have hcB : c ∉ B x := fun h => hcF (Finset.mem_union_left _ h)
  have hcN : c ∉ N.image g := fun h => hcF (Finset.mem_union_right _ h)
  let g' := Function.update g x c
  have hg' (y : V) (hy : y ≠ x) : g' y = g y := by simp only [g', Function.update_of_ne hy]
  refine ⟨g', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simpa [g'] using hcL
    · rw [hg' y hyx]
      exact hg.1 y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  · intro y hy z hz hyz heq
    by_cases hyx : y = x
    · subst y
      have hzx : z ≠ x := hyz.ne.symm
      apply hcN
      refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hyz⟩, ?_⟩
      simpa [g', hzx] using heq.symm
    · by_cases hzx : z = x
      · subst z
        apply hcN
        refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyz.symm⟩, ?_⟩
        simpa [g', hyx] using heq
      · apply hg.2 y (Finset.mem_erase.mpr ⟨hyx, hy⟩) z
          (Finset.mem_erase.mpr ⟨hzx, hz⟩) hyz
        simpa only [hg' y hyx, hg' z hzx] using heq
  · intro y hy
    have hyx : y ≠ x := fun h => hxA (h ▸ hy)
    exact (hg' y hyx).trans (hgf y hy)
  · intro y hy
    obtain ⟨hyU, hyA⟩ := Finset.mem_sdiff.mp hy
    by_cases hyx : y = x
    · subst y
      simpa [g'] using hcB
    · rw [hg' y hyx]
      exact hgB y (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyU⟩, hyA⟩)

assert_no_sorry extend_low_degree
#print axioms extend_low_degree
end HadwigerConstant.Extraction
