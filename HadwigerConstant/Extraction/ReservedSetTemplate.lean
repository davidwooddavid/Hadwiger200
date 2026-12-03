import HadwigerConstant.Extraction.ReservedConnectedTemplate
import HadwigerConstant.Extraction.Cost

/-!
# Retaining the original vertex names in the reserved template

This adapter applies the finite-graph connected argument to an induced
vertex set, then returns a partial colouring on the original vertices.
The precolour cardinality and forbidden-set sum are preserved exactly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {L : V → Finset Color}

theorem reserved_extension_on_set (U A : Finset V) (hAU : A ⊆ U)
    (f : V → Color) (hpre : IsPartialColoring G L A f) (B : V → Finset Color)
    (σ : ℝ) (h k m lam : ℕ)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hu : (σ + 2) * k ≤ (m + lam : ℕ))
    (hlam : 2 * (k : ℝ) + prefixAverage σ h k + 3 * (h : ℝ) ^ (9 / 10 : ℝ) ≤ lam)
    (hno : ¬ HasCliqueMinor G h)
    (hchoosable : Choosable (G.induce (U : Set V)) m)
    (hL : ∀ x ∈ U, m + lam ≤ (L x).card)
    (hB : ∀ x ∈ U \ A, (B x).card < k)
    (hbudget : cost k A B U ≤ 2 * k ^ 2) :
    ∃ g : V → Color, IsPartialColoring G L U g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ U \ A, g x ∉ B x := by
  classical
  letI : Fintype (U : Set V) := inferInstance
  let A' : Finset U := A.subtype (fun x => x ∈ U)
  have hAimage : A'.image Subtype.val = A := by
    ext x
    simp only [A', Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hAU hx⟩, hx, rfl⟩
  have hAcard : A'.card = A.card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hAimage]
  have hSimage : (Finset.univ \ A').image Subtype.val = U \ A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
      A', Finset.mem_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxU, hxA⟩
      exact ⟨⟨x, hxU⟩, hxA, rfl⟩
  have hsum : (∑ x ∈ Finset.univ \ A', (B x.val).card) = ∑ x ∈ U \ A, (B x).card := by
    calc
      _ = ∑ x ∈ (Finset.univ \ A').image Subtype.val, (B x).card :=
        (Finset.sum_image (fun _ _ _ _ heq => Subtype.val_injective heq)).symm
      _ = _ := by rw [hSimage]
  have hpre' : IsPartialColoring (G.induce (U : Set V)) (fun x => L x.val) A'
      (fun x => f x.val) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact hpre.1 x.val (by simpa only [A', Finset.mem_subtype] using hx)
    · intro x hx y hy hxy
      exact hpre.2 x.val (by simpa only [A', Finset.mem_subtype] using hx)
        y.val (by simpa only [A', Finset.mem_subtype] using hy) hxy
  obtain ⟨g', hg', hgf, hgB⟩ := reserved_extension_of_choosable_host
    (G.induce (U : Set V)) σ h k m lam (fun x => L x.val) (fun x => B x.val) A'
    (fun x => f x.val) hσ hh hk hk8 hu hlam (noCliqueMinor_induce G (U : Set V) hno)
    hchoosable (fun x => hL x.val x.property) hpre'
    (fun x hx => hB x.val (Finset.mem_sdiff.mpr ⟨x.property, by
      simpa only [A', Finset.mem_subtype] using (Finset.mem_sdiff.mp hx).2⟩))
    (by
      rw [hAcard]
      calc
        _ = k * A.card + (∑ x ∈ Finset.univ \ A', (B x.val).card) := by
          congr 1
        _ = k * A.card + (∑ x ∈ U \ A, (B x).card) := by rw [hsum]
        _ ≤ _ := by rwa [← cost_eq k U A hAU B])
  let g : V → Color := fun x => if hx : x ∈ U then g' ⟨x, hx⟩ else f x
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simpa only [g, dif_pos hx] using hg'.1 ⟨x, hx⟩ (Finset.mem_univ _)
  · intro x hx y hy hxy
    have hvalid := hg'.2 ⟨x, hx⟩ (Finset.mem_univ _) ⟨y, hy⟩ (Finset.mem_univ _) hxy
    simpa only [g, dif_pos hx, dif_pos hy] using hvalid
  · intro x hx
    simpa only [g, dif_pos (hAU hx)] using hgf ⟨x, hAU hx⟩
      (by simpa only [A', Finset.mem_subtype] using hx)
  · intro x hx
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    simpa only [g, dif_pos hxU] using hgB ⟨x, hxU⟩
      (by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, A', Finset.mem_subtype] using hxA)

assert_no_sorry reserved_extension_on_set
#print axioms reserved_extension_on_set
end HadwigerConstant.Extraction
