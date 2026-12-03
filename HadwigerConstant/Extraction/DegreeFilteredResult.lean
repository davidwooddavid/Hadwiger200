import HadwigerConstant.Extraction.DegreeFilteredTemplate
import HadwigerConstant.Extraction.ReservedTemplateResult

/-!
# The complete statement of the basic connectivity template

This is paper Lemma `del:template` (7.1) with the stated integer slack
and the host condition expressed in actual induced-graph degrees.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [Fintype V] [DecidableEq V] [DecidableEq Color]

theorem degree_filtered_template (G : SimpleGraph V) (k m : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k - 1 - prefixSlack k ≤ m)
    (hhosts : ∀ K : Finset V, VertexConnected (G.induce (K : Set V)) k →
      ((Finset.univ : Finset K).filter (fun x => (G.induce (K : Set V)).degree x <
        m + templateLoss k - k)).card ≤ 2 * k →
      Choosable (G.induce (K : Set V)) m)
    (L B : V → Finset Color) (A : Finset V) (f : V → Color)
    (hL : ∀ x, m + templateLoss k ≤ (L x).card)
    (hpre : IsPartialColoring G L A f)
    (hB : ∀ x ∉ A, (B x).card < k)
    (hbudget : k * A.card + (∑ x ∈ Finset.univ \ A, (B x).card) ≤ 2 * k ^ 2) :
    ∃ g : V → Color, IsPartialColoring G L Finset.univ g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∉ A, g x ∉ B x := by
  classical
  obtain ⟨g, hg, hgf, hgB⟩ := degree_filtered_extension_template k m hk hm
    (fun K hconn hcount => hhosts K hconn (by rwa [← lowDegreeVertices_card]))
    Finset.univ A (Finset.subset_univ A) f hpre B (fun x _ => hL x)
    (fun x hx => hB x (Finset.mem_sdiff.mp hx).2)
    (by rwa [cost_eq k Finset.univ A (Finset.subset_univ A) B])
  exact ⟨g, hg, hgf, fun x hx => hgB x (by simp [hx])⟩

assert_no_sorry degree_filtered_template
#print axioms degree_filtered_template
end HadwigerConstant.Extraction
