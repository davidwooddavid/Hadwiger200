import HadwigerConstant.Extraction.ReservedTemplate
import HadwigerConstant.Extraction.ImprovedParameters
import HadwigerConstant.Graph.ClosedNeighbourhood
import HadwigerConstant.Graph.ManyNeighbours

/-!
# The complete statement of the improved connectivity template

This is paper Lemma `ext2:template` (7.6) with the stated integer ceiling
and the host condition expressed in actual induced-graph degrees. The
finite-set induction constructs the extension on the original vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [Fintype V] [DecidableEq V] [DecidableEq Color]

theorem lowDegreeVertices_card (G : SimpleGraph V) (U : Finset V) (d : ℕ) :
    (lowDegreeVertices G U d).card =
      ((Finset.univ : Finset U).filter (fun x => (G.induce (U : Set V)).degree x < d)).card := by
  classical
  let S := (Finset.univ : Finset U).filter (fun x => (G.induce (U : Set V)).degree x < d)
  have hdegree (x : U) : (G.induce (U : Set V)).degree x =
      (U.filter (fun y => G.Adj x.val y)).card := by
    rw [degree_induce_finset, neighbour_intersection_eq_filter]
  have himage : S.image Subtype.val = lowDegreeVertices G U d := by
    ext x
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      lowDegreeVertices]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, by rwa [hdegree] at hy⟩
    · rintro ⟨hx, hd⟩
      exact ⟨⟨x, hx⟩, by simpa only [hdegree] using hd, rfl⟩
  rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem reserved_template (G : SimpleGraph V) (σ : ℝ) (h k m : ℕ)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hu : (σ + 2) * k ≤ (m + reservedTemplateLoss σ h k : ℕ))
    (hno : ¬ HasCliqueMinor G h)
    (hhosts : ∀ K : Finset V, VertexConnected (G.induce (K : Set V)) k →
      ((Finset.univ : Finset K).filter (fun x => (G.induce (K : Set V)).degree x <
        m + reservedTemplateLoss σ h k - k)).card ≤ 2 * k →
      Choosable (G.induce (K : Set V)) m)
    (L B : V → Finset Color) (A : Finset V) (f : V → Color)
    (hL : ∀ x, m + reservedTemplateLoss σ h k ≤ (L x).card)
    (hpre : IsPartialColoring G L A f)
    (hB : ∀ x ∉ A, (B x).card < k)
    (hbudget : k * A.card + (∑ x ∈ Finset.univ \ A, (B x).card) ≤ 2 * k ^ 2) :
    ∃ g : V → Color, IsPartialColoring G L Finset.univ g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∉ A, g x ∉ B x := by
  classical
  obtain ⟨g, hg, hgf, hgB⟩ := reserved_extension_template σ h k m (reservedTemplateLoss σ h k)
    hσ hh hk hk8 hu (reservedTemplateLoss_bounds hσ hh hk).1 hno
    (fun K hconn hcount => hhosts K hconn (by rwa [← lowDegreeVertices_card]))
    Finset.univ A (Finset.subset_univ A) f hpre B (fun x _ => hL x)
    (fun x hx => hB x (Finset.mem_sdiff.mp hx).2)
    (by rwa [cost_eq k Finset.univ A (Finset.subset_univ A) B])
  exact ⟨g, hg, hgf, fun x hx => hgB x (by simp [hx])⟩

assert_no_sorry lowDegreeVertices_card
assert_no_sorry reserved_template
#print axioms lowDegreeVertices_card
#print axioms reserved_template
end HadwigerConstant.Extraction
