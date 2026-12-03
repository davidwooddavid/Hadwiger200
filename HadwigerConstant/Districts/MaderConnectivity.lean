import HadwigerConstant.Districts.MaderMinimum
import HadwigerConstant.Graph.SeparationExistence

/-!
# Connectivity of the same minimum-order Mader candidate

Each side of a small nontrivial separation contains a far vertex. Its
proved degree forces the side above the candidate order threshold.
Both sides are proper, so minimum order bounds their actual induced
edge counts. The two edge bounds contradict the original strict density
inequality. This is the separator proof in manuscript Lemma dist:mader.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Mader

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma edge_bound_of_smaller_candidate {μ : ℝ} {k : ℕ} (S : Finset V)
    (hmin : ∀ T : Finset V, Candidate G μ k T → S.card ≤ T.card)
    (T : Finset V) (hsmall : T.card < S.card) (hlarge : 2 * k + 1 ≤ T.card) :
    ((insideEdges G T).card : ℝ) ≤ μ * ((T.card : ℝ) - k) := by
  by_contra h
  have hT : Candidate G μ k T := ⟨hlarge, lt_of_not_ge h⟩
  have hsize := hmin T hT
  omega

/-- The literal minimum-order candidate is (k+1)-connected. -/
theorem minimum_candidate_connected {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hμ : (2 : ℝ) * k ≤ μ)
    (S : Finset V) (hS : Candidate G μ k S)
    (hmin : ∀ T : Finset V, Candidate G μ k T → S.card ≤ T.card) :
    VertexConnected (G.induce (S : Set V)) (k + 1) := by
  let H := G.induce (S : Set V)
  have hlarge := candidate_order_large hk hμ hS
  have horder : k + 1 < Fintype.card (S : Set V) := by rw [card_induced_finset]; omega
  by_contra hconn
  obtain ⟨T, hT, hTk⟩ := exists_separation_of_not_vertexConnected (G := H) (k + 1) horder hconn
  have hTk' : T.order ≤ k := by omega
  have hside (R : Separation H) (hR : R.Nontrivial) : 2 * k + 1 ≤ R.right.card := by
    obtain ⟨x, hx⟩ := hR.2
    have hdeg := minimum_candidate_degree hk hμ S hS hmin x
    have hdeg' : 2 * k < H.degree x := by
      have hreal : (2 : ℝ) * k < H.degree x := hμ.trans_lt hdeg
      exact_mod_cast hreal
    have hcard : H.degree x < R.right.card := separation_degree_lt_right R hx
    omega
  let L : Finset V := T.left.image Subtype.val
  let R : Finset V := T.right.image Subtype.val
  have hLcard : L.card = T.left.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hRcard : R.card = T.right.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hLsmall : L.card < S.card := by
    rw [hLcard]
    have h := T.flip.right_card_lt hT.symm
    simpa only [Separation.flip, card_induced_finset] using h
  have hRsmall : R.card < S.card := by
    rw [hRcard]
    simpa only [card_induced_finset] using T.right_card_lt hT
  have hLlarge : 2 * k + 1 ≤ L.card := by
    rw [hLcard]
    exact hside T.flip hT.symm
  have hRlarge : 2 * k + 1 ≤ R.card := by rw [hRcard]; exact hside T hT
  have hLedge := edge_bound_of_smaller_candidate S hmin L hLsmall hLlarge
  have hRedge := edge_bound_of_smaller_candidate S hmin R hRsmall hRlarge
  have hcover := separation_edgeCount_le T
  have hLimage := insideEdges_induce_image_card (G := G) S T.left
  have hRimage := insideEdges_induce_image_card (G := G) S T.right
  have heS : edgeCount H = (insideEdges G S).card := (insideEdges_card G S).symm
  change (insideEdges H T.left).card = (insideEdges G L).card at hLimage
  change (insideEdges H T.right).card = (insideEdges G R).card at hRimage
  rw [heS, hLimage, hRimage] at hcover
  have hcoverreal : ((insideEdges G S).card : ℝ) ≤
      (insideEdges G L).card + (insideEdges G R).card := by exact_mod_cast hcover
  have hcards := Finset.card_union_add_card_inter T.left T.right
  rw [T.cover, Finset.card_univ, card_induced_finset] at hcards
  change S.card + T.order = T.left.card + T.right.card at hcards
  have hcardsreal : (S.card : ℝ) + T.order = (L.card : ℝ) + R.card := by
    rw [hLcard, hRcard]
    exact_mod_cast hcards
  have hkreal : (T.order : ℝ) ≤ k := by exact_mod_cast hTk'
  have hμ0 : 0 ≤ μ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod := mul_nonneg hμ0 (sub_nonneg.mpr hkreal)
  have hstrict := hS.2
  nlinarith

end HadwigerConstant.Districts.Mader
