import HadwigerConstant.CriticalConnectivity.Basics
import HadwigerConstant.CriticalConnectivity.DensePiece
import HadwigerConstant.Graph.ClosedNeighbourhood
import HadwigerConstant.Graph.Separation

/-! # The exact degree loss on a strict shore of a cut -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph RootedHosts
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma degree_le_strict_shore_add_order (S : Separation G) (x : (S.right \ S.left : Finset V)) :
    G.degree x.val ≤ (G.induce ((S.right \ S.left : Finset V) : Set V)).degree x + S.order := by
  let A := S.right \ S.left
  have hxR : x.val ∈ S.right := (Finset.mem_sdiff.mp x.property).1
  have hxL : x.val ∉ S.left := (Finset.mem_sdiff.mp x.property).2
  have hsub : G.neighborFinset x.val \ A ⊆ S.separator := by
    intro y hy
    obtain ⟨hyN, hyA⟩ := Finset.mem_sdiff.mp hy
    have hxy : G.Adj x.val y := (G.mem_neighborFinset _ _).mp hyN
    have hyR : y ∈ S.right := by
      by_contra hn
      have hyL := (S.mem_left_or_right y).resolve_right hn
      exact S.no_cross y hyL hn x.val hxR hxL hxy.symm
    have hyL : y ∈ S.left := by
      by_contra hn
      exact hyA (Finset.mem_sdiff.mpr ⟨hyR, hn⟩)
    exact Finset.mem_inter.mpr ⟨hyL, hyR⟩
  have hcount := Finset.card_le_card hsub
  have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset x.val) A
  rw [G.card_neighborFinset_eq_degree] at hsplit
  rw [degree_induce_finset]
  change G.degree x.val ≤ (G.neighborFinset x.val ∩ A).card + S.order
  change (G.neighborFinset x.val \ A).card ≤ S.order at hcount
  omega

/-- The half-unit loss is stated exactly. No non-complete critical-degree
lemma is needed for the source's linked-piece construction. -/
lemma strict_shore_minDegree {R : ℕ} (hG : ContractionCritical G R) (hR : 1 ≤ R)
    (S : Separation G) (hNonempty : (S.right \ S.left).Nonempty)
    (hsmall : 27 * S.order < 2 * R) :
    (25 * (S.order : ℝ) - 1) / 2 ≤ (G.induce ((S.right \ S.left : Finset V) : Set V)).minDegree := by
  let A := S.right \ S.left
  letI : Nonempty (A : Set V) := hNonempty.to_subtype
  obtain ⟨x, hx⟩ := (G.induce (A : Set V)).exists_minimal_degree_vertex
  have h1 := hG.le_degree hR x.val
  have h2 := degree_le_strict_shore_add_order S x
  change G.degree x.val ≤ (G.induce (A : Set V)).degree x + S.order at h2
  have hRsub : R-1+1 = R := by omega
  have hnat : 25 * S.order ≤ 2 * (G.induce (A : Set V)).degree x + 1 := by omega
  have hreal : 25 * (S.order : ℝ) ≤ 2 * ((G.induce (A : Set V)).degree x : ℝ) + 1 := by
    exact_mod_cast hnat
  rw [← hx] at hreal
  change (25 * (S.order : ℝ) - 1) / 2 ≤ ((G.induce (A : Set V)).minDegree : ℝ)
  linarith

end HadwigerConstant.CriticalConnectivity
