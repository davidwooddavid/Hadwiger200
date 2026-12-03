import HadwigerConstant.Graph.CliqueAttachmentInjection
import HadwigerConstant.Graph.MinorModelImage
import HadwigerConstant.Graph.TargetUniversal
import HadwigerConstant.Graph.UniformInducedDensity
import HadwigerConstant.Graph.WoodExtremalInput
import HadwigerConstant.Graph.DistinctNeighbours

/-!
# The universal clique-and-matching model in Lemma8.8

The two graph properties (J1) and (J2) produce a small clique minor,
distinct attachment neighbours and one disjoint linkage. Exact uniform
edge averaging supplies the small set. This module performs the entire
final rooted-model construction from those properties. The explicit Wood
extremal theorem remains a named pending external input.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u

set_option maxHeartbeats 800000 in
/-- The last paragraph of8.8: actual (J1)/(J2), degree and order bounds
imply universality for K_s+ell K_2. -/
theorem clique_matching_universal_of_two_properties
    (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s ell p : ℕ) (hs : 2 ≤ s) (hp : 2 ≤ p)
    (horder : s + 2 * ell + p ≤ Fintype.card V)
    (gamma : ℝ) (hgamma : (9 : ℝ) / 2 * s * Real.sqrt (Real.log s) ≤ gamma)
    (hscale : 100 * gamma ≤ (p : ℝ) - 1)
    (hdegree : ∀ v, p + (s + 2 * ell) + s ≤ G.degree v)
    (hquad : ∀ Y : Finset V, Y.card = s + 2 * ell →
      (1 / 100 : ℝ) * (Yᶜ.card : ℝ) ^ 2 ≤ (edgeCount (G.induce ((Yᶜ : Finset V) : Set V)) : ℝ))
    (hlink : ∀ S : Finset V, S.card = p → Linked (G.induce ((Sᶜ : Finset V) : Set V)) (s + ell)) :
    TargetUniversal G (cliqueMatchingTarget s ell) := by
  classical
  refine ⟨by simpa only [cliqueMatchingLabels_card] using (show s + 2 * ell ≤ Fintype.card V by omega), ?_⟩
  intro r hr
  let Y : Finset V := Finset.univ.image r
  have hY : Y.card = s + 2 * ell := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, cliqueMatchingLabels_card]
  let V0 := ((Yᶜ : Finset V) : Set V)
  let G0 := G.induce V0
  have hcard0 : Fintype.card V0 = Yᶜ.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hpn : p ≤ Fintype.card V0 := by
    rw [hcard0, Finset.card_compl, hY]
    omega
  have he0 : (1 / 100 : ℝ) * (Fintype.card V0 : ℝ) ^ 2 ≤ (edgeCount G0 : ℝ) := by
    rw [hcard0]
    exact hquad Y hY
  obtain ⟨S', hS', heS'⟩ := exists_subset_quadratic_density G0 p hp hpn (1 / 100) (by norm_num) he0
  let V1 := (S' : Set V0)
  have hcard1 : Fintype.card V1 = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hS'
  have hV1 : Nonempty V1 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S'.card by omega)
    exact ⟨⟨x, hx⟩⟩
  have hgammaP : gamma * (p : ℝ) ≤ (1 / 100 : ℝ) * (p : ℝ) * (p - 1) := by
    have h := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) p)
    nlinarith only [h]
  have hwoodEdges : ((9 : ℝ) / 2 * s * Real.sqrt (Real.log s)) * Fintype.card V1 ≤
      (edgeCount (G0.induce (S' : Set V0)) : ℝ) := by
    rw [hcard1]
    exact (mul_le_mul_of_nonneg_right hgamma (Nat.cast_nonneg (α := ℝ) p)).trans (hgammaP.trans heS')
  obtain ⟨B0⟩ := hWood V1 (G0.induce (S' : Set V0)) s hs hV1 hwoodEdges
  let f : G0.induce (S' : Set V0) →g G :=
    { toFun x := x.val.val
      map_rel' := fun h => h }
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  let B : CliqueModel G s := (B0.toMinorModel.mapInjective f hf).toCliqueModel
  let S0 : Finset V := S'.image Subtype.val
  have hS0 : S0.card = p := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hS']
  have hB (i : Fin s) : B.branch i ⊆ (S0 : Set V) := by
    intro v hv
    change v ∈ (B0.toMinorModel.mapInjective f hf).branch i at hv
    rw [MinorModel.branch_mapInjective] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩
  have hSY : Disjoint S0 Y := by
    apply Finset.disjoint_left.mpr
    intro v hvS hvY
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvS
    exact (Finset.mem_compl.mp x.property) hvY
  let z : Fin s → V := B.representative
  have hz (i : Fin s) : z i ∈ B.branch i := B.representative_mem i
  let D := S0 ∪ Y
  have hbudget : D.card + Fintype.card (Fin s) ≤ p + (s + 2 * ell) + s := by
    have h := Finset.card_union_le S0 Y
    dsimp [D]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨y, hy, hydata⟩ := distinct_neighbours_avoiding z D (p + (s + 2 * ell) + s)
    (fun i => hdegree (z i)) hbudget
  have hyr (i : Fin s) (v : CliqueMatchingLabels s ell) : y i ≠ r v := by
    intro heq
    apply (hydata i).2
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, heq.symm⟩)
  let ends := cliqueAttachmentEnds r y
  have hendinj : Function.Injective (Function.uncurry ends) :=
    cliqueAttachmentEnds_injective r hr y hy hyr
  have houtEnds (i : Fin s ⊕ Fin ell) (b : Bool) : ends i b ∉ S0 := by
    have hroot (v : CliqueMatchingLabels s ell) : r v ∉ S0 := by
      intro hv
      exact Finset.disjoint_left.mp hSY hv (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    cases i with
    | inl i =>
        cases b
        · exact hroot (.inl i)
        · exact fun hv => (hydata i).2 (Finset.mem_union_left _ hv)
    | inr j => exact hroot (.inr (j, b))
  let ep (i : Fin s ⊕ Fin ell) (b : Bool) : ((S0ᶜ : Finset V) : Set V) :=
    ⟨ends i b, Finset.mem_compl.mpr (houtEnds i b)⟩
  have hepinj : Function.Injective (Function.uncurry ep) := by
    intro x y h
    exact hendinj (congrArg (fun v : ((S0ᶜ : Finset V) : Set V) => v.val) h)
  obtain ⟨Q0⟩ := (hlink S0 hS0).linkage_of_card_eq
    (show Fintype.card (Fin s ⊕ Fin ell) = s + ell by simp) ep hepinj
  let inclusion : G.induce ((S0ᶜ : Finset V) : Set V) →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  let Q : Linkage G ends := Q0.mapInjective inclusion Subtype.val_injective
  have hQ (i : Fin s ⊕ Fin ell) : (Q.path i).vertices ⊆ (S0 : Set V)ᶜ := by
    intro v hv
    change v ∈ ((Q0.mapInjective inclusion Subtype.val_injective).path i).vertices at hv
    rw [Linkage.vertices_mapInjective] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact Finset.mem_compl.mp x.property
  exact clique_matching_model_of_linkage B (S0 : Set V) hB r hr y z hz
    (fun i => (hydata i).1) Q hQ

end HadwigerConstant.Graph
