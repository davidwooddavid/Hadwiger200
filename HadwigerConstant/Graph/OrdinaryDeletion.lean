import HadwigerConstant.Graph.RealParameters
import Mathlib.Util.AssertNoSorry

/-! # Ordinary colouring and vertex deletion in the rooted-host proof -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Assign separate palettes to the deleted vertices and their complement.
Each deleted vertex receives its own colour. -/
theorem colorable_of_delete (Z : Set V) {n : ℕ} (h : (G.induce Zᶜ).Colorable n) :
    G.Colorable (n + Fintype.card Z) := by
  obtain ⟨c⟩ := h
  let colour (v : V) : Fin n ⊕ Z := if hv : v ∈ Z then .inr ⟨v, hv⟩ else .inl (c ⟨v, hv⟩)
  have hValid : ∀ {v w}, G.Adj v w → colour v ≠ colour w := by
    intro v w hvw he
    by_cases hv : v ∈ Z
    · by_cases hw : w ∈ Z
      · have heq : v = w := congrArg (fun x : Z => x.val) (Sum.inr.inj (by simpa only [colour, dif_pos hv, dif_pos hw] using he))
        exact hvw.ne heq
      · simpa only [colour, dif_pos hv, dif_neg hw, Sum.inr_ne_inl] using he
    · by_cases hw : w ∈ Z
      · simpa only [colour, dif_neg hv, dif_pos hw, Sum.inl_ne_inr] using he
      · exact c.valid (show (G.induce Zᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw) (Sum.inl.inj (by simpa only [colour, dif_neg hv, dif_neg hw] using he))
  have hC := (SimpleGraph.Coloring.mk colour hValid).colorable
  simpa only [Fintype.card_sum, Fintype.card_fin] using hC

lemma chromaticNumberNat_le_delete_add_card (G : SimpleGraph V) (Z : Set V) :
    chromaticNumberNat G ≤ chromaticNumberNat (G.induce Zᶜ) + Fintype.card Z :=
  chromaticNumberNat_le_iff_colorable.mpr (colorable_of_delete Z (colorable_chromaticNumberNat _))

lemma chromaticNumberNat_sub_card_le_delete (G : SimpleGraph V) (Z : Set V) :
    chromaticNumberNat G - Fintype.card Z ≤ chromaticNumberNat (G.induce Zᶜ) :=
  Nat.sub_le_iff_le_add.mpr (chromaticNumberNat_le_delete_add_card G Z)

/-- Adding edges cannot decrease the ordinary chromatic number. -/
lemma chromaticNumberNat_mono_edges {H : SimpleGraph V} (hGH : G ≤ H) :
    chromaticNumberNat G ≤ chromaticNumberNat H := by
  obtain ⟨c⟩ := colorable_chromaticNumberNat H
  exact chromaticNumberNat_le_iff_colorable.mpr ⟨c.comap { toFun := id, map_rel' := fun h => hGH h }⟩

assert_no_sorry chromaticNumberNat_mono_edges
assert_no_sorry colorable_of_delete
assert_no_sorry chromaticNumberNat_le_delete_add_card
assert_no_sorry chromaticNumberNat_sub_card_le_delete
#print axioms chromaticNumberNat_sub_card_le_delete
end HadwigerConstant.Graph
