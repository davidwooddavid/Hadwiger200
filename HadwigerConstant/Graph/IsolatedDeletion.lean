import HadwigerConstant.Graph.Massed
import HadwigerConstant.Graph.InducedIncidentEdges
import HadwigerConstant.Graph.EdgeContraction

/-!
# Deleting an isolated non-root preserves massedness

Section4 extends its edge-local degree bound to every non-root by deleting
an isolated non-root and contradicting minimality. This file proves the
literal deletion argument, keeping both mass conditions and actual roots.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma incidentEdges_erase_isolated (v : V) (hiso : ∀ w, ¬ G.Adj v w) (Y : Finset V) :
    incidentEdges G (Y.erase v) = incidentEdges G Y := by
  ext ⟨⟨a, b⟩⟩
  simp only [mem_incidentEdges_pair, Finset.mem_erase]
  have ha : G.Adj a b → a ≠ v := fun h heq => hiso b (heq ▸ h)
  have hb : G.Adj a b → b ≠ v := fun h heq => hiso a (heq ▸ h.symm)
  tauto

lemma rho_erase_isolated (v : V) (hiso : ∀ w, ¬ G.Adj v w) (Y : Finset V) :
    rho G (Y.erase v) = rho G Y := congrArg Finset.card (incidentEdges_erase_isolated v hiso Y)

lemma image_nonroots_subtype (v : V) (roots : Finset V) :
    ((roots.subtype (fun w => w ≠ v))ᶜ.image Subtype.val) = rootsᶜ.erase v := by
  ext w
  simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_subtype, Finset.mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hwv, hwR⟩
    exact ⟨⟨w, hwv⟩, hwR, rfl⟩

/-- Every incident edge of a retained set survives isolated deletion. -/
lemma rho_delete_isolated (v : V) (hiso : ∀ w, ¬ G.Adj v w)
    (Y : Finset {w : V // w ≠ v}) :
    rho (G.induce {w | w ≠ v}) Y = rho G (Y.image Subtype.val) := by
  apply @rho_induce_closed V inferInstance inferInstance G {w | w ≠ v}
    (fun w => inferInstanceAs (Decidable (w ≠ v)))
    (inferInstanceAs (Fintype {w : V // w ≠ v})) Y
  intro x hx w hxw hwv
  exact hiso x.val (hwv ▸ hxw.symm)

/-- The isolated deletion changes neither incident edge count nor root names. -/
lemma rho_delete_isolated_nonroots (v : V) (hiso : ∀ w, ¬ G.Adj v w) (roots : Finset V) :
    rho (G.induce {w | w ≠ v}) (roots.subtype (fun w => w ≠ v))ᶜ = rho G rootsᶜ := by
  let Y : Finset {w : V // w ≠ v} := (roots.subtype (fun w => w ≠ v))ᶜ
  have hclosed : ∀ x ∈ Y, ∀ w, G.Adj x.val w → w ∈ {w | w ≠ v} := by
    intro x hx w hxw hwv
    exact hiso x.val (hwv ▸ hxw.symm)
  have hcount : rho (G.induce {w | w ≠ v}) Y = rho G (Y.image Subtype.val) :=
    @rho_induce_closed V inferInstance inferInstance G {w | w ≠ v}
      (fun w => inferInstanceAs (Decidable (w ≠ v)))
      (inferInstanceAs (Fintype {w : V // w ≠ v})) Y hclosed
  have himage : Y.image Subtype.val = rootsᶜ.erase v := by
    ext w
    simp only [Y, Finset.mem_image, Finset.mem_compl, Finset.mem_subtype, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hwv, hwR⟩
      exact ⟨⟨w, hwv⟩, hwR, rfl⟩
  change rho (G.induce {w | w ≠ v}) Y = rho G rootsᶜ
  rw [hcount, himage, rho_erase_isolated v hiso]

/-- Put the deleted isolated vertex on the near side of an induced split. -/
def Separation.addIsolated (v : V) (hiso : ∀ w, ¬ G.Adj v w)
    (T : Separation (G.induce {w | w ≠ v})) : Separation G where
  left := T.left.image Subtype.val ∪ {v}
  right := T.right.image Subtype.val
  cover := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hwv : w = v
    · exact Or.inl (Or.inr hwv)
    · rcases T.mem_left_or_right ⟨w, hwv⟩ with h | h
      · exact Or.inl (Or.inl ⟨⟨w, hwv⟩, h, rfl⟩)
      · exact Or.inr ⟨⟨w, hwv⟩, h, rfl⟩
  no_cross := by
    intro x hx hxr y hy hyl hxy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      have hxn : x' ∉ T.right := fun h => hxr (Finset.mem_image.mpr ⟨x', h, rfl⟩)
      have hyn : y' ∉ T.left := fun h => hyl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y', h, rfl⟩))
      exact T.no_cross x' hx' hxn y' hy' hyn hxy
    · have hxeq : x = v := Finset.mem_singleton.mp hx
      exact hiso y'.val (hxeq ▸ hxy)

lemma Separation.addIsolated_separator (v : V) (hiso : ∀ w, ¬ G.Adj v w)
    (T : Separation (G.induce {w | w ≠ v})) :
    (T.addIsolated v hiso).separator = T.separator.image Subtype.val := by
  ext w
  constructor
  · intro hw
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hxl : x ∈ T.left := by
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
        exact (Subtype.ext heq : y = x) ▸ hy
      · exact (x.property (Finset.mem_singleton.mp h)).elim
    exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxl, hx⟩, rfl⟩
  · intro hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩),
      Finset.mem_image.mpr ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩⟩

lemma Separation.addIsolated_far (v : V) (hiso : ∀ w, ¬ G.Adj v w)
    (T : Separation (G.induce {w | w ≠ v})) :
    (T.addIsolated v hiso).right \ (T.addIsolated v hiso).left =
      (T.right \ T.left).image Subtype.val := by
  ext w
  constructor
  · intro hw
    obtain ⟨hr, hl⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => hl
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, h, rfl⟩))⟩, rfl⟩
  · intro hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_sdiff.mp hx).1, rfl⟩, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp hx).2 ((Subtype.ext heq : y = x) ▸ hy)
    · exact x.property (Finset.mem_singleton.mp h)

lemma Separation.addIsolated_order (v : V) (hiso : ∀ w, ¬ G.Adj v w)
    (T : Separation (G.induce {w | w ≠ v})) : (T.addIsolated v hiso).order = T.order := by
  rw [Separation.order, T.addIsolated_separator v hiso,
    Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

lemma Separation.addIsolated_nontrivial (v : V) (hiso : ∀ w, ¬ G.Adj v w)
    (T : Separation (G.induce {w | w ≠ v})) (hT : T.Nontrivial) :
    (T.addIsolated v hiso).Nontrivial := by
  constructor
  · obtain ⟨x, hx⟩ := hT.1
    refine ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x, (Finset.mem_sdiff.mp hx).1, rfl⟩), ?_⟩⟩
    intro h
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_sdiff.mp hx).2 ((Subtype.ext heq : y = x) ▸ hy)
  · rw [T.addIsolated_far v hiso]
    exact hT.2.image _

/-- The literal two-condition preservation used in the paper's isolated
non-root deletion. The first inequality remains strict. -/
theorem Massed.delete_isolated {roots : Finset V} {mass : ℝ} (hG : Massed G roots mass)
    (hmass : 0 ≤ mass) (v : V) (hv : v ∉ roots) (hiso : ∀ w, ¬ G.Adj v w) :
    Massed (G.induce {w | w ≠ v}) (roots.subtype (fun w => w ≠ v)) mass := by
  constructor
  · have hcard := contraction_nonroots_card roots hv
    have hle : ((roots.subtype (fun w => w ≠ v))ᶜ.card : ℝ) ≤ (rootsᶜ.card : ℝ) := by
      exact_mod_cast (show (roots.subtype (fun w => w ≠ v))ᶜ.card ≤ rootsᶜ.card by omega)
    have hrho := rho_delete_isolated_nonroots v hiso roots
    have hcast : (rho G rootsᶜ : ℝ) =
        (rho (G.induce {w | w ≠ v}) (roots.subtype (fun w => w ≠ v))ᶜ : ℝ) := by exact_mod_cast hrho.symm
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hmass) hG.1).trans_eq hcast
  · intro T hT hrooted horder
    let L := T.addIsolated v hiso
    have hL : L.Nontrivial := T.addIsolated_nontrivial v hiso hT
    have hroots : roots ⊆ L.left := by
      intro w hw
      have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨w, hwv⟩, hrooted (Finset.mem_subtype.mpr hw), rfl⟩)
    have horderL : L.order < roots.card := by
      rw [T.addIsolated_order v hiso]
      rw [← contraction_roots_card roots hv]
      exact horder
    have hbound := hG.2 L hL hroots horderL
    have hrho := rho_delete_isolated v hiso (T.right \ T.left)
    rw [T.addIsolated_far v hiso, Finset.card_image_of_injective _ Subtype.val_injective] at hbound
    have hcast : (rho (G.induce {w | w ≠ v}) (T.right \ T.left) : ℝ) =
        (rho G ((T.right \ T.left).image Subtype.val) : ℝ) := by
      exact_mod_cast hrho
    exact hcast.trans_le hbound

end HadwigerConstant.Graph
