import HadwigerConstant.History.InducedColouring
import HadwigerConstant.Deletion.Ordinary

/-!
# The two colouring parameters in the separation proof

The ordinary and list cases use their actual checked colouring numbers.
Their common monotonicity, isomorphism and small-deletion properties are
proved by cases. They are not assumed as abstract numerical axioms.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u v

inductive ColouringKind
  | ordinary
  | list
  deriving DecidableEq

namespace ColouringKind

noncomputable def value (kind : ColouringKind) {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  match kind with
  | .ordinary => chromaticNumberNat G
  | .list => listChromaticNumber G

theorem value_le_list (kind : ColouringKind) {V : Type u} [Finite V] (G : SimpleGraph V) :
    kind.value G ≤ listChromaticNumber G := by
  cases kind with
  | ordinary => exact chromaticNumberNat_le_listChromaticNumber G
  | list => exact le_rfl

theorem value_iso (kind : ColouringKind) {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : kind.value G = kind.value H := by
  cases kind with
  | ordinary =>
    apply Nat.le_antisymm
    · exact chromaticNumberNat_le_iff_colorable.mpr (by
        obtain ⟨c⟩ := colorable_chromaticNumberNat H
        exact ⟨c.comap e.toHom⟩)
    · exact chromaticNumberNat_le_iff_colorable.mpr (by
        obtain ⟨c⟩ := colorable_chromaticNumberNat G
        exact ⟨c.comap e.symm.toHom⟩)
  | list =>
    apply Nat.le_antisymm
    · exact listChromaticNumber_le_iff_choosable.mpr
        (History.choosable_of_iso e (choosable_listChromaticNumber H))
    · exact listChromaticNumber_le_iff_choosable.mpr
        (History.choosable_of_iso e.symm (choosable_listChromaticNumber G))

theorem induced_mono (kind : ColouringKind) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (A B : Set V) (hAB : A ⊆ B) : kind.value (G.induce A) ≤ kind.value (G.induce B) := by
  cases kind with
  | ordinary => exact History.induced_chromatic_mono A B hAB
  | list => exact History.induced_list_mono A B hAB

theorem delete_add_card (kind : ColouringKind) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (Z : Finset V) : kind.value G ≤ kind.value (G.induce ((Zᶜ : Finset V) : Set V)) + Z.card := by
  cases kind with
  | ordinary =>
    have hZ : (G.induce (Z : Set V)).Colorable Z.card := by
      simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] using SimpleGraph.colorable_of_fintype (G.induce (Z : Set V))
    have h := Deletion.colorable_of_complement G Z Z.card
      (chromaticNumberNat (G.induce ((Zᶜ : Finset V) : Set V))) hZ (colorable_chromaticNumberNat _)
    have hc := chromaticNumberNat_le_iff_colorable.mpr h
    change chromaticNumberNat G ≤ chromaticNumberNat (G.induce ((Zᶜ : Finset V) : Set V)) + Z.card
    omega
  | list =>
    have h := listChromaticNumber_le_delete_add_card G (Z : Set V)
    have hcomp : ((Zᶜ : Finset V) : Set V) = (Z : Set V)ᶜ := by ext v; simp
    change listChromaticNumber G ≤ listChromaticNumber (G.induce ((Zᶜ : Finset V) : Set V)) + Z.card
    rw [hcomp]
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using h

theorem delete_loss (kind : ColouringKind) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (Z : Finset V) : (kind.value G : ℝ) - Z.card ≤ kind.value (G.induce ((Zᶜ : Finset V) : Set V)) := by
  have h : (kind.value G : ℝ) ≤ kind.value (G.induce ((Zᶜ : Finset V) : Set V)) + Z.card := by
    exact_mod_cast kind.delete_add_card G Z
  linarith


theorem delete_set_loss (kind : ColouringKind) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (Z : Set V) : (kind.value G : ℝ) - Nat.card Z ≤ kind.value (G.induce Zᶜ) := by
  cases kind with
  | list =>
    have h : (listChromaticNumber G : ℝ) ≤ listChromaticNumber (G.induce Zᶜ) + Nat.card Z := by
      exact_mod_cast listChromaticNumber_le_delete_add_card G Z
    change (listChromaticNumber G : ℝ) - Nat.card Z ≤ listChromaticNumber (G.induce Zᶜ)
    linarith
  | ordinary =>
    have hZ : (G.induce Z).Colorable (Nat.card Z) := by
      simpa only [Nat.card_eq_fintype_card] using SimpleGraph.colorable_of_fintype (G.induce Z)
    obtain ⟨cZ⟩ := hZ
    obtain ⟨cR⟩ := colorable_chromaticNumberNat (G.induce Zᶜ)
    let f (x : V) : Fin (Nat.card Z) ⊕ Fin (chromaticNumberNat (G.induce Zᶜ)) :=
      if hx : x ∈ Z then .inl (cZ ⟨x, hx⟩) else .inr (cR ⟨x, hx⟩)
    have hf : G.Coloring (Fin (Nat.card Z) ⊕ Fin (chromaticNumberNat (G.induce Zᶜ))) :=
      SimpleGraph.Coloring.mk f (by
        intro x y hxy heq
        by_cases hx : x ∈ Z
        · by_cases hy : y ∈ Z
          · exact cZ.valid (show (G.induce Z).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
              (Sum.inl_injective (by simpa only [f, dif_pos hx, dif_pos hy] using heq))
          · simp only [f, dif_pos hx, dif_neg hy, reduceCtorEq] at heq
        · by_cases hy : y ∈ Z
          · simp only [f, dif_neg hx, dif_pos hy, reduceCtorEq] at heq
          · exact cR.valid (show (G.induce Zᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
              (Sum.inr_injective (by simpa only [f, dif_neg hx, dif_neg hy] using heq)))
    have hc : chromaticNumberNat G ≤ Nat.card Z + chromaticNumberNat (G.induce Zᶜ) :=
      chromaticNumberNat_le_iff_colorable.mpr
        (by simpa only [Fintype.card_sum, Fintype.card_fin] using hf.colorable)
    have hcR : (chromaticNumberNat G : ℝ) ≤ Nat.card Z + chromaticNumberNat (G.induce Zᶜ) := by exact_mod_cast hc
    change (chromaticNumberNat G : ℝ) - Nat.card Z ≤ chromaticNumberNat (G.induce Zᶜ)
    linarith

assert_no_sorry value_le_list
assert_no_sorry value_iso
assert_no_sorry induced_mono
assert_no_sorry delete_add_card
assert_no_sorry delete_loss
assert_no_sorry delete_set_loss
#print axioms delete_loss
end ColouringKind
end HadwigerConstant.Separation
