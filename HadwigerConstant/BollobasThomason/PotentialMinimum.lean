import HadwigerConstant.BollobasThomason.Potential
import HadwigerConstant.WoodExtremal.Vendor.Ops

/-! # The actual minimum minor for the Bollobas--Thomason potential -/

namespace HadwigerConstant.BollobasThomason
open KtMinor45
open scoped BigOperators Classical
noncomputable section
universe u
variable {V W : Type u} [Fintype V] [Fintype W]

def PotentialClass (b : ℝ) (n e : ℕ) : Prop := b ≤ (n : ℝ) ∧ potential b n ≤ (e : ℝ)

/-- The minimum is over actual minors satisfying the source potential class. -/
structure PotentialMinimum (G : SimpleGraph V) (H : SimpleGraph W) (b : ℝ) : Prop where
  minor : IsMinor H G
  feasible : PotentialClass b (Fintype.card W) (eC H)
  minimum : ∀ {X : Type u} [Fintype X] (J : SimpleGraph X),
    IsMinor J G → PotentialClass b (Fintype.card X) (eC J) →
      Fintype.card W+eC H ≤ Fintype.card X+eC J

theorem exists_potential_minimum (G : SimpleGraph V) (b : ℝ)
    (hG : PotentialClass b (Fintype.card V) (eC G)) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), PotentialMinimum G H b := by
  obtain ⟨W, instW, H, hminor, hclass, hmin⟩ := exists_minimal_minor G (PotentialClass b) hG
  exact ⟨W, instW, H, hminor, hclass, hmin⟩

namespace PotentialMinimum
variable {G : SimpleGraph V} {H : SimpleGraph W} {b : ℝ} (h : PotentialMinimum G H b)
include h
omit [Fintype V]

lemma smaller_minor_lt {X : Type u} [Fintype X] (J : SimpleGraph X)
    (hJ : IsMinor J H) (hcard : b ≤ (Fintype.card X : ℝ))
    (hscore : Fintype.card X+eC J < Fintype.card W+eC H) :
    (eC J : ℝ) < potential b (Fintype.card X) := by
  by_contra hge
  have hm := h.minimum J (hJ.trans h.minor) ⟨hcard, le_of_not_gt hge⟩
  omega

/-- The potential exceeds the complete-graph edge bound through order b+1. -/
lemma order_gt (hb : 1 < b) : b+1 < (Fintype.card W : ℝ) := by
  have hbn := h.feasible.1
  have hn : 1 < (Fintype.card W : ℝ) := hb.trans_le hbn
  by_contra hnupper
  have hpot := potential_gt_complete (by linarith : 0 < b) hn hbn (le_of_not_gt hnupper)
  have hmax : (eC H : ℝ) ≤ (Fintype.card W : ℝ)*((Fintype.card W : ℝ)-1)/2 := by
    have hc := H.card_edgeFinset_le_card_choose_two
    rw [← eC_eq_card] at hc
    have hcr : (eC H : ℝ) ≤ (Nat.choose (Fintype.card W) 2 : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_choose_two] at hcr
    exact hcr
  have hf := h.feasible.2
  nlinarith

lemma potential_pos (hb : 1 < b) : 0 < potential b (Fintype.card W) := by
  have hbn := h.feasible.1
  have hb0 : 0 < b := by linarith
  have hn : (0 : ℝ) < Fintype.card W := hb0.trans_le hbn
  have hl : 0 ≤ Real.log ((Fintype.card W : ℝ)/b) :=
    Real.log_nonneg ((le_div_iff₀ hb0).mpr (by simpa using hbn))
  dsimp [BollobasThomason.potential]
  positivity

lemma edgeCount_pos (hb : 1 < b) : 0 < eC H := by
  exact_mod_cast (h.potential_pos hb).trans_le h.feasible.2

/-- Edge minimality gives exactly ceil(f(n)) actual edges. -/
lemma edges_eq_ceil (hb : 1 < b) : eC H = Nat.ceil (potential b (Fintype.card W)) := by
  have hlow : Nat.ceil (potential b (Fintype.card W)) ≤ eC H := Nat.ceil_le.mpr h.feasible.2
  apply Nat.le_antisymm _ hlow
  by_contra hge
  have hlarge : Nat.ceil (potential b (Fintype.card W))+1 ≤ eC H := by omega
  obtain ⟨ed, hed⟩ : H.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, ← eC_eq_card]
    exact h.edgeCount_pos hb
  induction ed using Sym2.ind with
  | h x y =>
      have hxy : H.Adj x y := by simpa using hed
      let J := H.deleteEdges {s(x,y)}
      have hJ : IsMinor J H := isMinor_of_le (H.deleteEdges_le _)
      have hcount : eC J+1 = eC H := eC_delete_edge H hxy
      have hsmall := h.smaller_minor_lt J hJ h.feasible.1 (by omega)
      have hceil := Nat.le_ceil (potential b (Fintype.card W))
      have hn : Nat.ceil (potential b (Fintype.card W)) ≤ eC J := by omega
      have hnr : (Nat.ceil (potential b (Fintype.card W)) : ℝ) ≤ eC J := by exact_mod_cast hn
      linarith

/-- Every edge has the common-neighbour count forced by the potential
drop under its actual contraction. -/
lemma common_neighbours {x y : W} (hb : 1 < b) (hxy : H.Adj x y) :
    potential b (Fintype.card W)-potential b ((Fintype.card W : ℝ)-1)-1 <
      (tr H x y : ℝ) := by
  let C := contract H x y
  have hC : IsMinor C H := isMinor_contract H hxy
  have hc : Fintype.card ↥(({y} : Set W)ᶜ) = Fintype.card W-1 := card_compl_singleton y
  have hn := h.order_gt hb
  have hnNat : 1 ≤ Fintype.card W := by exact_mod_cast (show (1 : ℝ) ≤ Fintype.card W by linarith)
  have hcr : (Fintype.card ↥(({y} : Set W)ᶜ) : ℝ) = (Fintype.card W : ℝ)-1 := by
    rw [hc, Nat.cast_sub hnNat, Nat.cast_one]
  have hsmall := h.smaller_minor_lt C hC (by rw [hcr]; linarith) (by
    have he := hC.eC_le
    dsimp [C] at *
    rw [hc]
    omega)
  rw [hcr] at hsmall
  have hLoss := eC_contract_ge H hxy
  have hLossR : (eC H : ℝ) ≤ (eC C : ℝ)+1+tr H x y := by exact_mod_cast hLoss
  have hf := h.feasible.2
  linarith

/-- The minimum minor has no isolated vertex. -/
lemma degree_pos (hb : 1 < b) (v : W) : 0 < H.degree v := by
  by_contra hzero
  have hz : H.degree v = 0 := by omega
  let J := H.induce (({v} : Set W)ᶜ)
  have hJ : IsMinor J H := isMinor_induce H _
  have hc : Fintype.card ↥(({v} : Set W)ᶜ) = Fintype.card W-1 := card_compl_singleton v
  have hn := h.order_gt hb
  have hnNat : 1 ≤ Fintype.card W := by exact_mod_cast (show (1 : ℝ) ≤ Fintype.card W by linarith)
  have hcr : (Fintype.card ↥(({v} : Set W)ᶜ) : ℝ) = (Fintype.card W : ℝ)-1 := by
    rw [hc, Nat.cast_sub hnNat, Nat.cast_one]
  have he : eC J = eC H := by
    have hdel := eC_delete_vertex H v
    rw [hz, Nat.add_zero] at hdel
    exact hdel
  have hsmall := h.smaller_minor_lt J hJ (by rw [hcr]; linarith) (by rw [hc, he]; omega)
  rw [hcr, he] at hsmall
  have hstep := potential_strict_step (by linarith : 0 < b) (by linarith) h.feasible.1
  have hf := h.feasible.2
  linarith

end PotentialMinimum
end
end HadwigerConstant.BollobasThomason
