import HadwigerConstant.Extraction.ReservedPaletteSelection
import HadwigerConstant.Extraction.PrefixExceptionalCount
import HadwigerConstant.Extraction.PrefixLoss
import HadwigerConstant.Extraction.PrefixCost

/-!
# The full reserved-prefix colouring lemma

This is paper Lemma `ext2:prefix` (7.4). The colouring uses the actual
retained lists and a shared reserved palette. Every outside loss counts
actual colours. The exceptional vertices are exactly the many-neighbour
set from Lemma6.2. Choosing between this colouring and the greedy one
gives the stated minimum loss function.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open Graph Arithmetic.Assembly
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [Fintype V] [DecidableEq V] [DecidableEq Color]

theorem prefix_coloring_reserved_bound (G : SimpleGraph V) (σ : ℝ) (h k U : ℕ)
    (D : Finset V) (L B : V → Finset Color)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hD : D.card ≤ 2 * k) (hU : σ * k ≤ U)
    (hno : ¬ HasCliqueMinor G h)
    (hL : ∀ x, (L x).card = U) (hB : ∀ x ∈ D, (B x).card < k) :
    ∃ c : (G.induce (D : Set V)).Coloring Color,
      (∀ x : D, c x ∈ L x.val ∧ c x ∉ B x.val) ∧
      ∀ z ∉ D, ((lostColours G D L c z).card : ℝ) ≤
        prefixA σ * ((D.card : ℝ) + h) + 3 * (h : ℝ) ^ (9 / 10 : ℝ) := by
  classical
  have hh2 : 2 ≤ h := by
    have hexp := Real.add_one_le_exp (740 : ℝ)
    exact_mod_cast (show (2 : ℝ) ≤ h by linarith)
  obtain ⟨retained, hret⟩ := exists_retained_lists D L B U k (fun x _ => hL x) hB
  let C : Finset Color := Finset.univ.biUnion L
  have hLC (x : V) : L x ⊆ C := fun y hy =>
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hy⟩
  let T : Finset V := manyNeighbourVertices (G := G) D h
  obtain ⟨R, hlow, hup⟩ := exists_prefix_reserved_palette σ h k U D T L retained C
    hσ hh hk hk8 hD hU hL (fun x hx => (hret x hx).2) hLC
    (fun x hx => (hret x hx).1.trans (Finset.sdiff_subset.trans (hLC x)))
    (prefix_constraint_count G D h k hh2 hno hD hk8)
  let reserved : D → Finset Color := fun x => retained x.val ∩ R
  have hreserved (x : D) : reserved x ⊆ L x.val \ B x.val :=
    Finset.inter_subset_left.trans (hret x.val x.property).1
  have hsize (x : D) : (D.card + h - 1) / 2 ≤ (reserved x).card := by
    have hl := hlow x.val x.property
    have hdiv := Nat.mul_div_le (D.card + h - 1) 2
    have hnum : D.card + h - 1 ≤ D.card + h := Nat.sub_le _ _
    have hfloor : 2 * ((D.card + h - 1) / 2) ≤ D.card + h := hdiv.trans hnum
    have hfloor' : (2 : ℝ) * ((D.card + h - 1) / 2 : ℕ) ≤ (D.card : ℝ) + h := by
      exact_mod_cast hfloor
    have hr : (((D.card + h - 1) / 2 : ℕ) : ℝ) ≤ (reserved x).card := by
      change ((D.card : ℝ) + h) / 2 ≤ ((reserved x).card : ℝ) at hl
      linarith
    exact_mod_cast hr
  obtain ⟨c, hc, hcLB⟩ := prefix_coloring_reserved G D L B reserved h hh2 hno hreserved hsize
  refine ⟨c, hcLB, ?_⟩
  intro z hzD
  have hA := reserve_coefficient_bounds hσ
  have hω : 0 ≤ (h : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hzT : z ∈ T
  · have hR : ∀ x : D, c x ∈ R := fun x => (Finset.mem_inter.mp (hc x)).2
    have hloss := lostColours_card_le_reserved G D L c R hR z
    have hloss' : ((lostColours G D L c z).card : ℝ) ≤ (L z ∩ R).card := by
      exact_mod_cast hloss
    have hr := hup z hzT
    nlinarith [mul_nonneg (show 9 / 16 - prefixA σ ≥ 0 by linarith) hω]
  · have hsmall := outside_prefix_neighbours_lt G D h z hzD hzT
    have hloss := lostColours_card_le_neighbours G D L c z
    have hprefix := lostColours_card_le_prefix G D L c z
    have hloss' : ((lostColours G D L c z).card : ℝ) < h := by exact_mod_cast hloss.trans_lt hsmall
    have hprefix' : ((lostColours G D L c z).card : ℝ) ≤ D.card := by exact_mod_cast hprefix
    have hjh : 0 ≤ (D.card : ℝ) + h := by positivity
    nlinarith [mul_nonneg (show 0 ≤ prefixA σ - 1 / 2 by linarith) hjh]

/-- Paper7.4, including arbitrary original colour types and every outside
vertex simultaneously. The prefix order is D.card. -/
theorem reserved_prefix_coloring (G : SimpleGraph V) (σ : ℝ) (h k U : ℕ)
    (D : Finset V) (L B : V → Finset Color)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hD : D.card ≤ 2 * k) (hU : σ * k ≤ U)
    (hno : ¬ HasCliqueMinor G h)
    (hL : ∀ x, (L x).card = U) (hB : ∀ x ∈ D, (B x).card < k) :
    ∃ c : (G.induce (D : Set V)).Coloring Color,
      (∀ x : D, c x ∈ L x.val ∧ c x ∉ B x.val) ∧
      ∀ z ∉ D, ((lostColours G D L c z).card : ℝ) ≤
        prefixCost σ h D.card + 3 * (h : ℝ) ^ (9 / 10 : ℝ) := by
  classical
  by_cases hj : (D.card : ℝ) ≤ prefixA σ * ((D.card : ℝ) + h)
  · have hhpos : 0 < (h : ℝ) := (Real.exp_pos _).trans_le hh
    have hkpos : 0 < (k : ℝ) := by linarith
    have hU9 : 9 * (k : ℝ) ≤ U := (mul_le_mul_of_nonneg_right hσ hkpos.le).trans hU
    have hD' : (D.card : ℝ) ≤ 2 * k := by exact_mod_cast hD
    have hsize : k + D.card ≤ U := by exact_mod_cast (show (k : ℝ) + D.card ≤ U by linarith)
    obtain ⟨c, hc⟩ := prefix_coloring_greedy G D L B U k (fun x _ => hL x) hB hsize
    refine ⟨c, hc, ?_⟩
    intro z _
    have hloss := lostColours_card_le_prefix G D L c z
    have hloss' : ((lostColours G D L c z).card : ℝ) ≤ D.card := by exact_mod_cast hloss
    rw [prefixCost, min_eq_left hj]
    exact hloss'.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨c, hc, hbound⟩ := prefix_coloring_reserved_bound G σ h k U D L B
      hσ hh hk hk8 hD hU hno hL hB
    refine ⟨c, hc, ?_⟩
    simpa only [prefixCost, min_eq_right (le_of_not_ge hj)] using hbound

assert_no_sorry prefix_coloring_reserved_bound
assert_no_sorry reserved_prefix_coloring
#print axioms prefix_coloring_reserved_bound
#print axioms reserved_prefix_coloring

end HadwigerConstant.Extraction
