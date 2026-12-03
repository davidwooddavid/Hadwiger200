import HadwigerConstant.Deletion.Peeling
import HadwigerConstant.Deletion.ReservationVertices
import HadwigerConstant.Extraction.PrefixExceptionalCount
import HadwigerConstant.Extraction.PrefixLoss
import HadwigerConstant.Arithmetic.SmallGraphCoefficient

/-!
# Colouring the two actual deleted regions and controlling every loss

First colour the enlarged small set from reserved colours, then reverse
the sparse peeling. Sparse neighbours of exceptional remaining vertices
also use reserved colours. Every other remaining vertex is controlled
by its actual neighbour counts. This is paper6.7's full colouring step.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph Extraction Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [Fintype V] [DecidableEq V] [DecidableEq Color]

theorem colour_deleted_regions (G : SimpleGraph V) (Z Y : Finset V) (hZY : Disjoint Z Y)
    (t U : ℕ) (lam d : ℝ) (L : V → Finset Color) (R : Finset Color)
    (ht : 0 < (t : ℝ)) (hL : ∀ x, (L x).card = U)
    (hU : lam * t + 2 * (t : ℝ) ^ (9 / 10 : ℝ) ≤ U)
    (hlam : smallGraphL ≤ lam) (hlamd : 1 + d ≤ lam)
    (hsmall : Choosable (G.induce (Z : Set V)) ⌈smallGraphL * t⌉₊)
    (hlow : ∀ x ∈ Z ∪ reservedSparse G Z Y t, lam * t ≤ ((L x ∩ R).card : ℝ))
    (hupp : ∀ x ∈ deletionTargets G Z Y t,
      ((L x ∩ R).card : ℝ) ≤ lam * t + 2 * (t : ℝ) ^ (9 / 10 : ℝ))
    (hout : ∀ v ∉ Z ∪ Y, ((Y.filter (fun w => G.Adj v w)).card : ℝ) ≤ d * t)
    (hpeel : ∀ S ⊆ Y, S.Nonempty → ∃ x ∈ S,
      ((((Z ∪ S).filter (fun y => G.Adj x y)).card : ℕ) : ℝ) < (lam - 1 / 10000) * t) :
    ∃ f : V → Color, IsPartialColoring G L (Z ∪ Y) f ∧
      (∀ x ∈ Z ∪ reservedSparse G Z Y t, f x ∈ R) ∧
      ∀ x ∉ Z ∪ Y, ((lostColours G (Z ∪ Y) L (fun y => f y.val) x).card : ℝ) ≤
        lam * t + 2 * (t : ℝ) ^ (9 / 10 : ℝ) := by
  let I := Z ∪ reservedSparse G Z Y t
  let available (x : V) : Finset Color := if x ∈ I then L x ∩ R else L x
  have havail (x : V) : available x ⊆ L x := by
    by_cases hx : x ∈ I
    · simpa only [available, if_pos hx] using (Finset.inter_subset_left : L x ∩ R ⊆ L x)
    · simp only [available, if_neg hx, Finset.Subset.refl]
  have hlampos : 0 < lam := by
    have hLpos : 0 < smallGraphL := by norm_num [smallGraphL]
    linarith
  have hUpos : 0 < U := by
    have htU : 0 < (U : ℝ) := by nlinarith [Real.rpow_nonneg ht.le (9 / 10 : ℝ)]
    exact_mod_cast htU
  have hex : ∀ x : V, ∃ c : Color, c ∈ L x := by
    intro x
    exact Finset.card_pos.mp (by rw [hL]; exact hUpos)
  choose fallback hfallback using hex
  have hsmallLists (x : Z) : ⌈smallGraphL * (t : ℝ)⌉₊ ≤ (available x.val).card := by
    apply Nat.ceil_le.mpr
    have hxI : x.val ∈ I := Finset.mem_union_left _ x.property
    simp only [available, if_pos hxI]
    exact (mul_le_mul_of_nonneg_right hlam ht.le).trans (hlow x.val hxI)
  obtain ⟨c, hc⟩ := hsmall.listColorable (fun x => available x.val) hsmallLists
  let f₀ : V → Color := fun x => if hx : x ∈ Z then c ⟨x, hx⟩ else fallback x
  have hf₀ : IsPartialColoring G available Z f₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simpa only [f₀, dif_pos hx] using hc ⟨x, hx⟩
    · intro x hx y hy hxy
      have hvalid := c.valid (show (G.induce (Z : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      simpa only [f₀, dif_pos hx, dif_pos hy] using hvalid
  have hYlists (x : V) (hx : x ∈ Y) : lam * t ≤ ((available x).card : ℝ) := by
    by_cases hxI : x ∈ I
    · simpa only [available, if_pos hxI] using hlow x hxI
    · simp only [available, if_neg hxI, hL]
      nlinarith [Real.rpow_nonneg ht.le (9 / 10 : ℝ)]
  have hpeel' : ∀ S ⊆ Y, S.Nonempty → ∃ x ∈ S,
      ((Z ∪ S).filter (fun y => G.Adj x y)).card < (available x).card := by
    intro S hS hSne
    obtain ⟨x, hx, hdegree⟩ := hpeel S hS hSne
    refine ⟨x, hx, ?_⟩
    have hlists := hYlists x (hS hx)
    exact_mod_cast (show ((((Z ∪ S).filter (fun y => G.Adj x y)).card : ℕ) : ℝ) <
      (available x).card by nlinarith)
  obtain ⟨f, hf, _⟩ := peeling_extension Z Y hZY f₀ hf₀ hpeel'
  have hfL : IsPartialColoring G L (Z ∪ Y) f :=
    ⟨fun x hx => havail x (hf.1 x hx), hf.2⟩
  have hfR : ∀ x ∈ I, f x ∈ R := by
    intro x hx
    have hxD : x ∈ Z ∪ Y := (Finset.union_subset_union_right (reservedSparse_subset G Z Y t)) hx
    have hl := hf.1 x hxD
    simp only [available, if_pos hx] at hl
    exact (Finset.mem_inter.mp hl).2
  refine ⟨f, hfL, hfR, ?_⟩
  intro v hv
  by_cases hvT : v ∈ deletionTargets G Z Y t
  · have hsub : lostColours G (Z ∪ Y) L (fun y => f y.val) v ⊆ L v ∩ R := by
      intro colour hcolour
      obtain ⟨hcolourL, hcolourN⟩ := Finset.mem_inter.mp hcolour
      obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hcolourN
      have hvx : G.Adj v x.val := (Finset.mem_filter.mp hx).2
      have hxI : x.val ∈ I := by
        rcases Finset.mem_union.mp x.property with hxZ | hxY
        · exact Finset.mem_union_left _ hxZ
        · exact Finset.mem_union_right _ (neighbour_mem_reservedSparse G Z Y t hvT hxY hvx)
      exact Finset.mem_inter.mpr ⟨hcolourL, hxc ▸ hfR x.val hxI⟩
    have hcard : ((lostColours G (Z ∪ Y) L (fun y => f y.val) v).card : ℝ) ≤ (L v ∩ R).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hupp v hvT)
  · have hvZ : v ∉ Z := fun h => hv (Finset.mem_union_left _ h)
    have hvY : v ∉ Y := fun h => hv (Finset.mem_union_right _ h)
    have hvMany : v ∉ manyNeighbourVertices (G := G) Z t := by
      intro h
      exact hvT (Finset.mem_sdiff.mpr ⟨h, hvY⟩)
    have hzSmall := outside_prefix_neighbours_lt G Z t v hvZ hvMany
    have hzSmall' : ((Z.filter (fun w => G.Adj v w)).card : ℝ) < t := by exact_mod_cast hzSmall
    have hyBound := hout v hv
    have hcard := lostColours_card_le_neighbours G (Z ∪ Y) L (fun y => f y.val) v
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hZY.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at hcard
    have hcard' : ((lostColours G (Z ∪ Y) L (fun y => f y.val) v).card : ℝ) ≤
        (Z.filter (fun w => G.Adj v w)).card + (Y.filter (fun w => G.Adj v w)).card := by
      exact_mod_cast hcard
    nlinarith [Real.rpow_nonneg ht.le (9 / 10 : ℝ)]

assert_no_sorry colour_deleted_regions
#print axioms colour_deleted_regions
end HadwigerConstant.Deletion
