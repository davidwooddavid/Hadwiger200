import HadwigerConstant.Graph.DistinctNeighbours
import HadwigerConstant.Graph.VertexConnectivity

/-!
# Replacing roots that are prescribed pair ends

Lemma8.7 first chooses distinct fresh neighbours for the roots that
are pair ends. The neighbours avoid all original roots and pair ends.
The replacement root map is injective and disjoint from the end set,
and every original root is either unchanged or joined to its replacement.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The actual root-replacement data of8.7. -/
structure RootReplacementData (G : SimpleGraph V) (R Z : Finset V) where
  root : R → V
  injective : Function.Injective root
  avoids_ends : ∀ r, root r ∉ Z
  unchanged : ∀ r, r.val ∉ Z → root r = r.val
  fresh : ∀ r, r.val ∈ Z → root r ∉ R
  step : ∀ r, r.val = root r ∨ G.Adj r.val (root r)

/-- The source proof's greedy selection with its precise2s+2ell budget. -/
theorem exists_root_replacement {s ell : ℕ} (R Z : Finset V)
    (hR : R.card = s) (hZ : Z.card ≤ 2 * ell)
    (hG : VertexConnected G (2 * s + 2 * ell)) :
    Nonempty (RootReplacementData G R Z) := by
  let D := R ∪ Z
  let O := R ∩ Z
  have hbudget : D.card + Fintype.card O ≤ 2 * s + 2 * ell := by
    have hu := Finset.card_union_le R Z
    have hi : O.card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
    have hc : Fintype.card O = O.card := Fintype.card_coe _
    dsimp [D]
    omega
  obtain ⟨f, hfi, hf⟩ := distinct_neighbours_avoiding
    (G := G) (fun r : O => r.val) D (2 * s + 2 * ell)
    (fun r => hG.le_degree G r.val) hbudget
  let root (r : R) : V := if hr : r.val ∈ Z then f ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩ else r.val
  have hfR (r : O) : f r ∉ R := fun h => (hf r).2 (Finset.mem_union_left _ h)
  have hfZ (r : O) : f r ∉ Z := fun h => (hf r).2 (Finset.mem_union_right _ h)
  have hi : Function.Injective root := by
    intro r t heq
    by_cases hr : r.val ∈ Z
    · by_cases ht : t.val ∈ Z
      · have heqf : f ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩ =
            f ⟨t.val, Finset.mem_inter.mpr ⟨t.property, ht⟩⟩ := by
          simpa only [root, dif_pos hr, dif_pos ht] using heq
        have hv : r.val = t.val := congrArg (fun x : O => x.val) (hfi heqf)
        exact Subtype.ext hv
      · have h : f ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩ = t.val := by
          simpa only [root, dif_pos hr, dif_neg ht] using heq
        exact (hfR ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩ (h.symm ▸ t.property)).elim
    · by_cases ht : t.val ∈ Z
      · have h : r.val = f ⟨t.val, Finset.mem_inter.mpr ⟨t.property, ht⟩⟩ := by
          simpa only [root, dif_neg hr, dif_pos ht] using heq
        exact (hfR ⟨t.val, Finset.mem_inter.mpr ⟨t.property, ht⟩⟩ (h ▸ r.property)).elim
      · exact Subtype.ext (by simpa only [root, dif_neg hr, dif_neg ht] using heq)
  refine ⟨{
    root := root
    injective := hi
    avoids_ends := ?_
    unchanged := ?_
    fresh := ?_
    step := ?_ }⟩
  · intro r
    by_cases hr : r.val ∈ Z
    · simpa only [root, dif_pos hr] using hfZ ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩
    · simpa only [root, dif_neg hr] using hr
  · intro r hr
    exact dif_neg hr
  · intro r hr
    simpa only [root, dif_pos hr] using hfR ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩
  · intro r
    by_cases hr : r.val ∈ Z
    · exact Or.inr (by simpa only [root, dif_pos hr] using (hf ⟨r.val, Finset.mem_inter.mpr ⟨r.property, hr⟩⟩).1)
    · exact Or.inl (by simp only [root, dif_neg hr])

end HadwigerConstant.Graph
