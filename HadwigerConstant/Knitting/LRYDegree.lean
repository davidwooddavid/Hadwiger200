import HadwigerConstant.Knitting.LRYBase
import HadwigerConstant.Knitting.PartialForestResidualDegree

/-!
# The sharp outside-to-partial-knit degree bound in Liu--Rolek--Yu

Singleton terminal parts contribute no extra neighbour. At least one
non-singleton owner remains disconnected. Thus the number of connected
non-singleton owners is strictly smaller than the total number of
non-singleton owners. The exact sum over disjoint owner supports gives
the paper's bound d(u,C) at most 3k/2-1.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
open PartialForest
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]
  {G : SimpleGraph V} {groups : I → Finset V}

namespace Configuration
variable (C : Configuration G groups)

omit [Fintype I] in
lemma distinguished_owner_components : 2 ≤ (C.forest.ownerComponents C.left.owner).card := by
  apply Nat.succ_le_of_lt
  apply Finset.one_lt_card.mpr
  refine ⟨C.left, Finset.mem_filter.mpr ⟨C.left_mem, rfl⟩,
    C.right, Finset.mem_filter.mpr ⟨C.right_mem, C.same_owner.symm⟩, C.distinct⟩

omit [Fintype I] in
lemma distinguished_owner_large : 2 ≤ (groups C.left.owner).card := by
  apply Nat.succ_le_of_lt
  apply Finset.one_lt_card.mpr
  refine ⟨C.x, C.left.roots_sub C.x_root, C.y, ?_, C.x_ne_y⟩
  simpa only [C.same_owner] using C.right.roots_sub C.y_root

/-- A disconnected distinguished owner loses one of the possible bonuses. -/
theorem outside_forest_neighbor_bound (u : V) (hu : u ∉ C.forest.vertices) :
    2 * (G.neighborFinset u ∩ C.forest.vertices).card + 2 ≤
      3 * ∑ i, (groups i).card := by
  let large : Finset I := Finset.univ.filter (fun i => 2 ≤ (groups i).card)
  let bonus : Finset I := Finset.univ.filter
    (fun i => (C.forest.ownerComponents i).card = 1 ∧ 2 ≤ (groups i).card)
  have hsub : bonus ⊆ large := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hjlarge : C.left.owner ∈ large := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, C.distinguished_owner_large⟩
  have hjnot : C.left.owner ∉ bonus := by
    intro h
    have hc := (Finset.mem_filter.mp h).2.1
    have hd := C.distinguished_owner_components
    omega
  have hstrict : bonus.card + 1 ≤ large.card := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hjnot (h.symm ▸ hjlarge)⟩)
    omega
  have hlarge : 2 * large.card ≤ ∑ i, (groups i).card := by
    have heach (i : I) : (if 2 ≤ (groups i).card then 2 else 0) ≤ (groups i).card := by
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => heach i)
    have heq : (∑ i, if 2 ≤ (groups i).card then 2 else 0) = 2 * large.card := by
      calc
        (∑ i, if 2 ≤ (groups i).card then 2 else 0) =
            ∑ i, (if 2 ≤ (groups i).card then 1 else 0) * 2 := by
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> rfl
        _ = (∑ i, if 2 ≤ (groups i).card then 1 else 0) * 2 := (Finset.sum_mul _ _ _).symm
        _ = 2 * large.card := by simp [large, Nat.mul_comm]
    rwa [heq] at hsum
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => C.minimum.owner_neighbor_bound C.forest i u hu)
  rw [Finset.sum_add_distrib] at hsum
  have hbonus : (∑ i, if (C.forest.ownerComponents i).card = 1 ∧
      2 ≤ (groups i).card then 1 else 0) = bonus.card := by simp [bonus]
  rw [hbonus, ← C.forest.neighbor_count_eq_sum u] at hsum
  omega

omit [Fintype I] in
/-- The actual neighbourhood partition into forest and complement. -/
lemma degree_decomposition (u : V) : G.degree u =
    (G.neighborFinset u ∩ C.forest.vertices).card +
      (G.neighborFinset u \ C.forest.vertices).card := by
  have h := Finset.card_inter_add_card_sdiff (G.neighborFinset u) C.forest.vertices
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using h.symm

/-- Under the theorem's order and minimum-degree hypotheses, every
outside vertex has at least two neighbours outside the partial knit. -/
theorem outside_neighbors_at_least_two (k : ℕ)
    (hk : ∑ i, (groups i).card = k) (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (u : V) (hu : u ∉ C.forest.vertices) :
    2 ≤ (G.neighborFinset u \ C.forest.vertices).card := by
  have hbound := C.outside_forest_neighbor_bound u hu
  rw [hk] at hbound
  have hd := hdegree u
  rw [C.degree_decomposition u] at hd
  omega

omit [Fintype I] in
/-- An outside vertex is not its own neighbour, so its outside degree is
strictly smaller than the number of vertices outside the partial knit. -/
lemma outside_neighbors_lt (u : V) (hu : u ∉ C.forest.vertices) :
    (G.neighborFinset u \ C.forest.vertices).card <
      (Finset.univ \ C.forest.vertices).card := by
  have hsub : G.neighborFinset u \ C.forest.vertices ⊆
      (Finset.univ \ C.forest.vertices).erase u := by
    intro a ha
    obtain ⟨haN, haF⟩ := Finset.mem_sdiff.mp ha
    have hua := (G.mem_neighborFinset u a).mp haN
    exact Finset.mem_erase.mpr ⟨hua.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haF⟩⟩
  have hc := Finset.card_le_card hsub
  have hcount := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
  omega

theorem outside_size_at_least_three (k : ℕ)
    (hk : ∑ i, (groups i).card = k) (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2) :
    3 ≤ (Finset.univ \ C.forest.vertices).card := by
  obtain ⟨u, hu⟩ := C.outside_nonempty (by omega)
  have huF := (Finset.mem_sdiff.mp hu).2
  have htwo := C.outside_neighbors_at_least_two k hk hn hdegree u huF
  have hlt := C.outside_neighbors_lt u huF
  omega

end Configuration
end HadwigerConstant.Knitting.LRY
