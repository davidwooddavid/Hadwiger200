import HadwigerConstant.Knitting.PartialForestDegree
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# Summing the forest exchange and the residual degree bound

Owner forests have disjoint supports. The proved per-owner bound sums
to at most m+a neighbours in the partial forest, using the actual number
of non-singleton terminal parts. Removing the forest therefore retains
minimum degree at least delta(H)-m-a.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

omit [Fintype V] in
theorem owner_vertices_disjoint (F : PartialForest G groups) :
    Pairwise (fun i j => Disjoint (F.ownerVertices i) (F.ownerVertices j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro r hri hrj
  obtain ⟨A, hA, hrA⟩ := Finset.mem_biUnion.mp hri
  obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hrj
  obtain ⟨hAF, hAi⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBF, hBj⟩ := Finset.mem_filter.mp hB
  have hne : A ≠ B := by
    intro h
    exact hij (hAi.symm.trans ((congrArg ForestPiece.owner h).trans hBj))
  exact Finset.disjoint_left.mp (F.disjoint A hAF B hBF hne) hrA hrB

variable [Fintype I]

omit [Fintype V] in
theorem vertices_eq_owner_union (F : PartialForest G groups) :
    F.vertices = Finset.univ.biUnion (F.ownerVertices) := by
  ext r
  constructor
  · intro hr
    obtain ⟨A, hA, hrA⟩ := Finset.mem_biUnion.mp hr
    exact Finset.mem_biUnion.mpr ⟨A.owner, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_filter.mpr ⟨hA, rfl⟩, hrA⟩⟩
  · intro hr
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨A, hA, hrA⟩ := Finset.mem_biUnion.mp hi
    exact F.component_subset A (Finset.mem_filter.mp hA).1 hrA

theorem neighbor_count_eq_sum (F : PartialForest G groups) (u : V) :
    (G.neighborFinset u ∩ F.vertices).card =
      ∑ i, (G.neighborFinset u ∩ F.ownerVertices i).card := by
  rw [vertices_eq_owner_union]
  have hs : G.neighborFinset u ∩ Finset.univ.biUnion (F.ownerVertices) =
      Finset.univ.biUnion (fun i => G.neighborFinset u ∩ F.ownerVertices i) := by
    ext r
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  rw [hs]
  exact Finset.card_biUnion (fun i _ j _ hij =>
    (F.owner_vertices_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right)

/-- The first exchange gives the exact m+a forest-neighbour bound used by Section4. -/
theorem IsMinimum.total_neighbor_bound (F : PartialForest G groups) {bound m a s : ℕ}
    (hF : F.IsMinimum bound) (hadm : AdmissibleFamily groups a s)
    (hcount : ∑ i, (groups i).card ≤ m) (u : V) (hu : u ∉ F.vertices) :
    (G.neighborFinset u ∩ F.vertices).card ≤ m + a := by
  rw [neighbor_count_eq_sum]
  have heach (i : I) : (G.neighborFinset u ∩ F.ownerVertices i).card ≤
      (groups i).card + if 2 ≤ (groups i).card then 1 else 0 := by
    have h := hF.owner_neighbor_bound F i u hu
    have hflag : (if (F.ownerComponents i).card = 1 ∧ 2 ≤ (groups i).card then 1 else 0) ≤
        (if 2 ≤ (groups i).card then 1 else 0) := by split_ifs <;> omega
    exact h.trans (Nat.add_le_add_left hflag _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => heach i)
  rw [Finset.sum_add_distrib] at hsum
  have hflags : (∑ i, if 2 ≤ (groups i).card then 1 else 0) =
      (Finset.univ.filter (fun i => 2 ≤ (groups i).card)).card := by simp
  rw [hflags] at hsum
  have hparts := hadm.2
  omega

assert_no_sorry IsMinimum.total_neighbor_bound
#print axioms IsMinimum.total_neighbor_bound

end HadwigerConstant.Knitting.PartialForest
