import HadwigerConstant.Paths.ShortestWalkLevels

/-!
# Three disjoint neighbourhoods at separated shortest-path levels

Section4 uses the terminal y and the vertices at positions 1 and
length-3 of a shortest connector of length at least seven. Distance
levels prove every claimed nonadjacency and neighbourhood disjointness,
including the full ambient neighbourhood of y.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths

open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem three_neighborhood_packing (allowed : Set V) (outside : Finset V)
    (houtside : (outside : Set V) ⊆ allowed)
    (base y u w : allowed) (length : ℕ) (hlength : 7 ≤ length)
    (hy : (G.induce allowed).dist base y = length)
    (hu : (G.induce allowed).dist base u + 3 = length)
    (hw : (G.induce allowed).dist base w = 1) :
    3 + G.degree y.val + (G.neighborFinset u.val ∩ outside).card +
      (G.neighborFinset w.val ∩ outside).card ≤ Fintype.card V := by
  let H := G.induce allowed
  change H.dist base y = length at hy
  change H.dist base u + 3 = length at hu
  change H.dist base w = 1 at hw
  let N₁ := G.neighborFinset y.val
  let N₂ := G.neighborFinset u.val ∩ outside
  let N₃ := G.neighborFinset w.val ∩ outside
  have hlevels (a : allowed) (z : V) (hz : z ∈ allowed) (hadj : G.Adj a.val z) :
      H.dist base a ≤ H.dist base ⟨z, hz⟩ + 1 ∧
        H.dist base ⟨z, hz⟩ ≤ H.dist base a + 1 :=
    adjacent_distance_bounds base (show H.Adj a ⟨z, hz⟩ from hadj)
  have hYu : ¬ G.Adj y.val u.val := by
    intro hadj
    have h := adjacent_distance_bounds base (show H.Adj y u from hadj)
    omega
  have hYw : ¬ G.Adj y.val w.val := by
    intro hadj
    have h := adjacent_distance_bounds base (show H.Adj y w from hadj)
    omega
  have hUw : ¬ G.Adj u.val w.val := by
    intro hadj
    have h := adjacent_distance_bounds base (show H.Adj u w from hadj)
    omega
  have h12 : Disjoint N₁ N₂ := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨hzU, hzO⟩ := Finset.mem_inter.mp hz₂
    have hzA := houtside hzO
    have h₁ := hlevels y z hzA ((G.mem_neighborFinset y.val z).mp hz₁)
    have h₂ := hlevels u z hzA ((G.mem_neighborFinset u.val z).mp hzU)
    omega
  have h13 : Disjoint N₁ N₃ := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₃
    obtain ⟨hzW, hzO⟩ := Finset.mem_inter.mp hz₃
    have hzA := houtside hzO
    have h₁ := hlevels y z hzA ((G.mem_neighborFinset y.val z).mp hz₁)
    have h₃ := hlevels w z hzA ((G.mem_neighborFinset w.val z).mp hzW)
    omega
  have h23 : Disjoint N₂ N₃ := by
    apply Finset.disjoint_left.mpr
    intro z hz₂ hz₃
    obtain ⟨hzU, hzO⟩ := Finset.mem_inter.mp hz₂
    have hzW := (Finset.mem_inter.mp hz₃).1
    have hzA := houtside hzO
    have h₂ := hlevels u z hzA ((G.mem_neighborFinset u.val z).mp hzU)
    have h₃ := hlevels w z hzA ((G.mem_neighborFinset w.val z).mp hzW)
    omega
  have hyu : y.val ≠ u.val := by
    intro h
    have he : y = u := Subtype.ext h
    rw [he] at hy
    omega
  have hyw : y.val ≠ w.val := by
    intro h
    have he : y = w := Subtype.ext h
    rw [he] at hy
    omega
  have huw : u.val ≠ w.val := by
    intro h
    have he : u = w := Subtype.ext h
    rw [he] at hu
    omega
  have hYunot : ¬ G.Adj u.val y.val := fun h => hYu h.symm
  have hYwnot : ¬ G.Adj w.val y.val := fun h => hYw h.symm
  have hUwnot : ¬ G.Adj w.val u.val := fun h => hUw h.symm
  let marks : Finset V := {y.val, u.val, w.val}
  have hmarks : marks.card = 3 := by simp [marks, hyu, hyw, huw]
  have hmarked : Disjoint marks (N₁ ∪ N₂ ∪ N₃) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzneighbor
    simp only [marks, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp [N₁, N₂, N₃, hYu, hYw, hUw, hYunot, hYwnot, hUwnot] at hzneighbor
  have hc := Finset.card_le_card (Finset.subset_univ (marks ∪ (N₁ ∪ N₂ ∪ N₃)))
  rw [Finset.card_union_of_disjoint hmarked,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12, hmarks, Finset.card_univ] at hc
  simpa only [N₁, N₂, N₃, G.card_neighborFinset_eq_degree, Nat.add_assoc] using hc

assert_no_sorry three_neighborhood_packing
#print axioms three_neighborhood_packing

end HadwigerConstant.Paths
