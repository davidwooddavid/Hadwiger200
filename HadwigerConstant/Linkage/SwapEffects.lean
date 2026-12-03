import HadwigerConstant.Linkage.WalkSwap

/-! # Actual retained and freed vertices after a two-pair TW exchange -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i j : Fin k}

lemma swap_frees_internal (q : GraphPath G) (hKi : K.route i = some q) (hKj : K.route j = none)
    (hother : ∀ l, l ≠ i → l ≠ j → K.route l = L.route l)
    (x : V) (hxj : x ∈ L.branch j) (hxs : x ≠ ends j false) (hxt : x ≠ ends j true)
    (hxq : x ∉ q.vertices) : x ∉ K.vertices := by
  intro hxK
  obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hxK
  by_cases hli : l = i
  · subst l
    rw [branch_some i q hKi] at hxl
    exact hxq (List.mem_toFinset.mp hxl)
  · by_cases hlj : l = j
    · subst l
      simp only [branch, hKj, routeSupport, Finset.mem_insert, Finset.mem_singleton] at hxl
      exact hxl.elim hxs hxt
    · have hxL : x ∈ L.branch l := by
        change x ∈ routeSupport ends l (K.route l) at hxl
        rw [hother l hli hlj] at hxl
        exact hxl
      exact Finset.disjoint_left.mp (L.disjoint (fun he => hlj he.symm)) hxj hxL

lemma swap_retains_outside_deleted (hi : L.route i = none)
    (hother : ∀ l, l ≠ i → l ≠ j → K.route l = L.route l)
    (x : V) (hxL : x ∈ L.vertices) (hxj : x ∉ L.branch j) : x ∈ K.vertices := by
  obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hxL
  by_cases hli : l = i
  · subst l
    simp only [branch, hi, routeSupport, Finset.mem_insert, Finset.mem_singleton] at hxl
    exact hxl.elim (fun h => h ▸ K.endpoint_mem i false) (fun h => h ▸ K.endpoint_mem i true)
  · have hlj : l ≠ j := fun h => hxj (h ▸ hxl)
    apply Finset.mem_biUnion.mpr
    refine ⟨l, Finset.mem_univ _, ?_⟩
    change x ∈ routeSupport ends l (K.route l)
    rw [hother l hli hlj]
    exact hxl

lemma swap_vertex_outside_old (hi : L.route i = none)
    (hother : ∀ l, l ≠ i → l ≠ j → K.route l = L.route l)
    (x : V) (hxK : x ∉ K.vertices) (hxj : x ∉ L.branch j) : x ∉ L.vertices :=
  fun h => hxK (swap_retains_outside_deleted hi hother x h hxj)

lemma swap_first_neighbor [Fintype V] (q : GraphPath G) (hKi : K.route i = some q) (hKj : K.route j = none)
    (hother : ∀ l, l ≠ i → l ≠ j → K.route l = L.route l)
    (x : V) (hxj : x ∈ L.branch j) (hxs : x ≠ ends j false) (hxt : x ≠ ends j true)
    (hxq : x ∉ q.vertices) (b : Bool) (hadj : G.Adj (ends j b) x) : x ∈ K.firstNeighbors j b :=
  Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,
    swap_frees_internal q hKi hKj hother x hxj hxs hxt hxq⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
