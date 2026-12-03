import HadwigerConstant.Linkage.PartialUnresolve

/-! # The literal resolution swap used by TW Claim4.3 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

lemma unresolve_vertices_subset (L : Partial G ends bound) (i : Fin k) : (L.unresolve i).vertices ⊆ L.vertices := by
  intro v hv
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  by_cases hji : j = i
  · subst j
    rw [unresolve_branch_self] at hj
    rcases Finset.mem_insert.mp hj with h | h
    · exact h ▸ L.endpoint_mem_branch i false
    · exact Finset.mem_singleton.mp h ▸ L.endpoint_mem_branch i true
  · rwa [unresolve_branch_other L i j hji] at hj

lemma unresolve_frees_internal (L : Partial G ends bound) (j : Fin k) (u : V)
    (hu : u ∈ L.branch j) (hus : u ≠ ends j false) (hut : u ≠ ends j true) :
    u ∉ (L.unresolve j).vertices := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  by_cases hij : i = j
  · subst i
    rw [unresolve_branch_self] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, hus, hut, false_or] at hi
  · rw [unresolve_branch_other L j i hij] at hi
    exact Finset.disjoint_left.mp (L.disjoint (fun h => hij h.symm)) hu hi

lemma replace_order_identity (L : Partial G ends bound) (i : Fin k) (v : V) (hv : v ∉ L.vertices)
    (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    (L.replace i v hv q hs ht hlen hsub).order + (L.branch i).card = L.order + q.walk.support.toFinset.card := by
  let K := L.replace i v hv q hs ht hlen hsub
  have ho := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => (L.branch j).card) (Finset.mem_univ i)
  have hn := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => (K.branch j).card) (Finset.mem_univ i)
  have he : (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (K.branch j).card) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (L.branch j).card := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [L.replace_branch_other i j (Finset.mem_erase.mp hj).1]
  rw [he, L.replace_branch_self] at hn
  rw [← L.order_eq_sum] at ho
  rw [← K.order_eq_sum] at hn
  change K.order + (L.branch i).card = L.order + q.walk.support.toFinset.card
  omega

lemma replace_vertices_subset (L : Partial G ends bound) (i : Fin k) (v : V) (hv : v ∉ L.vertices)
    (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    (L.replace i v hv q hs ht hlen hsub).vertices ⊆ insert v L.vertices := by
  intro x hx
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
  by_cases hji : j = i
  · subst j
    rw [replace_branch_self] at hj
    rcases Finset.mem_insert.mp (hsub hj) with rfl | hxi
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩)
  · rw [replace_branch_other L i j hji] at hj
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)

/-- Swap a resolved pair for a length-two resolution of a different pair
through one internal vertex. All new vertices already belonged to L. -/
theorem exists_resolution_swap (L : Partial G ends bound) (hbound : 2 ≤ bound)
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none)
    (p : GraphPath G) (hp : L.route j = some p)
    (hends : ends i false ≠ ends i true)
    (u : V) (hu : u ∈ L.branch j) (hus : u ≠ ends j false) (hut : u ≠ ends j true)
    (hsu : G.Adj (ends i false) u) (htu : G.Adj (ends i true) u) :
    ∃ K : Partial G ends bound, K.resolvedCount = L.resolvedCount ∧ K.route j = none ∧
      K.vertices ⊆ L.vertices ∧ K.order + (L.branch j).card ≤ L.order + 3 := by
  let H := L.unresolve j
  have huH : u ∉ H.vertices := L.unresolve_frees_internal j u hu hus hut
  have hiH : H.route i = none := (L.unresolve_route_other j i hij).trans hi
  obtain ⟨q, hqs, hqt, hqlen, hqwithin⟩ := two_edge_path hsu htu.symm
  have hqsub : q.walk.support.toFinset ⊆ insert u (H.branch i) := by
    intro x hx
    have hmem := hqwithin x (List.mem_toFinset.mp hx)
    rcases hmem with h | h | h
    · exact Finset.mem_insert_of_mem (h ▸ H.endpoint_mem_branch i false)
    · exact Finset.mem_insert_of_mem (h ▸ H.endpoint_mem_branch i true)
    · exact Finset.mem_insert.mpr (Or.inl h)
  let K := H.replace i u huH q hqs hqt (hqlen.trans hbound) hqsub
  have hresK : K.resolvedCount = H.resolvedCount + 1 := H.replace_resolvedCount_succ i hiH u huH q _ _ _ _
  have hresH := L.unresolve_resolvedCount j p hp
  change H.resolvedCount + 1 = L.resolvedCount at hresH
  have hKj : K.route j = none := by
    change Function.update H.route i (some q) j = none
    rw [Function.update_of_ne hij.symm]
    exact L.unresolve_route_self j
  have hsubset : K.vertices ⊆ L.vertices := by
    have hs := H.replace_vertices_subset i u huH q hqs hqt (hqlen.trans hbound) hqsub
    intro x hx
    rcases Finset.mem_insert.mp (hs hx) with rfl | hxH
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    · exact L.unresolve_vertices_subset j hxH
  have horderK := H.replace_order_identity i u huH q hqs hqt (hqlen.trans hbound) hqsub
  have horderH := L.unresolve_order j
  have hHi : (H.branch i).card = 2 := by
    change ((L.unresolve j).branch i).card = 2
    rw [L.unresolve_branch_other j i hij]
    simp only [branch, hi, routeSupport, Finset.card_pair hends]
  have hpairj : ({ends j false, ends j true} : Finset V).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hqcard : q.walk.support.toFinset.card ≤ 3 := by
    rw [List.toFinset_card_of_nodup q.simple.support_nodup, SimpleGraph.Walk.length_support]
    change q.length + 1 ≤ 3
    omega
  refine ⟨K, by omega, hKj, hsubset, ?_⟩
  change K.order + (H.branch i).card = H.order + q.walk.support.toFinset.card at horderK
  change H.order + (L.branch j).card = L.order + _ at horderH
  omega

/-- The first exchange in source Claim4.3. A long resolved path has
no internal common neighbour of an unresolved pair. -/
theorem IsMinimum.no_internal_common_long {L : Partial G ends bound} (hL : L.IsMinimum)
    (hbound : 2 ≤ bound) (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none)
    (p : GraphPath G) (hp : L.route j = some p) (hends : ends i false ≠ ends i true)
    (hcard : 4 ≤ (L.branch j).card) (u : V) (hu : u ∈ L.branch j)
    (hus : u ≠ ends j false) (hut : u ≠ ends j true) :
    ¬ (G.Adj (ends i false) u ∧ G.Adj (ends i true) u) := by
  rintro ⟨hsu, htu⟩
  obtain ⟨K, hres, _, _, horder⟩ := L.exists_resolution_swap hbound i j hij hi p hp hends u hu hus hut hsu htu
  have hminimal := hL.2 K hres
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
