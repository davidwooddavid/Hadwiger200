import HadwigerConstant.Linkage.PartialSwap

/-! # The actual two-pair augmentation in TW Claim4.3 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- Reroute the old resolved pair through the exterior vertex while its
internal vertex resolves the old unresolved pair. This increases the
number of resolved pairs, exactly as in the source's exceptional3-path exchange. -/
theorem IsMinimum.no_two_pair_augmentation (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none)
    (p : GraphPath G) (hp : L.route j = some p) (hends : ends i false ≠ ends i true)
    (u : V) (hu : u ∈ L.branch j) (hus : u ≠ ends j false) (hut : u ≠ ends j true)
    (hsu : G.Adj (ends i false) u) (htu : G.Adj (ends i true) u)
    (v : V) (hv : v ∉ L.vertices)
    (hvs : G.Adj v (ends j false)) (hvt : G.Adj v (ends j true)) : False := by
  obtain ⟨K, hresK, hKj, hsubK, _⟩ := L.exists_resolution_swap hbound i j hij hi p hp hends u hu hus hut hsu htu
  have hvK : v ∉ K.vertices := fun h => hv (hsubK h)
  obtain ⟨q, hqs, hqt, hqlen, hwithin⟩ := two_edge_path hvs.symm hvt
  have hqsub : q.walk.support.toFinset ⊆ insert v (K.branch j) := by
    intro x hx
    rcases hwithin x (List.mem_toFinset.mp hx) with h | h | h
    · exact Finset.mem_insert_of_mem (h ▸ K.endpoint_mem_branch j false)
    · exact Finset.mem_insert_of_mem (h ▸ K.endpoint_mem_branch j true)
    · exact Finset.mem_insert.mpr (Or.inl h)
  let J := K.replace j v hvK q hqs hqt (hqlen.trans hbound) hqsub
  have hresJ : J.resolvedCount = K.resolvedCount + 1 := K.replace_resolvedCount_succ j hKj v hvK q _ _ _ _
  have hmax := hL.1 J
  omega

/-- An unresolved pair is nonadjacent whenever an exterior vertex is
available. Otherwise its actual edge would itself resolve the pair. -/
lemma IsMinimum.unresolved_nonadjacent (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (i : Fin k) (hi : L.route i = none) (v : V) (hv : v ∉ L.vertices) :
    ¬ G.Adj (ends i false) (ends i true) := by
  intro hadj
  obtain ⟨q, hs, ht, hl, hwithin⟩ := one_edge_path hadj
  apply hL.no_new_connector i hi v hv q hs ht (hl.trans hbound)
  intro x hx
  rcases hwithin x (List.mem_toFinset.mp hx) with h | h
  · exact Finset.mem_insert_of_mem (h ▸ L.endpoint_mem_branch i false)
  · exact Finset.mem_insert_of_mem (h ▸ L.endpoint_mem_branch i true)

end HadwigerConstant.Linkage.ThomasWollan.Partial
