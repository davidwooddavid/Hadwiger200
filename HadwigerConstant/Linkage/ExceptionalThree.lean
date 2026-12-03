import HadwigerConstant.Linkage.PartialDouble

/-! # The exceptional three-vertex paths in TW Claim4.3 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

noncomputable def exceptionalThree (L : Partial G ends bound) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => (L.branch j).card = 3 ∧
    ∀ u ∈ L.branch j, G.Adj (ends i false) u ∧ G.Adj (ends i true) u)

lemma mem_exceptionalThree (L : Partial G ends bound) (i j : Fin k) :
    j ∈ L.exceptionalThree i ↔ (L.branch j).card = 3 ∧
      ∀ u ∈ L.branch j, G.Adj (ends i false) u ∧ G.Adj (ends i true) u := by
  simp only [exceptionalThree, Finset.mem_filter, Finset.mem_univ, true_and]

lemma exceptionalThree_resolved (L : Partial G ends bound) (i j : Fin k)
    (hj : j ∈ L.exceptionalThree i) : ∃ p, L.route j = some p := by
  cases hp : L.route j with
  | none =>
    have hc := ((L.mem_exceptionalThree i j).mp hj).1
    have hle : (L.branch j).card ≤ 2 := by
      simp only [branch, hp, routeSupport]
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  | some p => exact ⟨p, rfl⟩

lemma not_exceptionalThree_self (L : Partial G ends bound) (i : Fin k) (hi : L.route i = none) :
    i ∉ L.exceptionalThree i := by
  intro h
  obtain ⟨p, hp⟩ := L.exceptionalThree_resolved i i h
  rw [hi] at hp
  cases hp

/-- The exceptional path contributes at most two neighbours of each
exterior vertex. The proof performs the literal two-pair augmentation. -/
theorem IsMinimum.exceptional_neighbors_le_two (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (i : Fin k) (hi : L.route i = none) (j : Fin k) (hj : j ∈ L.exceptionalThree i)
    (v : V) (hv : v ∉ L.vertices) : (G.neighborFinset v ∩ L.branch j).card ≤ 2 := by
  by_contra hcount
  have hcard := ((L.mem_exceptionalThree i j).mp hj).1
  have hfull : G.neighborFinset v ∩ L.branch j = L.branch j :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hadj (u : V) (hu : u ∈ L.branch j) : G.Adj v u :=
    (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (hfull.symm ▸ hu)).1
  have hpairle : ({ends j false, ends j true} : Finset V).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hpair : ({ends j false, ends j true} : Finset V).card < (L.branch j).card := by omega
  obtain ⟨u, hu, hunot⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair
  have hus : u ≠ ends j false := by intro h; exact hunot (by simp [h])
  have hut : u ≠ ends j true := by intro h; exact hunot (by simp [h])
  have hcommon := ((L.mem_exceptionalThree i j).mp hj).2 u hu
  obtain ⟨p, hp⟩ := L.exceptionalThree_resolved i j hj
  have hij : i ≠ j := fun h => L.not_exceptionalThree_self i hi (h.symm ▸ hj)
  have hends : ends i false ≠ ends i true := by
    intro h
    have hb : false = true := congrArg Prod.snd (@hinj (i, false) (i, true) h)
    cases hb
  exact hL.no_two_pair_augmentation hbound i j hij hi p hp hends u hu hus hut hcommon.1 hcommon.2 v hv
    (hadj _ (L.endpoint_mem_branch j false)) (hadj _ (L.endpoint_mem_branch j true))

end HadwigerConstant.Linkage.ThomasWollan.Partial
