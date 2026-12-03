import HadwigerConstant.Graph.IsoInvariants

/-! # Order and properness of actual finite minor models -/

set_option autoImplicit false
namespace HadwigerConstant.Graph.MinorModel
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def representative (M : MinorModel G H) (i : W) : V :=
  ((M.connected i).nonempty.some).val
lemma representative_mem (M : MinorModel G H) (i : W) : M.representative i ∈ M.branch i :=
  ((M.connected i).nonempty.some).property
lemma representative_injective (M : MinorModel G H) : Function.Injective M.representative := by
  intro i j he
  by_contra hij
  exact Set.disjoint_left.mp (M.disjoint hij) (M.representative_mem i) (he ▸ M.representative_mem j)

lemma card_le (M : MinorModel G H) : Fintype.card W ≤ Fintype.card V :=
  Fintype.card_le_of_injective M.representative M.representative_injective

lemma representative_surjective (M : MinorModel G H) (hCard : Fintype.card W = Fintype.card V) :
    Function.Surjective M.representative := by
  by_contra hn
  have hlt := Fintype.card_lt_of_injective_not_surjective _ M.representative_injective hn
  omega

lemma branch_singleton_of_equal_order (M : MinorModel G H)
    (hCard : Fintype.card W = Fintype.card V) (i : W) : M.branch i = {M.representative i} := by
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨j, hj⟩ := M.representative_surjective hCard v
    have he : j = i := by
      by_contra hji
      exact Set.disjoint_left.mp (M.disjoint hji) (M.representative_mem j) (hj ▸ hv)
    subst j
    exact Set.mem_singleton_iff.mpr hj.symm
  · exact Set.singleton_subset_iff.mpr (M.representative_mem i)

noncomputable def equalOrderEquiv (M : MinorModel G H) (hCard : Fintype.card W = Fintype.card V) : W ≃ V :=
  Equiv.ofBijective M.representative ⟨M.representative_injective, M.representative_surjective hCard⟩

lemma le_comap_equal_order (M : MinorModel G H) (hCard : Fintype.card W = Fintype.card V) :
    H ≤ G.comap (M.equalOrderEquiv hCard) := by
  intro i j hij
  obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent i j hij
  rw [M.branch_singleton_of_equal_order hCard i] at hx
  rw [M.branch_singleton_of_equal_order hCard j] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  change G.Adj (M.representative i) (M.representative j)
  rw [← hx', ← hy']
  exact hxy

lemma edgeCount_le_of_equal_order (M : MinorModel G H) (hCard : Fintype.card W = Fintype.card V) :
    edgeCount H ≤ edgeCount G := by
  have hle := M.le_comap_equal_order hCard
  have hCount : edgeCount H ≤ edgeCount (G.comap (M.equalOrderEquiv hCard)) :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
  rw [edgeCount_iso (SimpleGraph.Iso.comap (M.equalOrderEquiv hCard) G)] at hCount
  exact hCount

lemma iso_of_equal_sizes (M : MinorModel G H) (hCard : Fintype.card W = Fintype.card V)
    (hEdge : edgeCount H = edgeCount G) : Nonempty (H ≃g G) := by
  let e := M.equalOrderEquiv hCard
  have hle := M.le_comap_equal_order hCard
  have hEdge' : edgeCount (G.comap e) = edgeCount G := edgeCount_iso (SimpleGraph.Iso.comap e G)
  have hEq : H = G.comap e := by
    apply SimpleGraph.edgeFinset_inj.mp
    exact Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (by
      change edgeCount (G.comap e) ≤ edgeCount H
      omega)
  rw [hEq]
  exact ⟨SimpleGraph.Iso.comap e G⟩

/-- Every non-isomorphic finite minor strictly decreases order, or keeps
order and strictly decreases edges. This proves the proper-minor bridge. -/
lemma proper_size_decrease (M : MinorModel G H) (hNoIso : ¬ Nonempty (H ≃g G)) :
    Fintype.card W < Fintype.card V ∨
      (Fintype.card W = Fintype.card V ∧ edgeCount H < edgeCount G) := by
  have hOrder := M.card_le
  by_cases he : Fintype.card W = Fintype.card V
  · right
    refine ⟨he, ?_⟩
    have hEdges := M.edgeCount_le_of_equal_order he
    by_contra hn
    exact hNoIso (M.iso_of_equal_sizes he (by omega))
  · left; omega

assert_no_sorry card_le
assert_no_sorry iso_of_equal_sizes
assert_no_sorry proper_size_decrease
#print axioms proper_size_decrease
end HadwigerConstant.Graph.MinorModel
