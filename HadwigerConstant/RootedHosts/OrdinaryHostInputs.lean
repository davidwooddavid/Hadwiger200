import HadwigerConstant.RootedHosts.ProtectedSpares

/-! # The actual branch-set inputs for the rooted ordinary-host construction -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k n : ℕ} {roots : Fin k → V} {Q : SimpleGraph (Fin n)}

noncomputable def modelInputs (M : MinorModel G Q) (roots : Fin k → V) : InputFamily G roots n where
  set i := (M.branch i).toFinset
  nonempty i := by
    obtain ⟨v⟩ := (M.connected i).nonempty
    exact ⟨v.val, Set.mem_toFinset.mpr v.property⟩
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    exact Set.disjoint_left.mp (M.disjoint hij) (Set.mem_toFinset.mp hvi) (Set.mem_toFinset.mp hvj)
  components i := Or.inl (by
    have he : ((M.branch i).toFinset : Set V) = M.branch i := by
      ext v
      exact Set.mem_toFinset
    rw [he]
    exact M.connected i)

/-- Connectivity rules out any avoided nonempty input in a rooted
separation of order below the root count. -/
lemma InputFamily.no_avoided_of_connected (C : InputFamily G roots n)
    (hG : VertexConnected G k) (hRoots : Function.Injective roots)
    (T : Separation G) (hRootLeft : rootSet roots ⊆ T.left) (hOrder : T.order < k)
    (i : Fin n) : ¬ Disjoint (C.set i) T.left := by
  intro hAvoid
  have hNotSubset : ¬ rootSet roots ⊆ T.separator := by
    intro h
    have hcard := Finset.card_le_card h
    rw [rootSet_card roots hRoots] at hcard
    exact not_lt_of_ge hcard hOrder
  obtain ⟨x, hxR, hxSep⟩ := Finset.not_subset.mp hNotSubset
  have hxLeft : x ∈ T.left := hRootLeft hxR
  have hxNotRight : x ∉ T.right := fun h => hxSep (Finset.mem_inter.mpr ⟨hxLeft, h⟩)
  obtain ⟨y, hy⟩ := C.nonempty i
  have hyNotLeft : y ∉ T.left := fun h => Finset.disjoint_left.mp hAvoid hy h
  have hyRight : y ∈ T.right := (T.mem_left_or_right y).resolve_left hyNotLeft
  have hNontrivial : T.Nontrivial :=
    ⟨⟨x, Finset.mem_sdiff.mpr ⟨hxLeft, hxNotRight⟩⟩,
      ⟨y, Finset.mem_sdiff.mpr ⟨hyRight, hyNotLeft⟩⟩⟩
  exact not_lt_of_ge (T.order_ge_of_vertexConnected hG hNontrivial) hOrder

lemma modelInputs_hypotheses (M : MinorModel G Q) (hG : VertexConnected G k)
    (hRoots : Function.Injective roots) :
    (modelInputs M roots).Hypotheses (n-Q.minDegree) := by
  let C := modelInputs M roots
  constructor
  · intro i
    have hSub : (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
        ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) ⊆ (Q.neighborFinset i)ᶜ := by
      intro j hj
      apply Finset.mem_compl.mpr
      intro hN
      obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent i j ((Q.mem_neighborFinset i j).mp hN)
      exact (Finset.mem_filter.mp hj).2.2.2 ⟨x, Set.mem_toFinset.mpr hx, y, Set.mem_toFinset.mpr hy, hxy⟩
    have hCard := Finset.card_le_card hSub
    have hd : Q.minDegree ≤ Q.degree i := Q.minDegree_le_degree i
    simp only [Finset.card_compl, Finset.card_univ, Fintype.card_fin, Q.card_neighborFinset_eq_degree] at hCard
    have hBound := hCard.trans (Nat.sub_le_sub_left hd n)
    convert hBound using 1
  · intro T hRootLeft hOrder
    have hEmpty : (Finset.univ.filter fun i => Disjoint (C.set i) T.left) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _hi
      exact C.no_avoided_of_connected hG hRoots T hRootLeft hOrder i
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _

assert_no_sorry modelInputs
assert_no_sorry InputFamily.no_avoided_of_connected
assert_no_sorry modelInputs_hypotheses
#print axioms modelInputs_hypotheses
end HadwigerConstant.RootedHosts
