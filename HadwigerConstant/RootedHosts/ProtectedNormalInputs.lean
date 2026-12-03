import HadwigerConstant.RootedHosts.ProtectedEdgeNormalForm

/-! # The actual input normal form after the contraction reduction -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell : ℕ} {roots : Fin k → V}
namespace InputFamily
variable (C : InputFamily G roots ell)

def EdgeNormalForm : Prop := ∀ u v, G.Adj u v →
  ∃ i j : Fin ell, i ≠ j ∧ u ∈ C.set i ∧ v ∈ C.set j

lemma index_eq_of_mem {i j : Fin ell} {v : V} (hi : v ∈ C.set i) (hj : v ∈ C.set j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (C.disjoint hij) hi hj

lemma no_internal_edge (hEdges : C.EdgeNormalForm) (i : Fin ell)
    {u v : V} (hu : u ∈ C.set i) (hv : v ∈ C.set i) : ¬ G.Adj u v := by
  intro huv
  obtain ⟨j, l, hjl, huj, hvl⟩ := hEdges u v huv
  exact hjl ((C.index_eq_of_mem huj hu).trans (C.index_eq_of_mem hv hvl))

lemma covers_vertices (hEdges : C.EdgeNormalForm) (hNoIso : ∀ v, ¬ ∀ w, ¬ G.Adj v w) :
    ∀ v, ∃ i, v ∈ C.set i := by
  intro v
  obtain ⟨w, hvw⟩ := not_forall.mp (hNoIso v)
  obtain ⟨i, _j, _hij, hvi, _hwj⟩ := hEdges v w (not_not.mp hvw)
  exact ⟨i, hvi⟩

private lemma internal_reachable_eq (hEdges : C.EdgeNormalForm) (i : Fin ell)
    (v w : (C.set i : Set V)) (hReach : (G.induce (C.set i : Set V)).Reachable v w) : v = w := by
  have hBot : G.induce (C.set i : Set V) = ⊥ := by
    ext x y
    exact iff_false_intro (C.no_internal_edge hEdges i x.property y.property)
  rw [hBot] at hReach
  exact SimpleGraph.reachable_bot.mp hReach

lemma root_or_singleton (hEdges : C.EdgeNormalForm) (i : Fin ell) (v : V) (hv : v ∈ C.set i) :
    v ∈ rootSet roots ∨ C.set i = {v} := by
  rcases C.components i with hc | hr
  · right
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hv, ?_⟩
    intro w hw
    exact congrArg Subtype.val (C.internal_reachable_eq hEdges i ⟨w, hw⟩ ⟨v, hv⟩ (hc.preconnected _ _))
  · left
    obtain ⟨r, hrR, hvr⟩ := hr ⟨v, hv⟩
    have he := congrArg Subtype.val (C.internal_reachable_eq hEdges i ⟨v, hv⟩ r hvr)
    change v = r.val at he
    rw [he]
    exact hrR

noncomputable def largeIndices : Finset (Fin ell) := Finset.univ.filter fun i => 2 ≤ (C.set i).card
noncomputable def largeVertices : Finset V := C.largeIndices.biUnion C.set

@[simp] lemma mem_largeIndices (i : Fin ell) : i ∈ C.largeIndices ↔ 2 ≤ (C.set i).card := by simp [largeIndices]

lemma large_subset_roots (hEdges : C.EdgeNormalForm) : C.largeVertices ⊆ rootSet roots := by
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
  rcases C.root_or_singleton hEdges i v hvi with hvR | he
  · exact hvR
  · have hlarge := (C.mem_largeIndices i).mp hi
    rw [he, Finset.card_singleton] at hlarge
    omega

lemma singleton_of_not_large (hEdges : C.EdgeNormalForm)
    (hCover : ∀ v, ∃ i, v ∈ C.set i) (v : V) (hv : v ∉ C.largeVertices) :
    ∃ i, C.set i = {v} := by
  obtain ⟨i, hi⟩ := hCover v
  have hsmall : ¬ 2 ≤ (C.set i).card := by
    intro h
    exact hv (Finset.mem_biUnion.mpr ⟨i, (C.mem_largeIndices i).mpr h, hi⟩)
  have hCard : (C.set i).card = 1 := by have hpos := Finset.card_pos.mpr (C.nonempty i); omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hCard
  have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hi)
  exact ⟨i, hw.trans (congrArg (fun z : V => ({z} : Finset V)) hvw.symm)⟩

lemma largeVertices_card : C.largeVertices.card = ∑ i ∈ C.largeIndices, (C.set i).card :=
  Finset.card_biUnion (fun i _ j _ hij => C.disjoint hij)

lemma twice_largeIndices_le : 2 * C.largeIndices.card ≤ C.largeVertices.card := by
  rw [C.largeVertices_card]
  calc
    _ = ∑ _i ∈ C.largeIndices, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => (C.mem_largeIndices i).mp hi)

assert_no_sorry index_eq_of_mem
assert_no_sorry no_internal_edge
assert_no_sorry covers_vertices
assert_no_sorry root_or_singleton
assert_no_sorry large_subset_roots
assert_no_sorry singleton_of_not_large
assert_no_sorry largeVertices_card
assert_no_sorry twice_largeIndices_le
#print axioms large_subset_roots
end InputFamily
end HadwigerConstant.RootedHosts
