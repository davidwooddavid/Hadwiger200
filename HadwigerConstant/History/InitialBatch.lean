import HadwigerConstant.History.Sequence

/-!
# The optional initial minimum system

The fixed initial tips and the literal minimum system in their
complement give the paper's complete initial footprint. Length-zero
paths are retained in the saved system and are omitted from the
shortened contraction family, exactly as required in9.1.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ}

structure InitialBatch (G : SimpleGraph V) {a : ℕ} (S : FootprintState V a) where
  fixed : Finset V
  fixed_subset : fixed ⊆ S.tips
  starts : Set V
  system : PathSystem (G.induce (fixed : Set V)ᶜ)
    {v : ↥((fixed : Set V)ᶜ) | v.val ∈ starts}
    (liftFinset (fixed : Set V)ᶜ (S.tips \ fixed) : Set ↥((fixed : Set V)ᶜ))
    (S.tips \ fixed).card
  minimum : system.IsMinimum
  footprint_eq : S.footprint = fixed ∪ MinCost.systemVertices (liftSystem G (fixed : Set V)ᶜ system)

namespace InitialBatch
variable {S : FootprintState V a} (B : InitialBatch G S)

noncomputable def globalSystem := liftSystem G (B.fixed : Set V)ᶜ B.system

abbrev Index := {i : Fin (S.tips \ B.fixed).card // 0 < (B.globalSystem.path i).length}

noncomputable def tail (i : B.Index) := afterStart (B.globalSystem.path i.val)

theorem path_count : (S.tips \ B.fixed).card ≤ a :=
  (Finset.card_le_card Finset.sdiff_subset).trans_eq S.tips_card

theorem tail_count : Fintype.card B.Index ≤ a := by
  exact (Fintype.card_subtype_le _).trans (by simpa only [Fintype.card_fin] using B.path_count)

theorem inside_footprint (i : Fin (S.tips \ B.fixed).card) :
    (B.globalSystem.path i).vertices ⊆ (S.footprint : Set V) := by
  intro v hv
  rw [B.footprint_eq]
  exact Finset.mem_union_right _ ((MinCost.mem_systemVertices _ v).mpr ⟨i, hv⟩)

theorem tail_disjoint : Pairwise (fun i j : B.Index => Disjoint (B.tail i).vertices (B.tail j).vertices) := by
  intro i j hij
  exact (B.globalSystem.disjoint (fun he => hij (Subtype.ext he))).mono
    (afterStart_subset _ i.property) (afterStart_subset _ j.property)

theorem density (U : Set V) (hU : U ⊆ B.globalSystem.vertices) :
    (edgeCount (G.induce U) : ℝ) ≤ (3 * (a : ℝ) / 2) * Fintype.card U := by
  by_cases hq : (S.tips \ B.fixed).card = 0
  · have hEmpty : U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨i, _⟩ := hU hv
      exact Fin.elim0 (i.cast hq)
    rw [hEmpty]
    have hbot : G.induce (∅ : Set V) = ⊥ := by
      ext x y
      exact isEmptyElim x
    simp [hbot, Graph.edgeCount]
  · have hqpos : 1 ≤ (S.tips \ B.fixed).card := by omega
    have hb := minimum_lifted_density G (B.fixed : Set V)ᶜ B.system B.minimum hqpos U hU
    have hqR : ((S.tips \ B.fixed).card : ℝ) ≤ a := by exact_mod_cast B.path_count
    have hn : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
    nlinarith

theorem exterior_neighbours (v : V) (hvF : v ∉ S.footprint)
    (i : Fin (S.tips \ B.fixed).card) : ((B.globalSystem.path i).neighborsOn v).card ≤ 3 := by
  have hvA : v ∈ (B.fixed : Set V)ᶜ := by
    intro hfixed
    exact hvF (S.tips_subset (B.fixed_subset hfixed))
  have hvP : v ∉ B.globalSystem.vertices := by
    intro h
    obtain ⟨j, hj⟩ := h
    exact hvF (B.inside_footprint j hj)
  exact minimum_lifted_neighbors G _ B.system B.minimum v hvA hvP i

assert_no_sorry path_count
assert_no_sorry tail_count
assert_no_sorry inside_footprint
assert_no_sorry tail_disjoint
assert_no_sorry density
assert_no_sorry exterior_neighbours
#print axioms density
end InitialBatch
end HadwigerConstant.History
