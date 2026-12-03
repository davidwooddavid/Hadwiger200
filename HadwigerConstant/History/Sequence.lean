import HadwigerConstant.History.MixedCertificate
import Mathlib.Order.Fin.Basic

/-!
# An actual finite sequence of complete rounds

Only the actual round data and equality with the next state are stored.
Monotonicity and all chronological contact premises are derived. The
first and mixed path families have fixed finite index types after
reindexing, so they can be contracted without enlarging universes.
A possible final truncated round and the optional initial system are
adjoined separately.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}

structure Sequence (G : SimpleGraph V) (t a n : ℕ) where
  state : Fin (n + 1) → FootprintState V a
  first : ∀ i : Fin n, FirstBatch G t (state i.castSucc)
  mixed : ∀ i : Fin n, MixedBatch (first i)
  next : ∀ i : Fin n, state i.succ = (mixed i).nextState

namespace Sequence
variable (H : Sequence G t a n)

theorem state_monotone : Monotone (fun i => (H.state i).footprint) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [H.next i]
  exact (H.mixed i).old_footprint_retained

noncomputable def firstPath (i : Fin n × Fin a) : GraphPath G :=
  (H.first i.1).globalSystem.path (i.2.cast (H.state i.1.castSucc).ambient_tip_count.symm)

noncomputable def mixedPath (i : Fin n × Fin (2 * a)) : GraphPath G :=
  (H.mixed i.1).globalSystem.path (i.2.cast (MixedBatch.path_count (S := H.state i.1.castSucc)).symm)

theorem firstPath_length_pos (i : Fin n × Fin a) : 0 < (H.firstPath i).length :=
  (H.first i.1).length_pos _

theorem mixedPath_length_pos (i : Fin n × Fin (2 * a)) : 0 < (H.mixedPath i).length :=
  (H.mixed i.1).length_pos _

theorem firstPath_inside_next (i : Fin n × Fin a) :
    (H.firstPath i).vertices ⊆ ((H.state i.1.succ).footprint : Set V) := by
  intro v hv
  rw [H.next i.1]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
    ((MinCost.mem_systemVertices _ v).mpr ⟨_, hv⟩)))

theorem mixedPath_inside_next (i : Fin n × Fin (2 * a)) :
    (H.mixedPath i).vertices ⊆ ((H.state i.1.succ).footprint : Set V) := by
  intro v hv
  rw [H.next i.1]
  exact Finset.mem_union_right _ ((MinCost.mem_systemVertices _ v).mpr ⟨_, hv⟩)

theorem firstPath_same (i j : Fin n × Fin a) (hne : i ≠ j) (he : i.1 = j.1) :
    Disjoint (H.firstPath i).vertices (H.firstPath j).vertices := by
  rcases i with ⟨i, p⟩
  rcases j with ⟨j, q⟩
  dsimp at he
  subst j
  exact (H.first i).globalSystem.disjoint (fun h => hne (Prod.ext rfl (Fin.cast_injective _ h)))

theorem mixedPath_same (i j : Fin n × Fin (2 * a)) (hne : i ≠ j) (he : i.1 = j.1) :
    Disjoint (H.mixedPath i).vertices (H.mixedPath j).vertices := by
  rcases i with ⟨i, p⟩
  rcases j with ⟨j, q⟩
  dsimp at he
  subst j
  exact (H.mixed i).globalSystem.disjoint (fun h => hne (Prod.ext rfl (Fin.cast_injective _ h)))

theorem firstPath_contact (i j : Fin n × Fin a) (hij : i.1 < j.1)
    (v : V) (hvi : v ∈ (H.firstPath i).vertices) (hvj : v ∈ (H.firstPath j).vertices) :
    v = (H.firstPath j).start := by
  apply (H.first j.1).old_contact _ v hvj
  have htime : i.1.succ ≤ j.1.castSucc := by exact hij
  exact H.state_monotone htime (H.firstPath_inside_next i hvi)

theorem mixedPath_contact (i j : Fin n × Fin (2 * a)) (hij : i.1 < j.1)
    (v : V) (hvi : v ∈ (H.mixedPath i).vertices) (hvj : v ∈ (H.mixedPath j).vertices) :
    v = (H.mixedPath j).start := by
  apply (H.mixed j.1).mixed_old_contact _ v hvj
  have htime : i.1.succ ≤ j.1.castSucc := by exact hij
  exact H.state_monotone htime (H.mixedPath_inside_next i hvi)

noncomputable def firstTail (i : Fin n × Fin a) := afterStart (H.firstPath i)
noncomputable def mixedTail (i : Fin n × Fin (2 * a)) := afterStart (H.mixedPath i)

theorem firstTail_disjoint : Pairwise (fun i j => Disjoint (H.firstTail i).vertices (H.firstTail j).vertices) := by
  apply tails_pairwise_disjoint_of_times H.firstPath (fun i => i.1.val) H.firstPath_length_pos
  · intro i j hne he
    exact H.firstPath_same i j hne (Fin.ext he)
  · intro i j hij
    exact H.firstPath_contact i j hij

theorem mixedTail_disjoint : Pairwise (fun i j => Disjoint (H.mixedTail i).vertices (H.mixedTail j).vertices) := by
  apply tails_pairwise_disjoint_of_times H.mixedPath (fun i => i.1.val) H.mixedPath_length_pos
  · intro i j hne he
    exact H.mixedPath_same i j hne (Fin.ext he)
  · intro i j hij
    exact H.mixedPath_contact i j hij

theorem path_count : Fintype.card (Fin n × Fin a) + Fintype.card (Fin n × Fin (2 * a)) = 3 * n * a := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

assert_no_sorry state_monotone
assert_no_sorry firstPath_inside_next
assert_no_sorry mixedPath_inside_next
assert_no_sorry firstPath_same
assert_no_sorry mixedPath_same
assert_no_sorry firstPath_contact
assert_no_sorry mixedPath_contact
assert_no_sorry firstTail_disjoint
assert_no_sorry mixedTail_disjoint
assert_no_sorry path_count
#print axioms firstTail_disjoint
end Sequence
end HadwigerConstant.History
