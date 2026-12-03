import HadwigerConstant.History.TruncatedCounts

/-!
# The two retained portions of a truncated history

The old portion is a subset of the preceding complete history's retained
set. The new portion lies on the actual final minimum first system.
Its neighbours in the old portion are bounded at the preceding final
snapshot. Exact edge partition then preserves the coefficient7.506.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Truncated
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0))
  (ha : 1 ≤ a) (B : FirstBatch G t (H.state (Fin.last n)))

noncomputable def oldPart : Finset V := retained H I ha B ∩ (H.state (Fin.last n)).footprint
noncomputable def newPart : Finset V := retained H I ha B \ (H.state (Fin.last n)).footprint

theorem oldPart_subset : oldPart H I ha B ⊆ H.retained I ha := by
  intro v hv
  obtain ⟨hvR, hvF⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_sdiff.mpr ⟨hvF, fun h => (Finset.mem_sdiff.mp hvR).2 (old_excluded_subset H I ha B h)⟩

theorem retained_not_seed (v : V) (hv : v ∈ retained H I ha B) : v ∉ seed H I ha B :=
  fun h => (Finset.mem_sdiff.mp hv).2 (seed_subset_excluded H I ha B h)

theorem newPart_in_system : (newPart H I ha B : Set V) ⊆ B.globalSystem.vertices := by
  intro v hv
  obtain ⟨hvR, hvOld⟩ := Finset.mem_sdiff.mp hv
  have hvF := (Finset.mem_sdiff.mp hvR).1
  rcases Finset.mem_union.mp hvF with hOld | hK
  · exact (hvOld hOld).elim
  · rcases Finset.mem_union.mp hK with hJ | hP
    · exact (retained_not_seed H I ha B v hvR (Finset.mem_union_left _ (Finset.mem_union_right _ hJ))).elim
    · exact (MinCost.mem_systemVertices _ v).mp hP

theorem newPart_covered (v : V) (hv : v ∈ newPart H I ha B) :
    ∃ i : Fin a, v ∈ (lastTail H B i).vertices := by
  obtain ⟨j, hj⟩ := newPart_in_system H I ha B hv
  let i : Fin a := j.cast (H.state (Fin.last n)).ambient_tip_count
  have hepath : lastPath H B i = B.globalSystem.path j := rfl
  have hne : v ≠ (B.globalSystem.path j).start := by
    intro he
    have hvR := (Finset.mem_sdiff.mp hv).1
    apply retained_not_seed H I ha B v hvR
    rw [he]
    exact Finset.mem_union_right _ (Sequence.system_start_in_ends B.globalSystem j)
  refine ⟨i, ?_⟩
  change v ∈ (afterStart (lastPath H B i)).vertices
  rw [hepath, afterStart_vertices _ (B.length_pos j)]
  exact ⟨hj, hne⟩

theorem old_neighbours_of_new (v : V) (hv : v ∈ newPart H I ha B) :
    (((oldPart H I ha B).filter (G.Adj v)).card : ℝ) ≤ (3003 / 500 : ℝ) * t := by
  have hvR := (Finset.mem_sdiff.mp hv).1
  have hvF := (Finset.mem_sdiff.mp hv).2
  have hvX : v ∉ H.excluded I ha := fun h => (Finset.mem_sdiff.mp hvR).2 (old_excluded_subset H I ha B h)
  have hb := H.snapshot_neighbours I ha (2 * n) v (by rwa [H.timeline_final]) hvX
  have hsub : (oldPart H I ha B).filter (G.Adj v) ⊆
      (H.retained I ha).filter (fun w => w ∈ H.timeline (2 * n) ∧ G.Adj v w) := by
    intro w hw
    obtain ⟨hwP, hwAdj⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨oldPart_subset H I ha B hwP,
      by rw [H.timeline_final]; exact (Finset.mem_inter.mp hwP).2, hwAdj⟩
  have hc : (((oldPart H I ha B).filter (G.Adj v)).card : ℝ) ≤
      ((H.retained I ha).filter (fun w => w ∈ H.timeline (2 * n) ∧ G.Adj v w)).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact (hc.trans_lt hb).le

theorem retained_density (hat : a ≤ t) : ∀ Q ⊆ retained H I ha B,
    (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (3753 / 500 : ℝ) * t * Q.card := by
  intro Q hQ
  let A := Q ∩ (H.state (Fin.last n)).footprint
  let D := Q \ (H.state (Fin.last n)).footprint
  have hA : A ⊆ oldPart H I ha B := by
    intro v hv
    obtain ⟨hvQ, hvF⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hQ hvQ, hvF⟩
  have hD : D ⊆ newPart H I ha B := by
    intro v hv
    obtain ⟨hvQ, hvF⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hQ hvQ, hvF⟩
  have hAD : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvD
    exact (Finset.mem_sdiff.mp hvD).2 (Finset.mem_inter.mp hvA).2
  have hcover : A ∪ D = Q := by
    ext v
    simp only [A, D, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hInsideA := H.retained_density I ha hat A (hA.trans (oldPart_subset H I ha B))
  have hInsideD := B.density ha (D : Set V) (fun v hv => newPart_in_system H I ha B (hD hv))
  have hInsideD' : (edgeCount (G.induce (D : Set V)) : ℝ) ≤ (3 * (a : ℝ) / 2) * D.card := by
    simpa only [edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_coe_finset] using hInsideD
  have hCross : (crossEdges G D A : ℝ) ≤ (3003 / 500 : ℝ) * t * D.card := by
    rw [crossEdges_eq_sum G D A hAD.symm]
    push_cast
    have hs := Finset.sum_le_sum (fun v (hv : v ∈ D) => show
        ((A.filter (G.Adj v)).card : ℝ) ≤ (3003 / 500 : ℝ) * t from by
      have hc : ((A.filter (G.Adj v)).card : ℝ) ≤ ((oldPart H I ha B).filter (G.Adj v)).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (G.Adj v) hA)
      exact hc.trans (old_neighbours_of_new H I ha B v (hD hv)))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hs
  have hEdges : (edgeCount (G.induce (Q : Set V)) : ℝ) =
      edgeCount (G.induce (A : Set V)) + edgeCount (G.induce (D : Set V)) + crossEdges G D A := by
    rw [← hcover, edgeCount_union G A D hAD, crossEdges_comm G A D]
    push_cast
    rfl
  have hcard : (A.card : ℝ) + D.card = Q.card := by
    exact_mod_cast (Finset.card_union_of_disjoint hAD |>.symm.trans (congrArg Finset.card hcover))
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hDupper : (3 * (a : ℝ) / 2) * D.card ≤ (3 / 2 : ℝ) * t * D.card :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [← hcard]
  linarith

assert_no_sorry oldPart_subset
assert_no_sorry retained_not_seed
assert_no_sorry newPart_in_system
assert_no_sorry newPart_covered
assert_no_sorry old_neighbours_of_new
assert_no_sorry retained_density
#print axioms retained_density
end Truncated
end HadwigerConstant.History
