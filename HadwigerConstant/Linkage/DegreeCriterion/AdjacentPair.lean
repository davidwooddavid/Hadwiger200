import HadwigerConstant.Linkage.ShortPaths
import HadwigerConstant.Knitting.InducedPaths

/-! # Restoring an actual adjacent prescribed pair in the KKY induction -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph Paths
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V}

noncomputable def remainingEnds (ends : I → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends)) (j : I) :
    {i : I // i ≠ j} → Bool → {x : V // x ≠ ends j false ∧ x ≠ ends j true} := by
  intro i b
  refine ⟨ends i.val b, ?_, ?_⟩
  · intro he
    exact i.property (congrArg Prod.fst (@hinj (i.val, b) (j, false) he))
  · intro he
    exact i.property (congrArg Prod.fst (@hinj (i.val, b) (j, true) he))

lemma remainingEnds_injective (ends : I → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends)) (j : I) :
    Function.Injective (Function.uncurry (remainingEnds ends hinj j)) := by
  rintro ⟨i, b⟩ ⟨l, c⟩ he
  have hv : ends i.val b = ends l.val c := congrArg Subtype.val he
  have hpair := @hinj (i.val, b) (l.val, c) hv
  have hil : i.val = l.val := congrArg (fun x : I × Bool => x.1) hpair
  have hbc : b = c := congrArg (fun x : I × Bool => x.2) hpair
  exact Prod.ext (Subtype.ext hil) hbc

/-- Lift every remaining actual path and insert the actual deleted edge.
The two deleted vertices occur only in their own prescribed path. -/
theorem extend_adjacent_pair (ends : I → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends)) (j : I)
    (hadj : G.Adj (ends j false) (ends j true))
    (Q : Graph.Linkage (G.induce {x | x ≠ ends j false ∧ x ≠ ends j true})
      (remainingEnds ends hinj j)) : Nonempty (Graph.Linkage G ends) := by
  obtain ⟨p, hps, hpt, hplen, hpfoot⟩ := ThomasWollan.one_edge_path hadj
  let path : I → GraphPath G := fun i => if hi : i = j then p else
    Knitting.liftInducedPath (Q.path ⟨i, hi⟩)
  have haway (i : {i : I // i ≠ j}) (x : V)
      (hx : x ∈ (Knitting.liftInducedPath (Q.path i)).vertices) :
      x ≠ ends j false ∧ x ≠ ends j true := by
    rw [Knitting.liftInducedPath_vertices] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.property
  refine ⟨⟨path, ?_, ?_, ?_⟩⟩
  · intro i
    by_cases hi : i = j
    · subst i
      simpa only [path, dif_pos rfl] using hps
    · simp only [path, dif_neg hi, Knitting.liftInducedPath_start, Q.start_eq]
      rfl
  · intro i
    by_cases hi : i = j
    · subst i
      simpa only [path, dif_pos rfl] using hpt
    · simp only [path, dif_neg hi, Knitting.liftInducedPath_finish, Q.finish_eq]
      rfl
  · intro i l hil
    by_cases hi : i = j
    · subst i
      have hl : l ≠ j := fun h => hil h.symm
      simp only [path, dif_pos rfl, dif_neg hl]
      apply Set.disjoint_left.mpr
      intro x hxp hxQ
      exact (hpfoot x hxp).elim (haway ⟨l, hl⟩ x hxQ).1 (haway ⟨l, hl⟩ x hxQ).2
    · by_cases hl : l = j
      · subst l
        simp only [path, dif_pos rfl, dif_neg hi]
        apply Set.disjoint_left.mpr
        intro x hxQ hxp
        exact (hpfoot x hxp).elim (haway ⟨i, hi⟩ x hxQ).1 (haway ⟨i, hi⟩ x hxQ).2
      · simp only [path, dif_neg hi, dif_neg hl]
        apply Set.disjoint_left.mpr
        intro x hxi hxl
        rw [Knitting.liftInducedPath_vertices] at hxi hxl
        obtain ⟨y, hy, hyx⟩ := hxi
        obtain ⟨z, hz, hzx⟩ := hxl
        have hyz : y = z := Subtype.ext (hyx.trans hzx.symm)
        exact Set.disjoint_left.mp (Q.disjoint (fun h => hil (congrArg Subtype.val h))) hy (hyz.symm ▸ hz)

/-- The graph-theoretic adjacent-pair reduction used by the degree
criterion induction, with the exact remaining pair count. -/
theorem linkage_of_adjacent_pair [Fintype V] {k : ℕ}
    (ends : Fin (k + 1) → Bool → V) (hinj : Function.Injective (Function.uncurry ends))
    (j : Fin (k + 1)) (hadj : G.Adj (ends j false) (ends j true))
    (hlinked : Graph.Linked (G.induce {x | x ≠ ends j false ∧ x ≠ ends j true}) k) :
    Nonempty (Graph.Linkage G ends) := by
  have hc : Fintype.card {i : Fin (k + 1) // i ≠ j} = k := by
    rw [Fintype.card_subtype_compl (fun i : Fin (k + 1) => i = j), Fintype.card_subtype_eq,
      Fintype.card_fin, Nat.add_sub_cancel]
  obtain ⟨Q⟩ := hlinked.linkage_of_card_eq hc (remainingEnds ends hinj j) (remainingEnds_injective ends hinj j)
  exact extend_adjacent_pair ends hinj j hadj Q

end HadwigerConstant.Linkage.DegreeCriterion
