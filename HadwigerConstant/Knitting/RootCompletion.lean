import HadwigerConstant.Knitting.Minimality
import HadwigerConstant.Graph.RootAugmentation

/-!
# Completing edges between different terminal parts

At the start of the minimal massed counterexample argument in Section4,
adding edges between distinct parts cannot help realise the fixed partition.
All newly added edges have both ends in the root set, so the mass conditions
and non-root incident count are preserved.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

/-- Add precisely all cross-part root adjacencies from the fixed failed partition. -/
def crossPartCompletion (G : SimpleGraph V) (P : Finpartition S) : SimpleGraph V where
  Adj v w := G.Adj v w ∨ ∃ p q : P.parts, p ≠ q ∧ v ∈ p.val ∧ w ∈ q.val
  symm := ⟨by
    intro v w h
    rcases h with h | ⟨p, q, hpq, hv, hw⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨q, p, hpq.symm, hw, hv⟩⟩
  loopless := ⟨by
    intro v h
    rcases h with h | ⟨p, q, hpq, hv, hw⟩
    · exact G.loopless.irrefl v h
    · exact Finset.disjoint_left.mp
        (P.disjoint p.property q.property (fun h => hpq (Subtype.ext h))) hv hw⟩

lemma le_crossPartCompletion (P : Finpartition S) : G ≤ crossPartCompletion G P :=
  fun _ _ h => Or.inl h

lemma crossPartCompletion_root_addition (P : Finpartition S) (v w : V)
    (h : (crossPartCompletion G P).Adj v w) : G.Adj v w ∨ v ∈ S ∧ w ∈ S := by
  rcases h with h | ⟨p, q, _, hv, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨P.subset p.property hv, P.subset q.property hw⟩

/-- Every realising branch contains exactly its own roots, as far as the
terminal partition is concerned. This excludes every new cross-part edge. -/
lemma branch_contains_no_cross_part (P : Finpartition S)
    (R : TerminalRealisation (crossPartCompletion G P) (fun p : P.parts => p.val))
    (i p q : P.parts) (hpq : p ≠ q) {v w : V}
    (hv : v ∈ R.model.branch i) (hw : w ∈ R.model.branch i)
    (hvp : v ∈ p.val) (hwq : w ∈ q.val) : False := by
  have hip : i = p := by
    by_contra hip
    exact Set.disjoint_left.mp (R.model.disjoint hip) hv (R.contains p hvp)
  have hiq : i = q := by
    by_contra hiq
    exact Set.disjoint_left.mp (R.model.disjoint hiq) hw (R.contains q hwq)
  exact hpq (hip.symm.trans hiq)

/-- Deleting the added cross-part edges leaves every branch of a realisation connected. -/
theorem realises_of_crossPartCompletion (P : Finpartition S)
    (h : Realises (crossPartCompletion G P) P) : Realises G P := by
  obtain ⟨R⟩ := h
  refine ⟨
    { model :=
        { branch := R.model.branch
          connected := ?_
          disjoint := R.model.disjoint
          adjacent := by intro i j h; exact h.elim }
      contains := R.contains }⟩
  intro i
  have heq : G.induce (R.model.branch i) =
      (crossPartCompletion G P).induce (R.model.branch i) := by
    ext v w
    constructor
    · exact fun h => Or.inl h
    · intro h
      rcases h with h | ⟨p, q, hpq, hvp, hwq⟩
      · exact h
      · exact (branch_contains_no_cross_part P R i p q hpq v.property w.property hvp hwq).elim
  rw [heq]
  exact R.model.connected i

/-- The fixed failure of realisation persists after the cross-part completion. -/
lemma not_realises_crossPartCompletion (P : Finpartition S) (h : ¬ Realises G P) :
    ¬ Realises (crossPartCompletion G P) P := fun hnew => h (realises_of_crossPartCompletion P hnew)

/-- Root-only completion preserves the massed property, including the strict first condition. -/
lemma massed_crossPartCompletion [Fintype V] (P : Finpartition S) {mass : ℝ} (h : Massed G S mass) :
    Massed (crossPartCompletion G P) S mass :=
  h.root_addition (le_crossPartCompletion P) (crossPartCompletion_root_addition P)

/-- The second minimisation criterion is unchanged by the completion. -/
lemma rho_crossPartCompletion [Fintype V] (P : Finpartition S) :
    rho G Sᶜ = rho (crossPartCompletion G P) Sᶜ :=
  rho_eq_of_root_addition S Sᶜ
    (Finset.disjoint_left.mpr (fun _ hv hvr => (Finset.mem_compl.mp hv) hvr))
    (le_crossPartCompletion P) (crossPartCompletion_root_addition P)

/-- Any missing cross-part adjacency strictly increases the root-edge count. -/
lemma root_edge_count_lt_completion [Fintype V] (P : Finpartition S) (p q : P.parts) (hpq : p ≠ q)
    {v w : V} (hv : v ∈ p.val) (hw : w ∈ q.val) (hvw : ¬ G.Adj v w) :
    edgeCount (G.induce (S : Set V)) < edgeCount ((crossPartCompletion G P).induce (S : Set V)) := by
  rw [← insideEdges_card G S, ← insideEdges_card (crossPartCompletion G P) S]
  have hsub : insideEdges G S ⊆ insideEdges (crossPartCompletion G P) S := by
    intro e he
    change e ∈ G.edgeFinset ∩ S.sym2 at he
    change e ∈ (crossPartCompletion G P).edgeFinset ∩ S.sym2
    obtain ⟨heG, heS⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr
      ⟨SimpleGraph.edgeFinset_mono (le_crossPartCompletion P) heG, heS⟩
  have hnew : s(v, w) ∈ insideEdges (crossPartCompletion G P) S := by
    rw [mem_insideEdges_pair]
    exact ⟨Or.inr ⟨p, q, hpq, hv, hw⟩, P.subset p.property hv, P.subset q.property hw⟩
  have hold : s(v, w) ∉ insideEdges G S := by simp [hvw]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hold (heq.symm ▸ hnew)⟩

end HadwigerConstant.Knitting
