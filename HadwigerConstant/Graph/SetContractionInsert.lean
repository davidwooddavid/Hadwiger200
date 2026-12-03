import HadwigerConstant.Graph.SetContractionSingleton
import HadwigerConstant.Graph.ContractionCounts

/-!
# Adding one vertex to a contracted set

Contracting A and then the edge from its contracted marker to z gives
the same actual graph as contracting A union {z}. The explicit graph
isomorphism therefore proves the exact contraction-loss increment: one
for the edge itself and one for every actual common neighbour.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def contractInsertEquiv (A : Finset V) (z : {x : V // x ∉ A}) :
    Option {x : V // x ∉ insert z.val A} ≃ {q : Option {x : V // x ∉ A} // q ≠ some z} where
  toFun q := match q with
    | none => ⟨none, by simp⟩
    | some w => ⟨some ⟨w.val, fun h => w.property (Finset.mem_insert_of_mem h)⟩, by
        intro h
        have hwz : w.val = z.val := congrArg Subtype.val (Option.some.inj h)
        exact w.property (Finset.mem_insert.mpr (Or.inl hwz))⟩
  invFun q := by
    rcases q with ⟨q, hq⟩
    cases q with
    | none => exact none
    | some w =>
      exact some ⟨w.val, by
        intro h
        rcases Finset.mem_insert.mp h with hwz | hwA
        · exact hq (congrArg Option.some (Subtype.ext hwz))
        · exact w.property hwA⟩
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with ⟨q, hq⟩; cases q <;> rfl

noncomputable def contractInsertIso (G : SimpleGraph V) (A : Finset V) (z : {x : V // x ∉ A}) :
    contractSet G (insert z.val A) ≃g contractEdge (contractSet G A) none (some z) where
  toEquiv := contractInsertEquiv A z
  map_rel_iff' := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => simp [contractEdge, contractSet, contractInsertEquiv]
      | some w =>
        simp [contractEdge, contractSet, contractInsertEquiv, or_comm]
    | some v =>
      cases y with
      | none =>
        simp [contractEdge, contractSet, contractInsertEquiv, or_comm]
      | some w =>
        have hvmap : ((contractInsertEquiv A z) (some v)).val =
            some ⟨v.val, fun h => v.property (Finset.mem_insert_of_mem h)⟩ := rfl
        have hwmap : ((contractInsertEquiv A z) (some w)).val =
            some ⟨w.val, fun h => w.property (Finset.mem_insert_of_mem h)⟩ := rfl
        simp only [contractEdge, hvmap, hwmap, contractSet, Option.some_ne_none,
          false_and, or_false]
        constructor
        · exact And.right
        · intro h
          refine ⟨?_, h⟩
          intro heq
          have hvw := (contractInsertEquiv A z).injective heq
          exact h.ne (congrArg Subtype.val (Option.some.inj hvw))

variable [Fintype V]

/-- The two actual contracted graph edge counts agree. -/
lemma edgeCount_contractInsert (A : Finset V) (z : {x : V // x ∉ A}) :
    edgeCount (contractSet G (insert z.val A)) =
      edgeCount (contractEdge (contractSet G A) none (some z)) :=
  edgeCount_iso (contractInsertIso G A z)

/-- The literal additive contraction-loss identity, with exact common-neighbour count. -/
theorem setContractionLoss_insert (A : Finset V) (z : {x : V // x ∉ A})
    (haz : (contractSet G A).Adj none (some z)) :
    setContractionLoss G (insert z.val A) = setContractionLoss G A + 1 +
      (commonNeighbours (contractSet G A) none (some z)).card := by
  have hcount := edgeCount_contractEdge (G := contractSet G A) haz
  have hreal : (edgeCount (contractSet G A) : ℝ) =
      (edgeCount (contractEdge (contractSet G A) none (some z)) : ℝ) + 1 +
        (commonNeighbours (contractSet G A) none (some z)).card := by exact_mod_cast hcount
  unfold setContractionLoss
  rw [edgeCount_contractInsert]
  linarith

end HadwigerConstant.Graph
