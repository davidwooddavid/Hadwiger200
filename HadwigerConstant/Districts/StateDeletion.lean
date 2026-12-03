import HadwigerConstant.Districts.ContractionState
import HadwigerConstant.Graph.SetContractionSingleton

/-!
# Exact initial and deletion graphs of the weighted process

The canonical initial state is explicitly isomorphic to the original
graph. Deleting an original vertex is explicitly isomorphic to deleting
that named vertex from the current graph. Hence its literal edge loss
is exactly the current original vertex's degree.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.State

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

noncomputable def initialEquiv (G : SimpleGraph V) : (initial G).Vertex ≃ V where
  toFun x := by
    cases x with
    | inl A => exact (Finset.notMem_empty _ A.property).elim
    | inr v => exact v.val
  invFun v := Sum.inr ⟨v, Finset.mem_univ _⟩
  left_inv x := by cases x with
    | inl A => exact (Finset.notMem_empty _ A.property).elim
    | inr v => rfl
  right_inv v := rfl

noncomputable def initialIso (G : SimpleGraph V) : (initial G).graph ≃g G where
  toEquiv := initialEquiv G
  map_rel_iff' := by
    intro x y
    cases x with
    | inl A => exact (Finset.notMem_empty _ A.property).elim
    | inr v =>
      cases y with
      | inl A => exact (Finset.notMem_empty _ A.property).elim
      | inr w => exact ((initial G).original_adj v w).symm

lemma initial_edgeCount (G : SimpleGraph V) : edgeCount (initial G).graph = edgeCount G :=
  edgeCount_iso (initialIso G)

variable (S : State G)

noncomputable def deleteOriginalEquiv (v : S.originals) : (S.deleteOriginal v).Vertex ≃
    {x : S.Vertex // x ≠ Sum.inr v} where
  toFun x := by
    cases x with
    | inl A => exact ⟨Sum.inl A, by simp⟩
    | inr w =>
      exact ⟨Sum.inr ⟨w.val, (Finset.mem_erase.mp w.property).2⟩, by
        intro h
        have hwv : w.val = v.val := congrArg Subtype.val (Sum.inr.inj h)
        exact (Finset.mem_erase.mp w.property).1 hwv⟩
  invFun x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl A => exact Sum.inl A
    | inr w =>
      exact Sum.inr ⟨w.val, Finset.mem_erase.mpr
        ⟨fun h => hx (congrArg Sum.inr (Subtype.ext h)), w.property⟩⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨x, hx⟩; cases x <;> rfl

omit [Fintype V] in
lemma deleteOriginal_branch (v : S.originals) (x : (S.deleteOriginal v).Vertex) :
    (S.deleteOriginal v).branch x = S.branch ((S.deleteOriginalEquiv v x).val) := by
  cases x <;> rfl

noncomputable def deleteOriginalIso (v : S.originals) : (S.deleteOriginal v).graph ≃g
    S.graph.induce {x : S.Vertex | x ≠ Sum.inr v} where
  toEquiv := S.deleteOriginalEquiv v
  map_rel_iff' := by
    intro x y
    change (((S.deleteOriginalEquiv v x).val ≠ (S.deleteOriginalEquiv v y).val) ∧
      (∃ a ∈ S.branch (S.deleteOriginalEquiv v x).val,
        ∃ b ∈ S.branch (S.deleteOriginalEquiv v y).val, G.Adj a b)) ↔
      (x ≠ y ∧ ∃ a ∈ (S.deleteOriginal v).branch x, ∃ b ∈ (S.deleteOriginal v).branch y, G.Adj a b)
    rw [← S.deleteOriginal_branch v x, ← S.deleteOriginal_branch v y]
    have hinj : Function.Injective (fun x => (S.deleteOriginalEquiv v x).val) :=
      Subtype.val_injective.comp (S.deleteOriginalEquiv v).injective
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨fun heq => hne (congrArg (fun x => (S.deleteOriginalEquiv v x).val) heq), h⟩
    · rintro ⟨hne, h⟩
      exact ⟨fun heq => hne (hinj heq), h⟩

omit [Fintype V] in
/-- The exact edge loss of either original-vertex deletion operation. -/
lemma deleteOriginal_edgeCount (v : S.originals) :
    edgeCount (S.deleteOriginal v).graph + S.graph.degree (Sum.inr v) = edgeCount S.graph := by
  have h := rho_add_induced_compl S.graph {Sum.inr v}
  rw [rho_singleton] at h
  have hset : ((({Sum.inr v} : Finset S.Vertex)ᶜ : Finset S.Vertex) : Set S.Vertex) =
      {x : S.Vertex | x ≠ Sum.inr v} := by ext x; simp
  have hi := edgeCount_iso (S.deleteOriginalIso v)
  simp only [edgeCount_eq_nat_card_edgeSet] at h hi ⊢
  rw [hset, ← hi] at h
  omega

end HadwigerConstant.Districts.Weighted.State
