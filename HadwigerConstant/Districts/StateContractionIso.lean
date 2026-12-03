import HadwigerConstant.Districts.OriginalSets
import HadwigerConstant.Graph.SetContractionSingleton

/-!
# The canonical contraction step is actual set contraction

The new connected block represents exactly its original vertices. All
other blocks and original vertices retain their old branches. An explicit
bijection identifies the new state graph with contraction of the actual
current original set. Hence the process cost is the literal graph
contraction loss used in the manuscript.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.State

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}
variable (S : State G)

lemma exists_originalSet_adj (A : Finset V) (hAO : A ⊆ S.originals) (q : S.Vertex) :
    (∃ x ∈ S.originalSet A, S.graph.Adj x q) ↔
      ∃ a ∈ A, ∃ b ∈ S.branch q, G.Adj a b := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    cases x with
    | inl B => exact (S.inl_not_mem_originalSet A B hx).elim
    | inr v =>
      obtain ⟨_, a, ha, b, hb, hab⟩ := hxy
      have hav := Finset.mem_singleton.mp ha
      exact ⟨v.val, (S.inr_mem_originalSet A v).mp hx, b, hb, hav ▸ hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    let v : S.originals := ⟨a, hAO ha⟩
    refine ⟨Sum.inr v, (S.inr_mem_originalSet A v).mpr ha, ?_⟩
    refine ⟨?_, a, Finset.mem_singleton_self _, b, hb, hab⟩
    intro heq
    rw [← heq] at hb
    have hba : b = a := Finset.mem_singleton.mp hb
    exact hab.ne hba.symm

noncomputable def contractionVertexMap (A : Finset V) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) (x : (S.contractOriginals A hAO hconn).Vertex) :
    Option {q : S.Vertex // q ∉ S.originalSet A} := match x with
  | Sum.inl B => if hBA : B.val = A then none else
      some ⟨Sum.inl ⟨B.val, (Finset.mem_insert.mp B.property).resolve_left hBA⟩,
        S.inl_not_mem_originalSet A _⟩
  | Sum.inr v => some ⟨Sum.inr ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
      fun h => (Finset.mem_sdiff.mp v.property).2 ((S.inr_mem_originalSet A _).mp h)⟩

noncomputable def contractionVertexInv (A : Finset V) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) (x : Option {q : S.Vertex // q ∉ S.originalSet A}) :
    (S.contractOriginals A hAO hconn).Vertex := match x with
  | none => Sum.inl ⟨A, Finset.mem_insert_self _ _⟩
  | some ⟨Sum.inl B, _⟩ => Sum.inl ⟨B.val, Finset.mem_insert_of_mem B.property⟩
  | some ⟨Sum.inr v, hq⟩ => Sum.inr ⟨v.val, Finset.mem_sdiff.mpr
      ⟨v.property, fun h => hq ((S.inr_mem_originalSet A v).mpr h)⟩⟩

noncomputable def contractionEquiv (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) :
    (S.contractOriginals A hAO hconn).Vertex ≃ Option {q : S.Vertex // q ∉ S.originalSet A} where
  toFun := S.contractionVertexMap A hAO hconn
  invFun := S.contractionVertexInv A hAO hconn
  left_inv x := by
    cases x with
    | inl B =>
      by_cases hBA : B.val = A
      · unfold contractionVertexMap
        dsimp only
        rw [dif_pos hBA]
        change Sum.inl (⟨A, Finset.mem_insert_self A S.blocks⟩ : (S.contractOriginals A hAO hconn).blocks) = Sum.inl B
        apply congrArg Sum.inl
        exact Subtype.ext hBA.symm
      · unfold contractionVertexMap
        dsimp only
        rw [dif_neg hBA]
        rfl
    | inr v => rfl
  right_inv x := by
    cases x with
    | none => simp [contractionVertexMap, contractionVertexInv]
    | some q =>
      rcases q with ⟨q, hq⟩
      cases q with
      | inl B =>
        have hBA : B.val ≠ A := fun h => S.new_block_not_mem A hA hAO (h ▸ B.property)
        simp [contractionVertexMap, contractionVertexInv, hBA]
      | inr v => rfl

noncomputable def contractedBranch (A : Finset V) (q : Option {q : S.Vertex // q ∉ S.originalSet A}) : Finset V :=
  match q with
  | none => A
  | some q => S.branch q.val

lemma contraction_branch (A : Finset V) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) (x : (S.contractOriginals A hAO hconn).Vertex) :
    S.contractedBranch A (S.contractionVertexMap A hAO hconn x) = (S.contractOriginals A hAO hconn).branch x := by
  cases x with
  | inl B =>
    by_cases hBA : B.val = A <;> simp [contractionVertexMap, contractedBranch, branch, hBA]
  | inr v => rfl

lemma contracted_adj_branches (A : Finset V) (hAO : A ⊆ S.originals)
    (x y : Option {q : S.Vertex // q ∉ S.originalSet A}) :
    (contractSet S.graph (S.originalSet A)).Adj x y ↔
      x ≠ y ∧ ∃ a ∈ S.contractedBranch A x, ∃ b ∈ S.contractedBranch A y, G.Adj a b := by
  cases x with
  | none =>
    cases y with
    | none => simp [contractSet]
    | some q =>
      constructor
      · intro h
        exact ⟨by simp, (S.exists_originalSet_adj A hAO q.val).mp h⟩
      · intro h
        exact (S.exists_originalSet_adj A hAO q.val).mpr h.2
  | some p =>
    cases y with
    | none =>
      constructor
      · intro h
        have hrev : (contractSet S.graph (S.originalSet A)).Adj none (some p) := h.symm
        obtain ⟨a, ha, b, hb, hab⟩ := (S.exists_originalSet_adj A hAO p.val).mp hrev
        exact ⟨by simp, b, hb, a, ha, hab.symm⟩
      · rintro ⟨_, a, ha, b, hb, hab⟩
        have hh := (S.exists_originalSet_adj A hAO p.val).mpr ⟨b, hb, a, ha, hab.symm⟩
        exact (show (contractSet S.graph (S.originalSet A)).Adj none (some p) from hh).symm
    | some q =>
      constructor
      · rintro ⟨hne, a, ha, b, hb, hab⟩
        exact ⟨fun h => hne (congrArg Subtype.val (Option.some.inj h)), a, ha, b, hb, hab⟩
      · rintro ⟨hne, a, ha, b, hb, hab⟩
        exact ⟨fun h => hne (congrArg Option.some (Subtype.ext h)), a, ha, b, hb, hab⟩

noncomputable def contractionIso (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) :
    (S.contractOriginals A hAO hconn).graph ≃g contractSet S.graph (S.originalSet A) where
  toEquiv := S.contractionEquiv A hA hAO hconn
  map_rel_iff' := by
    intro x y
    change (contractSet S.graph (S.originalSet A)).Adj
      (S.contractionVertexMap A hAO hconn x) (S.contractionVertexMap A hAO hconn y) ↔ _
    rw [S.contracted_adj_branches A hAO, S.contraction_branch A hAO hconn x,
      S.contraction_branch A hAO hconn y]
    change (_ ∧ _) ↔ (x ≠ y ∧ _)
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨fun heq => hne (congrArg (S.contractionVertexMap A hAO hconn) heq), h⟩
    · rintro ⟨hne, h⟩
      exact ⟨fun heq => hne ((S.contractionEquiv A hA hAO hconn).injective heq), h⟩

end HadwigerConstant.Districts.Weighted.State
