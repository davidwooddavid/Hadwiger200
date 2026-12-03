import HadwigerConstant.Graph.MinorTransport

/-!
# Actual single-edge contraction and its rooted minor model

Section4 contracts an edge uv with v a non-root. The contracted vertex
retains the name u. We represent the quotient by deleting v and transferring
its neighbours to u, and prove the explicit two-vertex branch model.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Contract v onto u, retaining every vertex except v. The explicit
inequality removes the loops created when u and v are adjacent. -/
def contractEdge (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj x y := x ≠ y ∧ (G.Adj x.val y.val ∨
    (x.val = u ∧ G.Adj v y.val) ∨ (y.val = u ∧ G.Adj x.val v))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.1, h.2.symm⟩)
    · exact Or.inr (Or.inl ⟨h.1, h.2.symm⟩)⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

/-- The branch at u contains the two contracted ends, and every other
branch is its unchanged vertex. -/
def contractionBranch (u v : V) (x : {w : V // w ≠ v}) : Set V :=
  {w | w = x.val ∨ x.val = u ∧ w = v}

lemma contractionBranch_self (u v : V) (x : {w : V // w ≠ v}) :
    x.val ∈ contractionBranch u v x := Or.inl rfl

/-- The contraction is a genuine minor with the exact branch expansion
used to lift each realising set in the paper. -/
def contractionModel {u v : V} (huv : G.Adj u v) : MinorModel G (contractEdge G u v) where
  branch := contractionBranch u v
  connected x := by
    by_cases hxu : x.val = u
    · have heq : contractionBranch u v x = {u, v} := by
        ext w
        simp only [contractionBranch, Set.mem_setOf_eq, hxu, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff]
      rw [heq]
      exact SimpleGraph.induce_pair_connected_of_adj huv
    · have heq : contractionBranch u v x = {x.val} := by
        ext w
        simp [contractionBranch, hxu]
      rw [heq]
      exact (singletonCliqueModel G x.val).connected 0
  disjoint := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro w hx hy
    rcases hx with hx | ⟨hxu, hxv⟩
    · rcases hy with hy | ⟨hyu, hyv⟩
      · exact hxy (Subtype.ext (hx.symm.trans hy))
      · exact x.property (hx.symm.trans hyv)
    · rcases hy with hy | ⟨hyu, hyv⟩
      · exact y.property (hy.symm.trans hxv)
      · exact hxy (Subtype.ext (hxu.trans hyu.symm))
  adjacent := by
    intro x y hxy
    rcases hxy.2 with h | ⟨hxu, h⟩ | ⟨hyu, h⟩
    · exact ⟨x.val, Or.inl rfl, y.val, Or.inl rfl, h⟩
    · exact ⟨v, Or.inr ⟨hxu, rfl⟩, y.val, Or.inl rfl, h⟩
    · exact ⟨x.val, Or.inl rfl, v, Or.inr ⟨hyu, rfl⟩, h⟩

/-- Every retained vertex is its own named root in the contraction model. -/
lemma contractionModel_rooted {u v : V} (huv : G.Adj u v) :
    (contractionModel G huv).RootedAt Subtype.val := contractionBranch_self u v

/-- The map onto the contracted vertex set explicitly sends v to u. -/
noncomputable def contractionMap (u v : V) (hne : u ≠ v) (w : V) : {x : V // x ≠ v} :=
  if h : w = v then ⟨u, hne⟩ else ⟨w, h⟩

@[simp] lemma contractionMap_of_ne (u v : V) (hne : u ≠ v) {w : V} (hw : w ≠ v) :
    contractionMap u v hne w = ⟨w, hw⟩ := by simp [contractionMap, hw]

@[simp] lemma contractionMap_at_deleted (u v : V) (hne : u ≠ v) :
    contractionMap u v hne v = ⟨u, hne⟩ := by simp [contractionMap]

/-- The original vertex belongs to the branch of its precise contraction image. -/
lemma mem_branch_contractionMap (u v : V) (hne : u ≠ v) (w : V) :
    w ∈ contractionBranch u v (contractionMap u v hne w) := by
  by_cases hw : w = v
  · subst w
    simp only [contractionMap_at_deleted]
    exact Or.inr ⟨rfl, rfl⟩
  · rw [contractionMap_of_ne u v hne hw]
    exact Or.inl rfl

section Finite
variable [Fintype V] [DecidableEq V]

/-- The represented contraction removes exactly one actual vertex. -/
lemma contractEdge_order (v : V) : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
  have h : Fintype.card {w : V // w ≠ v} = Fintype.card V -
      Fintype.card {w : V // w = v} := Fintype.card_subtype_compl (fun w : V => w = v)
  rw [Fintype.card_subtype_eq] at h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [← Nat.card_eq_fintype_card] at h hpos ⊢
  omega

omit [Fintype V] in
/-- No root is identified or deleted when v is a non-root. -/
lemma contraction_roots_card (roots : Finset V) {v : V} (hv : v ∉ roots) :
    (roots.subtype (fun w => w ≠ v)).card = roots.card := by
  rw [Finset.card_subtype]
  apply congrArg Finset.card
  apply Finset.filter_eq_self.mpr
  intro w hw heq
  exact hv (heq ▸ hw)

/-- Consequently the number of non-root vertices decreases by exactly one. -/
lemma contraction_nonroots_card (roots : Finset V) {v : V} (hv : v ∉ roots) :
    (roots.subtype (fun w => w ≠ v))ᶜ.card + 1 = rootsᶜ.card := by
  rw [Finset.card_compl, contraction_roots_card roots hv, Finset.card_compl]
  have htotal := contractEdge_order v
  have hrootle := Finset.card_le_univ (s := roots)
  have hproper : roots.card < Fintype.card V := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by
      intro h
      apply hv
      rw [h]
      exact Finset.mem_univ v⟩
  omega

end Finite
end HadwigerConstant.Graph
