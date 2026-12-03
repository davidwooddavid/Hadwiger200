import HadwigerConstant.Graph.MinorTransport
import HadwigerConstant.Graph.Density

/-!
# Contracting an actual finite connected vertex set

In Lemma dist:extraction a connected original set A becomes one new
contracted vertex. The new vertex is `none`. Every surviving original
vertex is `some v`, with v outside A. Edges between original vertices
are unchanged. Edges to the new vertex record actual original neighbours
in A, with all loops and parallel edges suppressed.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The actual simple graph obtained by contracting all vertices of A to one vertex. -/
def contractSet (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option {v : V // v ∉ A}) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => ∃ a ∈ A, G.Adj a v.val
    | some v, none => ∃ a ∈ A, G.Adj v.val a
    | some v, some w => G.Adj v.val w.val
  symm := ⟨by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => exact h.elim
      | some v => obtain ⟨a, ha, hav⟩ := h; exact ⟨a, ha, hav.symm⟩
    | some v =>
      cases y with
      | none => obtain ⟨a, ha, hva⟩ := h; exact ⟨a, ha, hva.symm⟩
      | some w => exact h.symm⟩
  loopless := ⟨by intro x h; cases x with
    | none => exact h.elim
    | some v => exact G.loopless.irrefl v.val h⟩

@[simp] lemma contractSet_some_adj (A : Finset V) (v w : {x : V // x ∉ A}) :
    (contractSet G A).Adj (some v) (some w) ↔ G.Adj v.val w.val := Iff.rfl

@[simp] lemma contractSet_none_some_adj (A : Finset V) (v : {x : V // x ∉ A}) :
    (contractSet G A).Adj none (some v) ↔ ∃ a ∈ A, G.Adj a v.val := Iff.rfl

@[simp] lemma contractSet_some_none_adj (A : Finset V) (v : {x : V // x ∉ A}) :
    (contractSet G A).Adj (some v) none ↔ ∃ a ∈ A, G.Adj v.val a := Iff.rfl

/-- The contracted part and the unchanged singleton original branches. -/
def contractSetModel (G : SimpleGraph V) (A : Finset V)
    (hA : (G.induce (A : Set V)).Connected) : MinorModel G (contractSet G A) where
  branch x := match x with
    | none => (A : Set V)
    | some v => {v.val}
  connected x := by
    cases x with
    | none => exact hA
    | some v => exact (singletonCliqueModel G v.val).connected 0
  disjoint := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some v =>
        apply Set.disjoint_left.mpr
        intro a ha hv
        exact v.property (Set.mem_singleton_iff.mp hv ▸ ha)
    | some v =>
      cases y with
      | none =>
        apply Set.disjoint_left.mpr
        intro a hv ha
        exact v.property (Set.mem_singleton_iff.mp hv ▸ ha)
      | some w =>
        apply Set.disjoint_left.mpr
        intro a hv hw
        apply hxy
        congr 1
        apply Subtype.ext
        exact (Set.mem_singleton_iff.mp hv).symm.trans (Set.mem_singleton_iff.mp hw)
  adjacent x y hxy := by
    cases x with
    | none =>
      cases y with
      | none => exact hxy.elim
      | some v =>
        obtain ⟨a, ha, hav⟩ := hxy
        exact ⟨a, ha, v.val, Set.mem_singleton _, hav⟩
    | some v =>
      cases y with
      | none =>
        obtain ⟨a, ha, hva⟩ := hxy
        exact ⟨v.val, Set.mem_singleton _, a, ha, hva⟩
      | some w => exact ⟨v.val, Set.mem_singleton _, w.val, Set.mem_singleton _, hxy⟩

/-- Set contraction preserves the actual excluded-clique-minor hypothesis. -/
lemma noCliqueMinor_contractSet (G : SimpleGraph V) (A : Finset V)
    (hA : (G.induce (A : Set V)).Connected) {t : ℕ} (hno : ¬ HasCliqueMinor G t) :
    ¬ HasCliqueMinor (contractSet G A) t := fun h => hno ((contractSetModel G A hA).hasCliqueMinor h)

/-- The old vertices map to their exact contracted or singleton branch. -/
noncomputable def contractSetMap (A : Finset V) (v : V) : Option {x : V // x ∉ A} :=
  if h : v ∈ A then none else some ⟨v, h⟩

lemma mem_contractSetModel_branch (G : SimpleGraph V) (A : Finset V)
    (hA : (G.induce (A : Set V)).Connected) (v : V) :
    v ∈ (contractSetModel G A hA).branch (contractSetMap A v) := by
  unfold contractSetMap
  split_ifs with hv
  · exact hv
  · exact Set.mem_singleton _

lemma contractSetMap_adj_or_eq (A : Finset V) {v w : V} (hvw : G.Adj v w) :
    contractSetMap A v = contractSetMap A w ∨
      (contractSet G A).Adj (contractSetMap A v) (contractSetMap A w) := by
  unfold contractSetMap
  split_ifs with hv hw hw
  · exact Or.inl rfl
  · exact Or.inr ⟨v, hv, hvw⟩
  · exact Or.inr ⟨w, hw, hvw⟩
  · exact Or.inr hvw

variable [Fintype V]

/-- Contracting A changes the order by exactly |A|-1, including a singleton. -/
lemma contractSet_order (A : Finset V) :
    Fintype.card (Option {x : V // x ∉ A}) + A.card = Fintype.card V + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl]
  have hAcard : Fintype.card {x : V // x ∈ A} = A.card := by
    exact Fintype.card_coe A
  rw [hAcard]
  have hle := Finset.card_le_univ A
  omega

/-- The two real quantities used by the weighted-contraction process. -/
noncomputable def degreeWeight (G : SimpleGraph V) (A : Finset V) : ℝ := ∑ v ∈ A, (G.degree v : ℝ)

noncomputable def setContractionLoss (G : SimpleGraph V) (A : Finset V) : ℝ :=
  (edgeCount G : ℝ) - edgeCount (contractSet G A)

end HadwigerConstant.Graph
