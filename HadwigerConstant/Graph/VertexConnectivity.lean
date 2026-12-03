import HadwigerConstant.Graph.MinorModel

/-!
# Vertex connectivity

This file implements the Section 3.1 convention: a `k`-connected graph has
more than `k` vertices and remains connected after fewer than `k` deletions.
Mathlib's edge connectivity is a different notion. The degree bound is
proved from vertex deletion, so no edge-connectivity substitute is used.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The exact vertex-connectivity convention in Section 3.1. -/
def VertexConnected (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ Z : Finset V, Z.card < k →
    (G.induce {x | x ∉ Z}).Connected

lemma VertexConnected.mono {k j : ℕ} (h : VertexConnected G k) (hj : j ≤ k) :
    VertexConnected G j := by
  refine ⟨lt_of_le_of_lt hj h.1, ?_⟩
  intro Z hZ
  exact h.2 Z (lt_of_lt_of_le hZ hj)

lemma vertexConnected_zero_iff : VertexConnected G 0 ↔ Nonempty V := by
  constructor
  · intro h
    exact Fintype.card_pos_iff.mp h.1
  · intro h
    exact ⟨Fintype.card_pos_iff.mpr h, fun Z hZ => (Nat.not_lt_zero _ hZ).elim⟩

/-- Positive vertex connectivity implies connectedness, by deleting no vertex. -/
lemma VertexConnected.connected {k : ℕ} (h : VertexConnected G k) (hk : 0 < k) :
    G.Connected := by
  have hc := h.2 ∅ (by simpa using hk)
  refine { preconnected := ?_, nonempty := Fintype.card_pos_iff.mp (lt_trans hk h.1) }
  intro x y
  let f : G.induce {x : V | x ∉ (∅ : Finset V)} →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  exact (hc.preconnected ⟨x, by simp⟩ ⟨y, by simp⟩).map f

/-- The elementary degree bound used with vertex connectivity throughout the paper. -/
theorem VertexConnected.le_degree [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} (h : VertexConnected G k) (v : V) : k ≤ G.degree v := by
  by_contra hlt
  have hd : G.degree v < k := Nat.lt_of_not_ge hlt
  let Z := G.neighborFinset v
  have hZ : Z.card < k := by simpa [Z] using hd
  have hvZ : v ∉ Z := by simp [Z]
  have hsmall : (insert v Z).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem hvZ, Finset.card_univ]
    have hc : Z.card < k := hZ
    have hn := h.1
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hwv : w ≠ v := by
    intro heq
    subst w
    exact hw (Finset.mem_insert_self _ _)
  have hwZ : w ∉ Z := fun hwZ => hw (Finset.mem_insert_of_mem hwZ)
  obtain ⟨p⟩ := (h.2 Z hZ).preconnected ⟨v, hvZ⟩ ⟨w, hwZ⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ x _ hvx p =>
      have hxZ : x.val ∈ Z := (G.mem_neighborFinset v x.val).mpr hvx
      exact x.property hxZ

/-- The largest vertex-connectivity value, with the paper's null convention. -/
noncomputable def vertexConnectivity : ℕ := by
  classical
  exact Nat.findGreatest (VertexConnected G) (Fintype.card V)

lemma vertexConnectivity_le_card : vertexConnectivity G ≤ Fintype.card V := by
  classical
  exact Nat.findGreatest_le _

@[simp] lemma vertexConnectivity_of_isEmpty [IsEmpty V] : vertexConnectivity G = 0 := by
  have h := vertexConnectivity_le_card G
  simpa using h

lemma vertexConnected_vertexConnectivity [Nonempty V] :
    VertexConnected G (vertexConnectivity G) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) ((vertexConnected_zero_iff G).mpr inferInstance)

/-- Section 3.1: the maximum agrees with the deletion predicate on non-null graphs. -/
theorem vertexConnected_iff_le_vertexConnectivity [Nonempty V] {k : ℕ} :
    VertexConnected G k ↔ k ≤ vertexConnectivity G := by
  classical
  constructor
  · intro h
    exact Nat.le_findGreatest h.1.le h
  · intro h
    exact (vertexConnected_vertexConnectivity G).mono G h

end HadwigerConstant.Graph
