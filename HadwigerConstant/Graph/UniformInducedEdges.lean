import HadwigerConstant.Graph.IncidentEdges

/-!
# Edge averaging over uniformly chosen vertex sets

The final universal-model step of8.8 chooses a fixed-size subset whose
induced density is at least its mean. The double count below is the exact
uniform-subset expectation: every original edge occurs in the same number
of subsets. No sampling or density premise is assumed as a certificate.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped BigOperators Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Exact unnormalised expectation for induced edge count on p vertices. -/
theorem sum_induced_edges_powersetCard (p : ℕ) (hp : 2 ≤ p) :
    (∑ S ∈ (Finset.univ : Finset V).powersetCard p, edgeCount (G.induce (S : Set V))) =
      (Fintype.card V - 2).choose (p - 2) * edgeCount G := by
  classical
  let F := (Finset.univ : Finset V).powersetCard p
  let rel (S : Finset V) (e : Sym2 V) : Prop := e ∈ S.sym2
  have hleft (S : Finset V) : (G.edgeFinset.bipartiteAbove rel S).card =
      edgeCount (G.induce (S : Set V)) := by
    rw [← insideEdges_card G S]
    congr 1
  have hright (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (F.bipartiteBelow rel e).card = (Fintype.card V - 2).choose (p - 2) := by
    rcases e with ⟨⟨a, b⟩⟩
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hne : a ≠ b := G.ne_of_adj hab
    have hpair : ({a, b} : Finset V).card = 2 := by simp [hne]
    have hfilter : F.bipartiteBelow rel s(a, b) = F.filter (fun S => ({a, b} : Finset V) ⊆ S) := by
      ext S
      simp [Finset.bipartiteBelow, rel, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hfilter]
    have hcount := Finset.card_filter_powersetCard_subset ({a, b} : Finset V)
      (Finset.univ : Finset V) p (Finset.subset_univ _) (by omega)
    simpa only [F, hpair, Finset.card_univ] using hcount
  calc
    (∑ S ∈ F, edgeCount (G.induce (S : Set V))) =
        ∑ S ∈ F, (G.edgeFinset.bipartiteAbove rel S).card := by
      apply Finset.sum_congr rfl
      intro S _
      exact (hleft S).symm
    _ = ∑ e ∈ G.edgeFinset, (F.bipartiteBelow rel e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = ∑ _e ∈ G.edgeFinset, (Fintype.card V - 2).choose (p - 2) :=
      Finset.sum_congr rfl hright
    _ = (Fintype.card V - 2).choose (p - 2) * edgeCount G := by
      simp [edgeCount, Nat.mul_comm]

/-- A genuine p-set attains at least the exact uniform-subset average,
written without divisions or a probabilistic existence assumption. -/
theorem exists_subset_edges_at_least_average (p : ℕ) (hp : 2 ≤ p)
    (hpn : p ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = p ∧
      (Fintype.card V).choose p * edgeCount (G.induce (S : Set V)) ≥
        (Fintype.card V - 2).choose (p - 2) * edgeCount G := by
  classical
  let F := (Finset.univ : Finset V).powersetCard p
  have hF : F.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hpn)
  by_contra hn
  push Not at hn
  have hsum : (∑ S ∈ F, (Fintype.card V).choose p * edgeCount (G.induce (S : Set V))) <
      ∑ _S ∈ F, (Fintype.card V - 2).choose (p - 2) * edgeCount G := by
    apply Finset.sum_lt_sum_of_nonempty hF
    intro S hS
    exact hn S (Finset.mem_powersetCard.mp hS).2
  rw [← Finset.mul_sum, sum_induced_edges_powersetCard G p hp] at hsum
  have hcard : F.card = (Fintype.card V).choose p := by simp [F]
  simp only [Finset.sum_const, smul_eq_mul, hcard] at hsum
  omega

end HadwigerConstant.Graph
