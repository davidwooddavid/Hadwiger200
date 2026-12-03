import HadwigerConstant.SmallGraphs.CrossMatching

/-! # Connectivity forces the crossing matching used by the cut tests -/

namespace HadwigerConstant.SmallGraphs
open Graph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A small maximal cross matching would leave two nonempty sides
separated by its actual endpoint set. -/
theorem exists_cross_matching_order (G : SimpleGraph V) {k m : ℕ}
    (hG : VertexConnected G k) (hm : 2 * m ≤ k) (S : Finset V)
    (hS : 2 * m ≤ S.card) (hT : 2 * m ≤ (Finset.univ \ S).card) :
    ∃ M : Finset (V × V), IsCrossMatching G S M ∧ M.card = m := by
  obtain ⟨M, hM, _, hcover⟩ := exists_maximum_cross_matching G S
  have hsize : m ≤ M.card := by
    by_contra hn
    have hsmall : M.card < m := Nat.lt_of_not_ge hn
    let E := matchingEnds M
    have hE : E.card = 2 * M.card := hM.ends_card
    have hEk : E.card < k := by omega
    have hES : E.card < S.card := by omega
    have hET : E.card < (Finset.univ \ S).card := by omega
    obtain ⟨a, haS, haE⟩ := Finset.exists_mem_notMem_of_card_lt_card hES
    obtain ⟨b, hbT, hbE⟩ := Finset.exists_mem_notMem_of_card_lt_card hET
    have hbS := (Finset.mem_sdiff.mp hbT).2
    have closure {x y : {v : V | v ∉ E}}
        (hxy : (G.induce {v : V | v ∉ E}).Adj x y) (hx : x.val ∈ S) : y.val ∈ S := by
      by_contra hy
      rcases hcover x.val hx y.val hy hxy with he | he
      · exact x.property he
      · exact y.property he
    have walkClosure : ∀ {x y : {v : V | v ∉ E}}
        (p : (G.induce {v : V | v ∉ E}).Walk x y), x.val ∈ S → y.val ∈ S := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h p ih => intro hx; exact ih (closure h hx)
    obtain ⟨p⟩ := (hG.2 E hEk).preconnected ⟨a, haE⟩ ⟨b, hbE⟩
    exact hbS (walkClosure p haS)
  obtain ⟨N, hNM, hN⟩ := Finset.exists_subset_card_eq hsize
  exact ⟨N, hM.mono hNM, hN⟩

/-- The literal floor(k/3)-edge matchings in paper sg:cut-tests. -/
theorem cut_cross_matching (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k)
    (S : Finset V) (hS : (2 * (k : ℝ) / 3) < S.card)
    (hT : (2 * (k : ℝ) / 3) < (Finset.univ \ S).card) :
    ∃ M : Finset (V × V), IsCrossMatching G S M ∧ M.card = k / 3 := by
  apply exists_cross_matching_order G hG (by omega) S
  · have hdiv : ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) / 3 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      exact_mod_cast Nat.div_mul_le_self k 3
    have hbound : ((2 * (k / 3) : ℕ) : ℝ) ≤ S.card := by push_cast; linarith
    exact_mod_cast hbound
  · have hdiv : ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) / 3 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      exact_mod_cast Nat.div_mul_le_self k 3
    have hbound : ((2 * (k / 3) : ℕ) : ℝ) ≤ (Finset.univ \ S).card := by push_cast; linarith
    exact_mod_cast hbound

end
end HadwigerConstant.SmallGraphs
