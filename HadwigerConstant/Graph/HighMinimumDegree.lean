import HadwigerConstant.Graph.Density

/-! # The exact greedy-colouring consequence used to start districts -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A list chromatic number above q forces an actual nonempty induced
subgraph with minimum degree at least q, by the paper's greedy argument. -/
theorem exists_induced_minDegree (q : ℕ) (hq : 1 ≤ q)
    (hchi : q < listChromaticNumber G) :
    ∃ A : Finset V, A.Nonempty ∧ q ≤ (G.induce (A : Set V)).minDegree := by
  by_contra hnone
  have hsmall (A : Finset V) (hA : A.Nonempty) : (G.induce (A : Set V)).minDegree < q := by
    by_contra h
    exact hnone ⟨A, hA, le_of_not_gt h⟩
  have hdegree : ∀ S : Set V, S.Nonempty → ∃ x : S, (G.induce S).degree x ≤ q - 1 := by
    intro S hS
    let A := S.toFinset
    have hA : A.Nonempty := by simpa only [A, Set.toFinset_nonempty] using hS
    letI : Nonempty (A : Set V) := hA.to_subtype
    obtain ⟨v, hv⟩ := (G.induce (A : Set V)).exists_minimal_degree_vertex
    have hd : (G.induce (A : Set V)).degree v < q := by rw [← hv]; exact hsmall A hA
    have heq : (A : Set V) = S := Set.coe_toFinset S
    let x : S := ⟨v.val, heq ▸ v.property⟩
    have hcard := induced_neighbor_card_congr (G := G) heq v x rfl
    simp only [← degree_eq_nat_card_neighborSet] at hcard
    exact ⟨x, by omega⟩
  have hcolour := choosable_of_induced_degree_bound (G := G) (q - 1) hdegree
  have hbound : listChromaticNumber G ≤ q := by
    have hq' : q - 1 + 1 = q := by omega
    rw [hq'] at hcolour
    exact listChromaticNumber_le_iff_choosable.mpr hcolour
  omega

/-- The handshaking density consequence, with the exact integer degree threshold. -/
lemma density_of_minDegree [Nonempty V] (q : ℝ) (hq : q ≤ (G.minDegree : ℝ)) :
    q / 2 ≤ density G := by
  have hs : q * Fintype.card V ≤ ∑ v, (G.degree v : ℝ) := by
    have hv (v : V) : q ≤ (G.degree v : ℝ) := hq.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (f := fun _ => q) (g := fun v => (G.degree v : ℝ)) (fun v _ => hv v)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using h
  have hd : (∑ v, (G.degree v : ℝ)) = 2 * (edgeCount G : ℝ) := by
    exact_mod_cast sum_degrees_eq_twice_edgeCount G
  rw [hd] at hs
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hn).mpr
  nlinarith

end HadwigerConstant.Graph
