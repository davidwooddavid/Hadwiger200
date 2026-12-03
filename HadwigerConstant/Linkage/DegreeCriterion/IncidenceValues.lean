import HadwigerConstant.Linkage.DegreeCriterion.PairImprovements

/-! # Literal zero-one incidence counts for the KKY four-degree sum -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph
open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V)

noncomputable def edgeValue (x y : V) : ℕ := if G.Adj x y then 1 else 0

lemma edgeValue_le (x y : V) : edgeValue G x y ≤ 1 := by
  unfold edgeValue
  split_ifs <;> omega

lemma edgeValue_symm (x y : V) : edgeValue G x y = edgeValue G y x := by
  simp only [edgeValue, G.adj_comm]

lemma edgeValue_eq_zero {x y : V} (h : ¬ G.Adj x y) : edgeValue G x y = 0 := if_neg h
lemma edgeValue_eq_one {x y : V} (h : G.Adj x y) : edgeValue G x y = 1 := if_pos h

lemma edgeValue_pair_le {x y z : V} (h : ¬ (G.Adj x y ∧ G.Adj x z)) :
    edgeValue G x y + edgeValue G x z ≤ 1 := by
  unfold edgeValue
  split_ifs <;> tauto

lemma edgeValue_four_le {a b c d e f g h : V}
    (hnot : ¬ (G.Adj a b ∧ G.Adj c d ∧ G.Adj e f ∧ G.Adj g h)) :
    edgeValue G a b + edgeValue G c d + edgeValue G e f + edgeValue G g h ≤ 3 := by
  unfold edgeValue
  split_ifs <;> tauto

noncomputable def fourWeight (s t z z' v : V) : ℕ :=
  edgeValue G s v + edgeValue G t v + edgeValue G z v + edgeValue G z' v

lemma fourWeight_le (s t z z' v : V) : fourWeight G s t z z' v ≤ 4 := by
  have := edgeValue_le G s v
  have := edgeValue_le G t v
  have := edgeValue_le G z v
  have := edgeValue_le G z' v
  unfold fourWeight
  omega

lemma fourWeight_unused_le (s t z z' v : V)
    (h1 : ¬ (G.Adj s v ∧ G.Adj z' v))
    (h2 : ¬ (G.Adj t v ∧ G.Adj z v)) : fourWeight G s t z z' v ≤ 2 := by
  have h1' := edgeValue_pair_le G (show ¬ (G.Adj v s ∧ G.Adj v z') by
    rintro ⟨hvs, hvz⟩; exact h1 ⟨hvs.symm, hvz.symm⟩)
  have h2' := edgeValue_pair_le G (show ¬ (G.Adj v t ∧ G.Adj v z) by
    rintro ⟨hvt, hvz⟩; exact h2 ⟨hvt.symm, hvz.symm⟩)
  rw [edgeValue_symm G v s, edgeValue_symm G v z'] at h1'
  rw [edgeValue_symm G v t, edgeValue_symm G v z] at h2'
  unfold fourWeight
  omega

/-- Four distinct missing incidences between two unresolved four-vertex
blocks, supplied by the four common-neighbour prohibitions. -/
lemma fourWeight_unresolved_sum_le (s t z z' a b w w' : V)
    (hw : ¬ (G.Adj w s ∧ G.Adj w t))
    (hw' : ¬ (G.Adj w' s ∧ G.Adj w' t))
    (hz : ¬ (G.Adj z a ∧ G.Adj z b))
    (hz' : ¬ (G.Adj z' a ∧ G.Adj z' b)) :
    fourWeight G s t z z' a + fourWeight G s t z z' b +
      fourWeight G s t z z' w + fourWeight G s t z z' w' ≤ 12 := by
  have hwv := edgeValue_pair_le G hw
  have hwv' := edgeValue_pair_le G hw'
  have hzv := edgeValue_pair_le G hz
  have hzv' := edgeValue_pair_le G hz'
  rw [edgeValue_symm G w s, edgeValue_symm G w t] at hwv
  rw [edgeValue_symm G w' s, edgeValue_symm G w' t] at hwv'
  have := edgeValue_le G s a
  have := edgeValue_le G t a
  have := edgeValue_le G s b
  have := edgeValue_le G t b
  have := edgeValue_le G z w
  have := edgeValue_le G z' w
  have := edgeValue_le G z w'
  have := edgeValue_le G z' w'
  unfold fourWeight
  omega

/-- The source's two cases for a resolved triple give the exact ten
incidences, including the second missing edge in the exchange case. -/
lemma fourWeight_resolved_sum_le (s t z z' a y b : V)
    (hboth : G.Adj s y → G.Adj t y →
      ¬ (G.Adj z a ∧ G.Adj z b) ∧ ¬ (G.Adj z' a ∧ G.Adj z' b))
    (hleft : ¬ G.Adj s y →
      ¬ (G.Adj z' a ∧ G.Adj z' b ∧ G.Adj z y ∧ G.Adj t y))
    (hright : ¬ G.Adj t y →
      ¬ (G.Adj z a ∧ G.Adj z b ∧ G.Adj z' y ∧ G.Adj s y)) :
    fourWeight G s t z z' a + fourWeight G s t z z' y +
      fourWeight G s t z z' b ≤ 10 := by
  have := edgeValue_le G s a
  have := edgeValue_le G t a
  have := edgeValue_le G z a
  have := edgeValue_le G z' a
  have := edgeValue_le G s y
  have := edgeValue_le G t y
  have := edgeValue_le G z y
  have := edgeValue_le G z' y
  have := edgeValue_le G s b
  have := edgeValue_le G t b
  have := edgeValue_le G z b
  have := edgeValue_le G z' b
  by_cases hs : G.Adj s y
  · by_cases ht : G.Adj t y
    · obtain ⟨hz, hz'⟩ := hboth hs ht
      have := edgeValue_pair_le G hz
      have := edgeValue_pair_le G hz'
      unfold fourWeight
      omega
    · have := edgeValue_eq_zero G ht
      have := edgeValue_four_le G (hright ht)
      unfold fourWeight
      omega
  · have := edgeValue_eq_zero G hs
    have := edgeValue_four_le G (hleft hs)
    unfold fourWeight
    omega

end HadwigerConstant.Linkage.DegreeCriterion
