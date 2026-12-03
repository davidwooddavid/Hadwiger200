import HadwigerConstant.Linkage.OneSidedDegree

/-! # The actual exterior vertex in the setup of TW Theorem1.6 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

omit [Fintype V] in
lemma order_bound_unresolved (L : Partial G ends bound) (hupper : bound ≤ 5)
    (i : Fin k) (hi : L.route i = none) : L.order + 4 ≤ 6 * k := by
  have hsum : (∑ j : Fin k, ((L.branch j).card + if j = i then 4 else 0)) ≤ ∑ _j : Fin k, 6 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · subst j
      have hh : (L.branch i).card ≤ 2 := by
        simp only [branch, hi, routeSupport]
        exact (Finset.card_insert_le _ _).trans (by simp)
      simp only [ite_true]
      omega
    · simpa only [if_neg hji, add_zero] using L.branch_card_le_six hupper j
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm k 6] at hsum
  rw [← L.order_eq_sum] at hsum
  exact hsum

/-- If the partial linkage covered all vertices, the existing literal
length-two linkage would resolve the original prescribed family. -/
theorem exterior_exists (L : Partial G ends bound) (hupper : bound ≤ 5)
    (hinj : Function.Injective (Function.uncurry ends))
    (hdegree : ∀ v, 5 * k ≤ G.degree v) (i : Fin k) (hi : L.route i = none)
    (hbad : ¬ Nonempty (Graph.Linkage G ends)) : ∃ v : V, v ∉ L.vertices := by
  by_contra h
  have heq : L.vertices = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => by
    by_contra hv
    exact h ⟨v, hv⟩)
  have hn : Fintype.card V = L.order := by
    change Fintype.card V = L.vertices.card
    rw [heq, Finset.card_univ]
  have horder := L.order_bound_unresolved hupper i hi
  letI : Nonempty V := ⟨ends i false⟩
  have hmin : 5 * k ≤ G.minDegree := G.le_minDegree_of_forall_le_degree _ hdegree
  have hshort : Fintype.card V + 3 * k ≤ 2 * G.minDegree + 4 := by omega
  obtain ⟨Q, hQ⟩ := short_linkage ends hinj hshort
  exact hbad ⟨Q⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
