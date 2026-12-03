import HadwigerConstant.Wollan.NeighbourhoodDegrees

/-!
# The neighbourhood density sum in Lemma8.8

Only prescribed roots can have the weaker degree bound. Their number is
at most the total root count. Summing actual induced degrees therefore
loses at most the square of the root count.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

/-- The degree sum from the first highly connected-neighbourhood case,
before any division by the neighbourhood order. -/
theorem closed_neighbourhood_density (C : FiniteRootedGraph.{u})
    (h : IsMinimal F mass C) (hsize : (C.roots.card : ℝ) ≤ mass)
    (v : C.Vertex) (hv : v ∉ C.roots) :
    (Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) : ℝ) * mass ≤
      2 * (edgeCount (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)) : ℝ) +
        (C.roots.card : ℝ) ^ 2 := by
  let D := C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)
  let R : Finset (closedNeighbourhood C.graph v : Set C.Vertex) :=
    Finset.univ.filter (fun x => x.val ∈ C.roots)
  have hR : R.card ≤ C.roots.card := by
    have hsub : R.image Subtype.val ⊆ C.roots := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hx).2
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  obtain ⟨_, hdegree, hnonroot⟩ := closed_neighbourhood_degrees C h hsize v hv
  have hsum : Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) *
      (Nat.floor mass + 1) ≤ 2 * edgeCount D + R.card * C.roots.card := by
    have hp : ∀ x : (closedNeighbourhood C.graph v : Set C.Vertex),
        Nat.floor mass + 1 ≤ D.degree x + if x.val ∈ C.roots then C.roots.card else 0 := by
      intro x
      by_cases hx : x.val ∈ C.roots
      · have hd := hdegree x
        simp only [if_pos hx]
        dsimp [D]
        omega
      · simpa only [if_neg hx, Nat.add_zero] using hnonroot x hx
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
    have hr : (∑ x : (closedNeighbourhood C.graph v : Set C.Vertex),
        if x.val ∈ C.roots then C.roots.card else 0) = R.card * C.roots.card := by
      simp [R, Finset.sum_ite, Finset.sum_const]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
    rw [Finset.sum_add_distrib, hr, D.sum_degrees_eq_twice_card_edges] at hc
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      Nat.cast_id] using hc
  have hsq : R.card * C.roots.card ≤ C.roots.card ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right C.roots.card hR
  have hsumR : (Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) : ℝ) *
      (Nat.floor mass + 1 : ℕ) ≤ 2 * (edgeCount D : ℝ) + (C.roots.card : ℝ) ^ 2 := by
    exact_mod_cast hsum.trans (Nat.add_le_add_left hsq _)
  have hfloor : mass ≤ (Nat.floor mass + 1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one mass).le
  exact (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)).trans hsumR

end HadwigerConstant.Wollan
