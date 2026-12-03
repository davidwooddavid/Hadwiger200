import HadwigerConstant.Districts.LightSets

/-!
# A light original set has an original boundary vertex

The component-weight paragraph of dist:extraction is used here in its
exact required form. A nonempty set closed under original neighbours has
more than (a-1)t original vertices. Its current degree weight therefore
exceeds a(a-1)t squared. A light set of weight below Q cannot be closed.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.LightSet

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {S : State G} {a t Q : ℝ}

/-- The actual graph degree sum of the current original set has the
lower bound supplied by the first deletion stopping condition. -/
lemma weight_lower (U : LightSet S a t Q) (hS : Terminal a t Q S) :
    a * t * U.vertices.card ≤ degreeWeight S.graph (S.originalSet U.vertices) := by
  rw [S.originalSet_weight U.vertices U.subset]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset U.vertices))
    (fun v _ => hS.original_degree ⟨v.val, U.subset v.property⟩)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc : Fintype.card U.vertices = U.vertices.card := Fintype.card_coe _
  rw [hc] at hs
  simpa only [mul_comm] using hs

/-- Every light set has a genuine surviving original neighbour outside it. -/
theorem has_original_extension (U : LightSet S a t Q) (hS : Terminal a t Q S)
    (ha : 1 < a) (ht : 0 < t) (hQ : Q < a * (a - 1) * t ^ 2) :
    ∃ z ∈ S.originals, z ∉ U.vertices ∧ ∃ v ∈ U.vertices, G.Adj v z := by
  by_contra hnone
  obtain ⟨u, hu⟩ := U.nonempty
  let uO : S.originals := ⟨u, U.subset hu⟩
  let H := G.induce (S.originals : Set V)
  have hsub : (H.neighborFinset uO).image Subtype.val ⊆ U.vertices.erase u := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    have huv := (H.mem_neighborFinset uO v).mp hv
    have hvU : v.val ∈ U.vertices := by
      by_contra hnot
      exact hnone ⟨v.val, v.property, hnot, u, hu, huv⟩
    have hvu : v.val ≠ u := (show G.Adj u v.val from huv).ne.symm
    exact Finset.mem_erase.mpr ⟨hvu, hvU⟩
  have hc : H.degree uO ≤ (U.vertices.erase u).card := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  have hcard := Finset.card_erase_add_one hu
  have hsizeNat : H.degree uO < U.vertices.card := by omega
  have hsizeReal : (H.degree uO : ℝ) < U.vertices.card := by exact_mod_cast hsizeNat
  have hlow : (a - 1) * t < (H.degree uO : ℝ) := hS.original_induced_degree ha ht.le uO
  have hsize : (a - 1) * t < (U.vertices.card : ℝ) := hlow.trans hsizeReal
  have hmul := mul_lt_mul_of_pos_left hsize (mul_pos (show 0 < a by linarith) ht)
  have heq : a * t * ((a - 1) * t) = a * (a - 1) * t ^ 2 := by ring
  rw [heq] at hmul
  have hweight := U.weight_lower hS
  have hlight := U.light
  linarith

end HadwigerConstant.Districts.Weighted.LightSet
