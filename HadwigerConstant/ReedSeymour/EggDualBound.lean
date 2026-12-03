import HadwigerConstant.ReedSeymour.Eggs

/-!
# The source dual bound from an actual partition into eggs

This is the final weighted colouring argument following Reed--Seymour
(1.5). The existence of an all-egg decomposition is a separate task.
The touching pattern, stable unions, weight sums and dual bounds here
are actual finite constructions. No Reed--Seymour bound is assumed.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Same-coloured pieces have a stable union of their actual yolks. -/
theorem stable_yolk_union (P : VertexPartition V) (w : V → ℝ)
    (hEgg : ∀ i : P.parts, IsEgg G w i.val) {p : ℕ}
    (c : (touchingGraph (G := G) P).Coloring (Fin p)) (j : Fin p) :
    G.IsIndepSet ((Finset.univ.filter (fun i => c i = j)).biUnion
      (fun i => (hEgg i).yolk) : Set V) := by
  intro x hx y hy hxy hadj
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨k, hk, hyk⟩ := Finset.mem_biUnion.mp hy
  by_cases hik : i = k
  · subst k
    exact (hEgg i).yolk_independent hxi hyk hxy hadj
  · have hedge : (touchingGraph (G := G) P).Adj i k :=
      ⟨hik, x, (hEgg i).yolk_subset hxi, y, (hEgg k).yolk_subset hyk, hadj⟩
    exact c.valid hedge ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)

/-- The source colour-class bound, with the denominators cleared. -/
theorem dual_total_le_of_egg_partition (P : VertexPartition V)
    (d : FractionalDualWeights G) (hEgg : ∀ i : P.parts, IsEgg G d.weight i.val)
    {p : ℕ} (c : (touchingGraph (G := G) P).Coloring (Fin p)) :
    d.total ≤ 2 * (p : ℝ) := by
  let Y : P.parts → Finset V := fun i => (hEgg i).yolk
  have hdisj : Pairwise (fun i k : P.parts => Disjoint (Y i) (Y k)) := by
    intro i k hik
    exact (P.disjoint i.property k.property (fun he => hik (Subtype.ext he))).mono
      (hEgg i).yolk_subset (hEgg k).yolk_subset
  have hclass (j : Fin p) :
      (∑ i ∈ Finset.univ.filter (fun i : P.parts => c i = j), vertexWeight d.weight (Y i)) ≤ 1 := by
    have hu := d.independent_sum_le
      ((Finset.univ.filter (fun i : P.parts => c i = j)).biUnion Y)
      (stable_yolk_union P d.weight hEgg c j)
    rw [Finset.sum_biUnion (fun i _ k _ hik => hdisj hik)] at hu
    exact hu
  have hY : (∑ i : P.parts, vertexWeight d.weight (Y i)) ≤ (p : ℝ) := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) => hclass j)
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) ] at hsum
    simpa using hsum
  calc
    d.total = ∑ i : P.parts, vertexWeight d.weight i.val := (sum_part_weights P d.weight).symm
    _ ≤ ∑ i : P.parts, 2 * vertexWeight d.weight (Y i) :=
      Finset.sum_le_sum (fun i _ => (hEgg i).yolk_weight)
    _ = 2 * ∑ i : P.parts, vertexWeight d.weight (Y i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (p : ℝ) := mul_le_mul_of_nonneg_left hY (by norm_num)

end HadwigerConstant.ReedSeymour
