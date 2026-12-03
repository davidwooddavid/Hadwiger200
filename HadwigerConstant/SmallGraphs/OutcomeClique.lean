import HadwigerConstant.SmallGraphs.StagePlanes
import HadwigerConstant.SmallGraphs.PlaneLabels
import HadwigerConstant.SmallGraphs.LineMinorAssembly
import HadwigerConstant.SmallGraphs.ComplementKnitting
import HadwigerConstant.SmallGraphs.PrivateSets

/-! # The actual successful private/complement outcome gives a K_t minor -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Knitting Arithmetic.SmallGraphStageParameters Arithmetic.SmallGraphConcentration
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical BigOperators
noncomputable section
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The complete deterministic construction in the second half of
sg:thinning, using the actual finite-field plane at the actual stage. -/
theorem clique_minor_of_private_complement {t : ℕ}
    (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ)) (j : ℕ)
    (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t)
    (H : Finset V) (W : Fin (stageQ j) → Finset V) (seeds : Seeds V (stageQ j))
    (hPrivate : ∀ i, HasCliqueMinor
      (G.induce ((privateSet H W seeds i : Finset V) : Set V)) ((stageD j + 1) * stageNu j t))
    (hDegree : ∀ v ∈ H, stageEta j * stageK j t ≤
      (((H \ Finset.univ.biUnion W).filter (G.Adj v)).card : ℝ))
    (hConnected : VertexConnected
      (G.induce ((H \ Finset.univ.biUnion W : Finset V) : Set V)) (stageK j t / 5)) :
    HasCliqueMinor G t := by
  let Point := SmallGraphPlanes.Point j
  let P := stagePlane j
  have hPointCount : Fintype.card Point = stageQ j := stagePlane_card j
  have hPointPos : 0 < Fintype.card Point := by
    rw [hPointCount]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_stageQ j)
  have hPointT : Fintype.card Point ≤ t := by
    rw [hPointCount]
    exact_mod_cast stageQ_le_t ht hu j hr
  obtain ⟨B₀⟩ := exists_pointAssignment Point t hPointPos hPointT
  have hNu : Nat.ceil ((t : ℝ) / Fintype.card Point) = stageNu j t := by
    rw [hPointCount]
    rfl
  let B : PointAssignment Point t (stageNu j t) := hNu ▸ B₀
  let e : Point ≃ Fin (stageQ j) := (Fintype.equivFin Point).trans (finCongr hPointCount)
  let A := B.lineLabels P
  let T := fun l : Point => privateSet H W seeds (e l)
  let S := H \ Finset.univ.biUnion W
  have hT : Pairwise fun l m => Disjoint (T l) (T m) := by
    intro l m hlm
    exact privateSet_disjoint H W seeds (fun h => hlm (e.injective h))
  have hOut : ∀ l x, x ∈ T l → x ∉ S := by
    intro l x hx hxS
    have hxW := (Finset.mem_inter.mp (privateSet_subset H W seeds (e l) hx)).2
    exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_biUnion.mpr ⟨e l, Finset.mem_univ _, hxW⟩)
  have hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) ((stageD j + 1) * stageNu j t) :=
    fun l => hPrivate (e l)
  have hSize : ∀ l, (A l).card ≤ (stageD j + 1) * stageNu j t := B.lineLabels_bound P
  have hPair : ∀ a b : Fin t, a ≠ b → ∃ l, a ∈ A l ∧ b ∈ A l :=
    fun a b _ => B.pair_coverage P a b
  have hOccurrences : ∀ a, (Finset.univ.filter (fun l => a ∈ A l)).card = stageD j + 1 :=
    B.label_occurrences P
  have hTotal : (∑ l, (A l).card) ≤ stageAnchorCount j t := by
    exact (B.total_lineLabels P).le
  have hNeighbours : ∀ l x, x ∈ T l → stageAnchorCount j t ≤ (S.filter (G.Adj x)).card := by
    intro l x hx
    have hxH := (Finset.mem_inter.mp (privateSet_subset H W seeds (e l) hx)).1
    exact complement_anchor_neighbours G ht hu j hr H (Finset.univ.biUnion W) hDegree x hxH
  have hUniversal := complement_universal G ht hu j hr H (Finset.univ.biUnion W) hDegree hConnected
  exact line_minor_assembly S T A hT hOut hMinor hSize hPair
    (by have h := stageD_pos j; omega) hOccurrences hTotal hNeighbours hUniversal

end
end HadwigerConstant.SmallGraphs
