import HadwigerConstant.Nguyen.Restrictions
import HadwigerConstant.Nguyen.PartialExtensions

/-!
# Releasing a prescribed precolour

This is Nguyen Claim3.3. Deleting a precoloured vertex removes its k charge.
Its colour is forbidden at each uncoloured neighbour, increasing each of
those charges by at most one. A respecting colouring on the proper domain
then extends with the prescribed old colour.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

namespace Template

/-- The actual uncoloured neighbours charged when one precolour is released. -/
def releasedNeighbours (T : Template G C U) (v : V) : Finset V :=
  (U \ T.precoloured).filter (fun w => G.Adj v w)

/-- The old prescribed colour is forbidden only at actual neighbours. -/
def releasedForbidden (T : Template G C U) (v w : V) : Finset ℕ :=
  if G.Adj v w then insert (T.colour v) (T.forbidden w) else T.forbidden w

/-- Delete the old prescribed vertex and retain its colour as an actual
forbidden colour at each remaining uncoloured neighbour. -/
def release (T : Template G C U) (v : V) (hv : v ∈ T.precoloured) : Template G C (U.erase v) where
  precoloured := T.precoloured.erase v
  precoloured_subset := Finset.erase_subset_erase _ T.precoloured_subset
  colour := T.colour
  proper := T.proper.restrict (Finset.erase_subset _ _)
  forbidden := T.releasedForbidden v
  forbidden_subset := by
    intro w hw
    obtain ⟨hwE, hwS⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwv, hwU⟩ := Finset.mem_erase.mp hwE
    have hwold : w ∈ U \ T.precoloured := Finset.mem_sdiff.mpr ⟨hwU,
      fun h => hwS (Finset.mem_erase.mpr ⟨hwv, h⟩)⟩
    unfold releasedForbidden
    split_ifs
    · exact Finset.insert_subset (T.proper.1 v hv) (T.forbidden_subset w hwold)
    · exact T.forbidden_subset w hwold

/-- Every new uncoloured forbidden set still has at most k colours. -/
theorem release_forbidden_bound (T : Template G C U) (v : V) (hv : v ∈ T.precoloured)
    (k : ℕ) (hgood : T.Good k) :
    ∀ w ∈ U.erase v \ (T.release v hv).precoloured,
      ((T.release v hv).forbidden w).card ≤ k := by
  intro w hw
  obtain ⟨hwE, hwS⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hwv, hwU⟩ := Finset.mem_erase.mp hwE
  have hwold : w ∈ U \ T.precoloured := Finset.mem_sdiff.mpr ⟨hwU,
    fun h => hwS (Finset.mem_erase.mpr ⟨hwv, h⟩)⟩
  have hF := hgood w hwold
  change (T.releasedForbidden v w).card ≤ k
  unfold releasedForbidden
  split_ifs
  · have hi := Finset.card_insert_le (T.colour v) (T.forbidden w)
    omega
  · omega

/-- The exact cost comparison in Claim3.3, with no signed natural subtraction. -/
theorem release_cost (T : Template G C U) (v : V) (hv : v ∈ T.precoloured) (k : ℕ) :
    (T.release v hv).cost k + k ≤ T.cost k + (T.releasedNeighbours v).card := by
  have hNsubset : T.releasedNeighbours v ⊆ U.erase v := by
    intro w hw
    obtain ⟨hwout, hAdj⟩ := Finset.mem_filter.mp hw
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hwout).2 (h ▸ hv)
    exact Finset.mem_erase.mpr ⟨hwv, (Finset.mem_sdiff.mp hwout).1⟩
  have hpoint (w : V) (hw : w ∈ U.erase v) :
      vertexCost k (T.release v hv).precoloured (T.release v hv).forbidden w ≤
        vertexCost k T.precoloured T.forbidden w + if w ∈ T.releasedNeighbours v then 1 else 0 := by
    obtain ⟨hwv, hwU⟩ := Finset.mem_erase.mp hw
    by_cases hwS : w ∈ T.precoloured
    · simp [release, vertexCost, hwv, hwS, releasedNeighbours]
    · by_cases hAdj : G.Adj v w
      · simpa [release, vertexCost, hwv, hwS, releasedForbidden, hAdj,
          releasedNeighbours, hwU] using Finset.card_insert_le (T.colour v) (T.forbidden w)
      · simp [release, vertexCost, hwv, hwS, releasedForbidden, hAdj, releasedNeighbours]
  have hsum := Finset.sum_le_sum (fun w hw => hpoint w hw)
  rw [Finset.sum_add_distrib] at hsum
  have hindicator : (∑ w ∈ U.erase v, if w ∈ T.releasedNeighbours v then (1 : ℕ) else 0) =
      (T.releasedNeighbours v).card := by
    simp [Finset.inter_eq_right.mpr hNsubset]
  rw [hindicator] at hsum
  change (T.release v hv).cost k ≤ Extraction.cost k T.precoloured T.forbidden (U.erase v) +
    (T.releasedNeighbours v).card at hsum
  have herase := Finset.sum_erase_add U (vertexCost k T.precoloured T.forbidden)
    (T.precoloured_subset hv)
  change Extraction.cost k T.precoloured T.forbidden (U.erase v) +
    vertexCost k T.precoloured T.forbidden v = T.cost k at herase
  rw [vertexCost, if_pos hv] at herase
  omega

/-- Any respecting colouring of the released template extends with the
prescribed original colour and respects the entire original template. -/
theorem respects_of_release (T : Template G C U) (v : V) (hv : v ∈ T.precoloured)
    (g : V → ℕ) (hg : (T.release v hv).Respects g) :
    ∃ f : V → ℕ, T.Respects f := by
  have hvU := T.precoloured_subset hv
  have hsafe : ∀ w ∈ U.erase v, G.Adj v w → T.colour v ≠ g w := by
    intro w hw hAdj
    obtain ⟨hwv, hwU⟩ := Finset.mem_erase.mp hw
    by_cases hwS : w ∈ T.precoloured
    · have hwpre : w ∈ (T.release v hv).precoloured := Finset.mem_erase.mpr ⟨hwv, hwS⟩
      rw [hg.2.1 w hwpre]
      exact T.proper.2 v hv w hwS hAdj
    · have hwout : w ∈ U.erase v \ (T.release v hv).precoloured :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hwU⟩,
          fun h => hwS (Finset.mem_erase.mp h).2⟩
      intro heq
      have hnot := hg.2.2 w hwout
      apply hnot
      change g w ∈ T.releasedForbidden v w
      rw [releasedForbidden, if_pos hAdj, ← heq]
      exact Finset.mem_insert_self _ _
  obtain ⟨hf, hold⟩ := partial_insert_neighbour_safe hg.1 v (Finset.notMem_erase v U)
    (T.colour v) (T.proper.1 v hv) hsafe
  rw [Finset.insert_erase hvU] at hf
  refine ⟨Function.update g v (T.colour v), hf, ?_, ?_⟩
  · intro w hw
    by_cases hwv : w = v
    · subst w
      exact Function.update_self _ _ _
    · have hwE : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hwv, T.precoloured_subset hw⟩
      exact (hold w hwE).trans (hg.2.1 w (Finset.mem_erase.mpr ⟨hwv, hw⟩))
  · intro w hw
    have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hv)
    have hwE : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hwv, (Finset.mem_sdiff.mp hw).1⟩
    rw [hold w hwE]
    have hnot := hg.2.2 w (Finset.mem_sdiff.mpr ⟨hwE,
      fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_erase.mp h).2⟩)
    intro hbad
    apply hnot
    change g w ∈ T.releasedForbidden v w
    unfold releasedForbidden
    split_ifs
    · exact Finset.mem_insert_of_mem hbad
    · exact hbad

end Template

/-- Nguyen Claim3.3 for the exact original precoloured vertex and actual
uncoloured neighbour set. -/
theorem precoloured_uncoloured_degree_gt (T : Template G C U) (k : ℕ)
    (hT : T.Witness k) (hgood : T.Good k) (hmin : MinimallyInextensible G C k U)
    (v : V) (hv : v ∈ T.precoloured) : k < (T.releasedNeighbours v).card := by
  by_contra hn
  have hsmall : (T.releasedNeighbours v).card ≤ k := Nat.le_of_not_gt hn
  have hcost := T.release_cost v hv k
  have hbudget := hT.1
  have hcost' : (T.release v hv).cost k < 2 * k ^ 2 := by omega
  have herase : U.erase v ⊂ U := Finset.erase_ssubset (T.precoloured_subset hv)
  obtain ⟨g, hg⟩ := respects_of_not_inextensible k (T.release v hv) (hmin.2 _ herase)
    hcost' (T.release_forbidden_bound v hv k hgood)
  exact hT.2.2 (T.respects_of_release v hv g hg)

end

end HadwigerConstant.Nguyen
