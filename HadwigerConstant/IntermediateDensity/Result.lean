import HadwigerConstant.IntermediateDensity.MinorSetup
import HadwigerConstant.IntermediateDensity.FinalParameters
import HadwigerConstant.IntermediateDensity.PartitionResult
import HadwigerConstant.IntermediateDensity.SuitableFamily
import HadwigerConstant.Colouring.FinalAssembly

/-!
# The exact90t intermediate-density theorem

This composes the actual controlled-order minor, the literal uniform
partition, the native disjoint-block first moment and the actual
component/reserve clique model. Every cited probability and graph
construction has been proved. The final declaration gives exactly
the contrapositive input required by the paper's uniformisation.
-/

namespace HadwigerConstant.IntermediateDensity
open Graph Probability
open Arithmetic.IntermediateDensity
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 2000000

/-- Paper final:intermediate-density, with its exact full logarithmic range. -/
theorem clique_minor_of_density_ninety (G : SimpleGraph V) (t : ℕ)
    (hlogLower : 11 ≤ Real.log (t : ℝ)) (hlogUpper : Real.log (t : ℝ) ≤ 1000)
    (hdensity : 90*(t : ℝ) ≤ density G) : HasCliqueMinor G t := by
  have ht : 1 ≤ t := by
    by_contra hn
    have hz : t = 0 := by omega
    subst t
    norm_num at hlogLower
  have htPos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htExp : Real.exp 11 ≤ (t : ℝ) := (Real.le_log_iff_exp_le htPos).mp hlogLower
  obtain ⟨W,instW,H,⟨M⟩,hW,hn,hupper,hdegree⟩ := exists_intermediate_minor G t ht hdensity
  letI : Fintype W := instW
  letI : Nonempty W := hW
  letI : DecidableEq W := Classical.decEq W
  obtain ⟨S,hS,hSDegree,hSCommon⟩ := exists_intermediate_partition H t htExp hn hupper hdegree
  let r := rowOf (Fintype.card W) t
  obtain ⟨hCapacity,hOrder⟩ := partition_block_capacity (Fintype.card W) t htExp hn
  have hScard : Fintype.card (S : Set W) = S.card := by
    rw [← Set.toFinset_card]
    simp
  have hcard : blockCount t*rowB r ≤ Fintype.card (S : Set W) := by
    rw [hScard,hS]
    exact hCapacity
  have hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card (S : Set W) := by
    rw [hScard,hS]
    exact hOrder
  have hMin : MinDegreeProportion (H.induce (S : Set W)) (rowP r) := by
    intro v
    have he : (Finset.univ.filter ((H.induce (S : Set W)).Adj v)).card =
        (H.induce (S : Set W)).degree v := by
      rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
    convert hSDegree v using 1
    · rw [hScard]
    · exact_mod_cast he
  have hClique : HasCliqueMinor H t := clique_minor_from_partition H t r htExp hlogUpper S Sᶜ
    (disjoint_compl_right) hcard hN hMin (by
      intro v _ w _ hvw
      have hc : 5*t < (commonNeighbours H v w ∩ Sᶜ).card := by
        exact_mod_cast hSCommon v w hvw
      simpa only [Finset.inter_comm] using hc)
  exact M.hasCliqueMinor hClique

end
end HadwigerConstant.IntermediateDensity

namespace HadwigerConstant.Colouring
open Graph
universe u

/-- The exact unconditional intermediate-density input in the final proof. -/
theorem intermediateDensity_verified : IntermediateDensityInput.{u} := by
  intro V _ G t hlo hhi _hV hno
  by_contra hn
  exact hno (IntermediateDensity.clique_minor_of_density_ninety G t hlo hhi (le_of_not_gt hn))

end HadwigerConstant.Colouring
