import HadwigerConstant.ReedSeymour.CycleSeparators
import HadwigerConstant.ReedSeymour.ArmJoining
import HadwigerConstant.ReedSeymour.BipartiteEgg
import HadwigerConstant.ReedSeymour.Parity

/-!
# The minimal connected transversal is a bipartite egg

This is the odd-cycle contradiction in Reed--Seymour Section2. Its only
structural premise is exactly source Claim(1), expressed as EvenConnectors.
Separating indices, minimum arms, their induced union, parity and the
actual bipartition are proved rather than supplied as certificates.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} {N : I → Finset V} {U X : Finset V}

theorem minimum_transversal_no_odd_cycle (hU : IsMinimumTransversal (G := G) N U)
    (hUX : U ⊆ X) (hEven : EvenConnectors G X N)
    {a : V} (c : G.Walk a a) (hc : c.IsCycle) (hCU : ∀ x ∈ c.support, x ∈ U) :
    ¬ Odd c.length := by
  intro hOdd
  obtain ⟨arms, hArms⟩ := exists_indexed_cycle_arms hU c hc hCU
  let colour : V → Fin 2 := fun z =>
    if hz : z ∈ c.support.toFinset then
      ⟨(arms ⟨z, hz⟩).length % 2, Nat.mod_lt _ (by norm_num)⟩ else 0
  obtain ⟨k, hk, hcolour⟩ := odd_closed_walk_equal_adjacent c hOdd colour
  let v : CycleVertices c := ⟨c.getVert k, List.mem_toFinset.mpr (c.getVert_mem_support k)⟩
  let w : CycleVertices c := ⟨c.getVert (k + 1), List.mem_toFinset.mpr (c.getVert_mem_support (k + 1))⟩
  let p := arms v
  let q := arms w
  have hp := (hArms v).1
  have hq := (hArms w).1
  have hpf : p.finish = v.val := (hArms v).2
  have hqf : q.finish = w.val := (hArms w).2
  have hEdge0 : G.Adj v.val w.val := c.adj_getVert_succ hk
  have hvw : v ≠ w := fun he => hEdge0.ne (congrArg Subtype.val he)
  have hne : p.finish ≠ q.finish := by rw [hpf, hqf]; exact hEdge0.ne
  have hsepP : SeparatesSet G (U : Set V)
      (N (separatingIndex hU c hc hCU v) : Set V) (c.support.toFinset : Set V) p.finish := by
    intro x y r hx hy hr
    rw [hpf]
    exact separatingIndex_separates hU c hc hCU v r hx (List.mem_toFinset.mp hy) hr
  have hsepQ : SeparatesSet G (U : Set V)
      (N (separatingIndex hU c hc hCU w) : Set V) (c.support.toFinset : Set V) q.finish := by
    intro x y r hx hy hr
    rw [hqf]
    exact separatingIndex_separates hU c hc hCU w r hx (List.mem_toFinset.mp hy) hr
  have hPQ : Disjoint p.vertices q.vertices := shortest_arms_disjoint hp hq hsepP hne
  have hEdge : G.Adj p.finish q.finish := by rwa [hpf, hqf]
  let r := joinArms p q hPQ hEdge
  have hConnector : IsInducedConnector G X
      (N (separatingIndex hU c hc hCU v)) (N (separatingIndex hU c hc hCU w)) r :=
    joinArms_connector hp hq hUX hsepP hsepQ hne hPQ hEdge
  have hIndices : separatingIndex hU c hc hCU v ≠ separatingIndex hU c hc hCU w :=
    fun he => hvw (separatingIndex_injective hU c hc hCU he)
  have heven := hEven _ _ hIndices r hConnector
  have hparity : p.length % 2 = q.length % 2 := by
    have hvMem : c.getVert k ∈ c.support.toFinset := List.mem_toFinset.mpr (c.getVert_mem_support k)
    have hwMem : c.getVert (k + 1) ∈ c.support.toFinset :=
      List.mem_toFinset.mpr (c.getVert_mem_support (k + 1))
    have he := congrArg Fin.val hcolour
    simpa only [colour, dif_pos hvMem, dif_pos hwMem] using he
  have hlength : r.length = p.length + q.length + 1 := joinArms_length p q hPQ hEdge
  have hemod := Nat.even_iff.mp heven
  omega

theorem minimum_transversal_colorable_two (hU : IsMinimumTransversal (G := G) N U)
    (hUX : U ⊆ X) (hEven : EvenConnectors G X N) :
    (G.induce (U : Set V)).Colorable 2 := by
  apply colorable_two_of_no_odd_cycle
  intro a c hc hOdd
  let f : G.induce (U : Set V) →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  have hd : (c.map f).IsCycle := hc.map Subtype.val_injective
  have hworld : ∀ x ∈ (c.map f).support, x ∈ U := by
    intro x hx
    rw [SimpleGraph.Walk.support_map] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  have hOdd' : Odd (c.map f).length := by simpa only [SimpleGraph.Walk.length_map] using hOdd
  exact minimum_transversal_no_odd_cycle hU hUX hEven (c.map f) hd hworld hOdd'

theorem minimum_transversal_isEgg (hU : IsMinimumTransversal (G := G) N U)
    (hUX : U ⊆ X) (hEven : EvenConnectors G X N) (w : V → ℝ) : IsEgg G w U :=
  isEgg_of_colorable_two w U hU.1.1 (minimum_transversal_colorable_two hU hUX hEven)

/-- Exact source conclusion before the final partition refinement. -/
theorem exists_egg_transversal (hX : ConnectedTransversal (G := G) N X)
    (hEven : EvenConnectors G X N) (w : V → ℝ) :
    ∃ U ⊆ X, IsEgg G w U ∧ ∀ i, ∃ v ∈ U, v ∈ N i := by
  obtain ⟨U, hUX, hU⟩ := exists_minimum_transversal N X hX
  exact ⟨U, hUX, minimum_transversal_isEgg hU hUX hEven w, hU.1.2⟩

end HadwigerConstant.ReedSeymour
