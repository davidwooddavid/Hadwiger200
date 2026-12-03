import HadwigerConstant.ReedSeymour.PartWalkClosure

/-!
# The source minimal connected transversal and its separating vertices

Reed--Seymour Section2 chooses a minimal connected set meeting every
N_i. Every component after deletion of a vertex misses some N_i.
When the target cycle lies in that component plus the deleted vertex,
every N_i--cycle walk must contain that vertex.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} (N : I → Finset V)

def ConnectedTransversal (U : Finset V) : Prop :=
  (G.induce (U : Set V)).Connected ∧ ∀ i, ∃ v ∈ U, v ∈ N i

def IsMinimumTransversal (U : Finset V) : Prop :=
  ConnectedTransversal (G := G) N U ∧
    ∀ Z ⊆ U, ConnectedTransversal (G := G) N Z → U.card ≤ Z.card

theorem exists_minimum_transversal (X : Finset V)
    (hX : ConnectedTransversal (G := G) N X) :
    ∃ U ⊆ X, IsMinimumTransversal (G := G) N U := by
  let S := X.powerset.filter (ConnectedTransversal (G := G) N)
  have hS : S.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.Subset.refl _), hX⟩⟩
  obtain ⟨U, hU, hmin⟩ := S.exists_min_image Finset.card hS
  have hUX : U ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  refine ⟨U, hUX, (Finset.mem_filter.mp hU).2, ?_⟩
  intro Z hZU hZ
  exact hmin Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hZU.trans hUX), hZ⟩)

theorem minimum_transversal_component_misses {U : Finset V}
    (hU : IsMinimumTransversal (G := G) N U) (v : V) (hv : v ∈ U)
    (C : (inducedComponentPartition G (U.erase v)).parts) :
    ∃ i : I, Disjoint C.val (N i) := by
  by_contra! h
  have hC : ConnectedTransversal (G := G) N C.val :=
    ⟨inducedComponentPartition_connected G _ C, fun i => Finset.not_disjoint_iff.mp (h i)⟩
  have hsub := (inducedComponentPartition G (U.erase v)).subset C.property
  have hmin := hU.2 C.val (hsub.trans (Finset.erase_subset _ _)) hC
  have hc := Finset.card_le_card hsub
  have hlt := Finset.card_lt_card (Finset.erase_ssubset hv)
  omega

theorem minimum_transversal_separator {U T : Finset V}
    (hU : IsMinimumTransversal (G := G) N U) (v : V) (hv : v ∈ U)
    (C : (inducedComponentPartition G (U.erase v)).parts)
    (hT : T ⊆ insert v C.val) :
    ∃ i : I, ∀ {a b : V} (p : G.Walk a b), a ∈ N i → b ∈ T →
      (∀ x ∈ p.support, x ∈ U) → v ∈ p.support := by
  obtain ⟨i, hi⟩ := minimum_transversal_component_misses N hU v hv C
  refine ⟨i, ?_⟩
  intro a b p ha hb hp
  by_contra hav
  have hbC : b ∈ C.val := by
    rcases Finset.mem_insert.mp (hT hb) with he | h
    · exact (hav (he ▸ p.end_mem_support)).elim
    · exact h
  have hrev : ∀ x ∈ p.reverse.support, x ∈ U.erase v := by
    intro x hx
    have hxP : x ∈ p.support := by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hx
    exact Finset.mem_erase.mpr ⟨fun he => hav (he ▸ hxP), hp x hxP⟩
  have haC := part_walk_closed (inducedComponentPartition G (U.erase v))
    (inducedComponentPartition_anticomplete G (U.erase v)) C p.reverse hrev hbC
  exact Finset.disjoint_left.mp hi haC ha

end HadwigerConstant.ReedSeymour
