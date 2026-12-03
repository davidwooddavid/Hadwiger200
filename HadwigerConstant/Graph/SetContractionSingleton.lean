import HadwigerConstant.Graph.SetContraction
import HadwigerConstant.Graph.IncidentEdges

/-!
# Singleton contraction and invariant edge counts

Contracting a singleton only changes its name to the contracted marker.
The explicit graph isomorphism proves zero contraction loss, which is
why a sufficiently heavy singleton is eligible in the weighted process.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V}

/-- The contracted marker names the original singleton vertex. -/
noncomputable def contractSingletonEquiv (a : V) : Option {x : V // x ∉ ({a} : Finset V)} ≃ V where
  toFun x := match x with
    | none => a
    | some v => v.val
  invFun x := if h : x = a then none else some ⟨x, by simpa only [Finset.mem_singleton] using h⟩
  left_inv x := by
    cases x with
    | none => simp
    | some v =>
      have hv : v.val ≠ a := by simpa only [Finset.mem_singleton] using v.property
      simp only [dif_neg hv]
  right_inv x := by
    dsimp only
    split_ifs with hx
    · exact hx.symm
    · rfl

/-- The singleton contraction is the same actual graph up to its new vertex name. -/
noncomputable def contractSingletonIso (G : SimpleGraph V) (a : V) : contractSet G {a} ≃g G where
  toEquiv := contractSingletonEquiv a
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [contractSet, contractSingletonEquiv]

variable [Fintype V] [Fintype W]

/-- The edge-set bijection of a graph isomorphism preserves the paper's edge count. -/
lemma edgeCount_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : edgeCount G = edgeCount H := by
  rw [edgeCount_eq_nat_card_edgeSet, edgeCount_eq_nat_card_edgeSet]
  exact Nat.card_congr e.mapEdgeSet

omit [Fintype W] in
lemma setContractionLoss_singleton (v : V) : setContractionLoss G {v} = 0 := by
  have he := edgeCount_iso (contractSingletonIso G v)
  unfold setContractionLoss
  rw [he]
  exact sub_self _

end HadwigerConstant.Graph
