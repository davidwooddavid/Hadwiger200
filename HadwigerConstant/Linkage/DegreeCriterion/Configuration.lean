import HadwigerConstant.Linkage.DegreeCriterion.TwoEdgePartial
import HadwigerConstant.Knitting.LRYBase

/-! # Actual maximum-matching and spare-vertex configurations in KKY -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V} {U : Finset (Fin k)}

/-- The covered pair set is fixed. All exchanges in KKY Lemmas3.2/3.3
preserve it, except augmentations that contradict matching maximality. -/
structure Configuration (G : SimpleGraph V) (ends : Fin k → Bool → V) (U : Finset (Fin k)) where
  linkage : ThomasWollan.Partial G ends 2
  minimum : linkage.IsMinimum
  unresolved : ∀ i, linkage.route i = none ↔ i ∈ U
  aux : U × Bool → V
  aux_injective : Function.Injective aux
  aux_outside : ∀ a, aux a ∉ linkage.vertices

namespace Configuration

noncomputable def assigned (C : Configuration G ends U) : Finset V := Finset.univ.image C.aux
noncomputable def occupied (C : Configuration G ends U) : Finset V := C.linkage.vertices ∪ C.assigned
noncomputable def endpointScore (C : Configuration G ends U) : ℕ :=
  (Finset.univ.filter (fun a : U × Bool => G.Adj (ends a.1.val a.2) (C.aux a))).card
noncomputable def pairScore (C : Configuration G ends U) : ℕ :=
  (Finset.univ.filter (fun i : U => G.Adj (C.aux (i, false)) (C.aux (i, true)))).card

def Good (C : Configuration G ends U) : Prop := ∀ a : U × Bool, G.Adj (ends a.1.val a.2) (C.aux a)
def EndpointMaximum (C : Configuration G ends U) : Prop := ∀ D : Configuration G ends U, D.endpointScore ≤ C.endpointScore
def PairMaximum (C : Configuration G ends U) : Prop :=
  C.Good ∧ ∀ D : Configuration G ends U, D.Good → D.pairScore ≤ C.pairScore

lemma endpointScore_le (C : Configuration G ends U) : C.endpointScore ≤ 2 * U.card := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp [mul_comm])

lemma pairScore_le (C : Configuration G ends U) : C.pairScore ≤ U.card := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

lemma aux_not_terminal (C : Configuration G ends U) (a : U × Bool) (i : Fin k) (b : Bool) :
    C.aux a ≠ ends i b := fun h => C.aux_outside a (h.symm ▸ C.linkage.endpoint_mem i b)

lemma aux_not_pairEnds (C : Configuration G ends U) (a : U × Bool) : C.aux a ∉ Graph.pairEnds ends := by
  intro h
  obtain ⟨i, h | h⟩ := (Graph.mem_pairEnds_iff ends (C.aux a)).mp h
  · exact C.aux_not_terminal a i false h
  · exact C.aux_not_terminal a i true h

lemma assigned_disjoint_partial (C : Configuration G ends U) : Disjoint C.assigned C.linkage.vertices := by
  apply Finset.disjoint_left.mpr
  intro x hx hxP
  obtain ⟨a, _, hax⟩ := Finset.mem_image.mp hx
  exact C.aux_outside a (hax.symm ▸ hxP)

lemma assigned_card (C : Configuration G ends U) : C.assigned.card = 2 * U.card := by
  rw [assigned, Finset.card_image_of_injective _ C.aux_injective, Finset.card_univ]
  simp [mul_comm]

lemma unresolved_card (C : Configuration G ends U) : U.card + C.linkage.resolvedCount = k := by
  have heq : U = unresolvedIndices C.linkage := by
    ext i
    rw [mem_unresolvedIndices, C.unresolved]
  have hc := congrArg Finset.card heq
  rw [hc]
  have hh := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) C.linkage.resolved
  rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hh
  exact hh

lemma occupied_card (C : Configuration G ends U)
    (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true)) :
    C.occupied.card = 4 * k - C.linkage.resolvedCount := by
  have hc := C.unresolved_card
  have hp := two_edge_order hinj hNonAdj C.linkage
  have hocc : C.occupied.card = C.linkage.order + 2 * U.card := by
    rw [occupied, Finset.card_union_of_disjoint C.assigned_disjoint_partial.symm, C.assigned_card]
    rfl
  omega

/-- The first actual bounded extremum in the primary proof. -/
theorem exists_endpoint_maximum (h : Nonempty (Configuration G ends U)) :
    ∃ C : Configuration G ends U, C.EndpointMaximum :=
  Knitting.LRY.exists_nat_maximum endpointScore (2 * U.card) h endpointScore_le

/-- The second actual bounded extremum, once the first exchange lemma
has supplied a configuration with every assigned endpoint edge. -/
theorem exists_pair_maximum (h : ∃ C : Configuration G ends U, C.Good) :
    ∃ C : Configuration G ends U, C.PairMaximum := by
  let T := {C : Configuration G ends U // C.Good}
  have hT : Nonempty T := by obtain ⟨C, hC⟩ := h; exact ⟨⟨C, hC⟩⟩
  obtain ⟨C, hC⟩ := Knitting.LRY.exists_nat_maximum (fun C : T => C.val.pairScore) U.card hT
    (fun C => C.val.pairScore_le)
  exact ⟨C.val, C.property, fun D hD => hC ⟨D, hD⟩⟩

end Configuration

variable [Fintype V]

/-- The source room count produces the initial actual configuration. -/
theorem exists_configuration (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (hcond : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree)
    (L : ThomasWollan.Partial G ends 2) (hL : L.IsMinimum) :
    Nonempty (Configuration G ends (unresolvedIndices L)) := by
  obtain ⟨f, hf, hout⟩ := exists_auxiliary_assignment hinj hNonAdj hcond L hL
  exact ⟨⟨L, hL, fun i => (mem_unresolvedIndices L i).symm, f, hf, hout⟩⟩

end HadwigerConstant.Linkage.DegreeCriterion
