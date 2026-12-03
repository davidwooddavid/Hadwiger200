import HadwigerConstant.Linkage.ExtremalConsequences
import HadwigerConstant.Linkage.ClosureEnds

/-! # The actual disjoint sets in the final Thomas--Wollan count -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial.ExtremalOwners
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L0 : Partial G ends bound} {i : Fin k}

lemma region_subset_T_closure (E : ExtremalOwners L0 i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    E.region ⊆ L0.sideClosure i true := by
  rw [← E.second_related.side_closure_eq hbound hinj horder hdegree true]
  exact E.second.restrictedClosure_subset i E.protectedSet

lemma protected_subset_T_closure (E : ExtremalOwners L0 i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    E.protectedSet ⊆ L0.sideClosure i true := by
  rw [← E.second_related.side_closure_eq hbound hinj horder hdegree true]
  exact (E.protected_in_T hbound hinj horder hdegree).trans (E.second.side_subset_closure i true)

lemma first_second_disjoint (E : ExtremalOwners L0 i) (hL : L0.IsOptimal i)
    (hsmall : (L0.side i false).card ≤ (L0.side i true).card) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    Disjoint (E.first.treacherousNeighbors i E.firstVertex) (E.second.treacherousNeighbors i E.secondVertex) := by
  apply Finset.disjoint_left.mpr
  intro u hu1 hu2
  have htr1 := mem_treacherousNeighbors.mp hu1
  have htr2 := mem_treacherousNeighbors.mp hu2
  exact E.secondRelated.treacherous_nonadjacent (E.first_optimal hL hbound hinj horder hdegree)
    (E.first_small hsmall hbound hinj horder hdegree) hbound hinj horder hdegree
    htr1 (Finset.mem_sdiff.mp E.secondSide).1 E.vertices_ne htr2.adjacent.symm

lemma first_third_disjoint {K : Partial G ends bound} {v : V} (E : ExtremalOwners L0 i)
    (hL : L0.IsOptimal i) (hsmall : (L0.side i false).card ≤ (L0.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (hK : ModuloRelated i E.protectedSet E.second K) (hv : v ∈ K.side i true \ E.protectedSet) :
    Disjoint (E.first.treacherousNeighbors i E.firstVertex) (K.treacherousNeighbors i v) := by
  apply Finset.disjoint_left.mpr
  intro u hu1 hu3
  have htr1 := mem_treacherousNeighbors.mp hu1
  have htr3 := mem_treacherousNeighbors.mp hu3
  have hvv1 : v ≠ E.firstVertex := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert.mpr (Or.inl h))
  exact (E.first_to_protected hK).treacherous_nonadjacent (E.first_optimal hL hbound hinj horder hdegree)
    (E.first_small hsmall hbound hinj horder hdegree) hbound hinj horder hdegree
    htr1 (Finset.mem_sdiff.mp hv).1 hvv1 htr3.adjacent.symm

lemma second_third_disjoint {K : Partial G ends bound} {v : V} (E : ExtremalOwners L0 i)
    (hL : L0.IsOptimal i) (hsmall : (L0.side i false).card ≤ (L0.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (hK : ModuloRelated i E.protectedSet E.second K) (hv : v ∈ K.side i true \ E.protectedSet) :
    Disjoint (E.second.treacherousNeighbors i E.secondVertex) (K.treacherousNeighbors i v) := by
  apply Finset.disjoint_left.mpr
  intro u hu2 hu3
  have htr2 := mem_treacherousNeighbors.mp hu2
  have htr3 := mem_treacherousNeighbors.mp hu3
  have hKv2 : ModuloRelated i {E.secondVertex} E.second K := hK.mono (by simp [protectedSet])
  have hvv2 : v ≠ E.secondVertex := fun h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  exact hKv2.treacherous_nonadjacent (E.second_optimal hL hbound hinj horder hdegree)
    (E.second_small hsmall hbound hinj horder hdegree) hbound hinj horder hdegree
    htr2 (Finset.mem_sdiff.mp hv).1 hvv2 htr3.adjacent.symm

lemma related_treacherous_disjoint_S {L : Partial G ends bound} {v : V}
    (hRelated : Related i L0 L) (hL : L0.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    Disjoint (L.treacherousNeighbors i v) (L0.sideClosure i false) := by
  apply Finset.disjoint_left.mpr
  intro u hu huS
  have htr := mem_treacherousNeighbors.mp hu
  have huSL : u ∈ L.sideClosure i false := (hRelated.side_closure_eq hbound hinj horder hdegree false).symm ▸ huS
  exact htr.not_in_S_closure (hRelated.target_minimum hL.minimum)
    (hRelated.target_unresolved hL.unresolved) hbound hinj horder hdegree huSL

end HadwigerConstant.Linkage.ThomasWollan.Partial.ExtremalOwners
