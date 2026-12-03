import HadwigerConstant.Linkage.DegreeCriterion.CommonPartial

/-! # Exact support order and actual spare allocation for KKY partial linkages -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V}

lemma two_edge_route_length (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (L : ThomasWollan.Partial G ends 2) (i : Fin k) (p : GraphPath G) (hp : L.route i = some p) :
    p.length = 2 := by
  have hle := L.length i p hp
  have hzero : p.length ≠ 0 := by
    intro hz
    have he : p.start = p.finish := p.walk.eq_of_length_eq_zero hz
    rw [L.start i p hp, L.finish i p hp] at he
    have hb : false = true := congrArg (fun z : Fin k × Bool => z.2) (@hinj (i, false) (i, true) he)
    cases hb
  have hone : p.length ≠ 1 := by
    intro h1
    have hadj : G.Adj p.start p.finish := p.walk.adj_of_length_eq_one h1
    rw [L.start i p hp, L.finish i p hp] at hadj
    exact hNonAdj i hadj
  omega

lemma route_none_iff_not_resolved (L : ThomasWollan.Partial G ends 2) (i : Fin k) :
    L.route i = none ↔ i ∉ L.resolved := by
  cases hp : L.route i <;> simp [ThomasWollan.Partial.resolved, hp]

lemma two_edge_order (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true)) (L : ThomasWollan.Partial G ends 2) :
    L.order = 2 * k + L.resolvedCount := by
  have hpair (i : Fin k) : ({ends i false, ends i true} : Finset V).card = 2 := by
    apply Finset.card_pair
    intro he
    have hb : false = true := congrArg (fun z : Fin k × Bool => z.2) (@hinj (i, false) (i, true) he)
    cases hb
  have hbranch (i : Fin k) : (L.branch i).card = 2 + if i ∈ L.resolved then 1 else 0 := by
    cases hp : L.route i with
    | none => simp [ThomasWollan.Partial.branch, ThomasWollan.routeSupport, hp, ThomasWollan.Partial.resolved, hpair]
    | some p =>
      rw [ThomasWollan.Partial.branch_some i p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
        SimpleGraph.Walk.length_support]
      change p.length + 1 = _
      rw [two_edge_route_length hinj hNonAdj L i p hp]
      simp [ThomasWollan.Partial.resolved, hp]
  rw [L.order_eq_sum]
  simp_rw [hbranch]
  rw [Finset.sum_add_distrib]
  simp [ThomasWollan.Partial.resolvedCount, mul_comm]

noncomputable def unresolvedIndices (L : ThomasWollan.Partial G ends 2) : Finset (Fin k) :=
  Finset.univ \ L.resolved

lemma mem_unresolvedIndices (L : ThomasWollan.Partial G ends 2) (i : Fin k) :
    i ∈ unresolvedIndices L ↔ L.route i = none := by
  simpa only [unresolvedIndices, Finset.mem_sdiff, Finset.mem_univ, true_and] using
    (route_none_iff_not_resolved L i).symm

variable [Fintype V]

/-- The exact unused-vertex count provides the source's two distinct
assigned vertices for each unresolved prescribed pair. -/
theorem exists_auxiliary_assignment (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (hcond : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree)
    (L : ThomasWollan.Partial G ends 2) (hL : L.IsMinimum) :
    ∃ f : (unresolvedIndices L) × Bool → V, Function.Injective f ∧ ∀ a, f a ∉ L.vertices := by
  let U := unresolvedIndices L
  let T : Finset V := Finset.univ \ L.vertices
  have horder := two_edge_order hinj hNonAdj L
  have hroom := minimum_partial_room hinj hNonAdj hcond L hL
  have hUc : U.card + L.resolvedCount = k := by
    have hh := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) L.resolved
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hh
    exact hh
  have hTc : T.card + L.order = Fintype.card V := by
    have hh := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) L.vertices
    rw [Finset.univ_inter, Finset.card_univ] at hh
    exact hh
  have hcard : Fintype.card (U × Bool) ≤ Fintype.card T := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun a => (e a).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro a
  exact (Finset.mem_sdiff.mp (e a).property).2

end HadwigerConstant.Linkage.DegreeCriterion
