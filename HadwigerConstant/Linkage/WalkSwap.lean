import HadwigerConstant.Linkage.RouteReplacement
import HadwigerConstant.Linkage.PartialSwap
import HadwigerConstant.Linkage.FlipInverse

/-! # Literal resolved/unresolved walk exchanges for TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- The admissibility condition for exchanging a resolved path j for an
unresolved pair i. Old-linkage vertices of the new walk are its own ends
or internal vertices of the deleted path. -/
def SwapClean (L : Partial G ends bound) (i j : Fin k)
    (w : G.Walk (ends i false) (ends i true)) : Prop :=
  ∀ x ∈ w.support, x ∈ L.vertices → x = ends i false ∨ x = ends i true ∨
    (x ∈ L.branch j ∧ x ≠ ends j false ∧ x ≠ ends j true)

lemma SwapClean.avoids_unresolve {i j : Fin k} {w : G.Walk (ends i false) (ends i true)}
    (hclean : L.SwapClean i j w) (l : Fin k) (hli : l ≠ i) :
    Disjoint w.support.toFinset ((L.unresolve j).branch l) := by
  apply Finset.disjoint_left.mpr
  intro x hxw hxB
  have hxOld : x ∈ L.branch l := by
    by_cases hlj : l = j
    · subst l
      rw [unresolve_branch_self] at hxB
      rcases Finset.mem_insert.mp hxB with h | h
      · exact h ▸ L.endpoint_mem_branch j false
      · exact Finset.mem_singleton.mp h ▸ L.endpoint_mem_branch j true
    · rwa [unresolve_branch_other L j l hlj] at hxB
  have hxL : x ∈ L.vertices := Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hxOld⟩
  rcases hclean x (List.mem_toFinset.mp hxw) hxL with hx | hx | ⟨hxj, hxs, hxt⟩
  · exact Finset.disjoint_left.mp (L.disjoint hli.symm) (hx ▸ L.endpoint_mem_branch i false) hxOld
  · exact Finset.disjoint_left.mp (L.disjoint hli.symm) (hx ▸ L.endpoint_mem_branch i true) hxOld
  · by_cases hlj : l = j
    · subst l
      rw [unresolve_branch_self] at hxB
      rcases Finset.mem_insert.mp hxB with hx | hx
      · exact hxs hx
      · exact hxt (Finset.mem_singleton.mp hx)
    · exact Finset.disjoint_left.mp (L.disjoint (fun he => hlj he.symm)) hxj hxOld

/-- Every bounded clean exchange is an actual partial linkage. The exact
order identity makes its simple-path pruning and minimality explicit. -/
theorem IsMinimum.swap_walk (hL : L.IsMinimum)
    (hinj : Function.Injective (Function.uncurry ends))
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none)
    (p : GraphPath G) (hp : L.route j = some p)
    (w : G.Walk (ends i false) (ends i true)) (hlen : w.length ≤ p.length)
    (hclean : L.SwapClean i j w) :
    ∃ (hw : w.IsPath) (K : Partial G ends bound), K.IsMinimum ∧ K.order = L.order ∧
      K.route i = some (⟨ends i false, ends i true, w, hw⟩ : GraphPath G) ∧ K.route j = none ∧
      (∀ l, l ≠ i → l ≠ j → K.route l = L.route l) := by
  let H := L.unresolve j
  let q : GraphPath G := ⟨ends i false, ends i true, w.bypass, w.bypass_isPath⟩
  have hqLen : q.length ≤ bound := w.length_bypass_le_length.trans (hlen.trans (L.length j p hp))
  have havoid : ∀ l, l ≠ i → Disjoint q.walk.support.toFinset (H.branch l) := by
    intro l hli
    apply (hclean.avoids_unresolve l hli).mono_left
    intro x hx
    exact List.mem_toFinset.mpr (w.support_bypass_subset_support (List.mem_toFinset.mp hx))
  let K := H.resolve i q rfl rfl hqLen havoid
  have hiH : H.route i = none := (L.unresolve_route_other j i hij).trans hi
  have hresK : K.resolvedCount = L.resolvedCount := by
    have hnew := H.resolve_resolvedCount i hiH q rfl rfl hqLen havoid
    have hold := L.unresolve_resolvedCount j p hp
    change K.resolvedCount = H.resolvedCount + 1 at hnew
    change H.resolvedCount + 1 = L.resolvedCount at hold
    omega
  have hmin : L.order ≤ K.order := hL.2 K hresK
  have he := H.resolve_order_identity i q rfl rfl hqLen havoid
  have hd := L.unresolve_order j
  have hpair (l : Fin k) : ({ends l false, ends l true} : Finset V).card = 2 := by
    apply Finset.card_pair
    intro hh
    have hb : false = true := congrArg Prod.snd (@hinj (l, false) (l, true) hh)
    cases hb
  have hHi : (H.branch i).card = 2 := by
    rw [unresolve_branch_other L j i hij]
    simp only [branch, hi, routeSupport, hpair]
  rw [hHi, List.toFinset_card_of_nodup q.simple.support_nodup, SimpleGraph.Walk.length_support] at he
  rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
    SimpleGraph.Walk.length_support, hpair] at hd
  change K.order + 2 = H.order + (q.length + 1) at he
  change H.order + (p.length + 1) = L.order + 2 at hd
  have hq : q.length ≤ w.length := w.length_bypass_le_length
  have hlength : q.length = w.length := by omega
  have horder : K.order = L.order := by omega
  have hwback : w.length ≤ w.bypass.length := by change w.length ≤ q.length; omega
  have hback : w.bypass = w := w.bypass_eq_self_of_length_le_length_bypass hwback
  have hw : w.IsPath := hback ▸ w.bypass_isPath
  have hqLit : q = (⟨ends i false, ends i true, w, hw⟩ : GraphPath G) := by
    apply path_eq_of_walk (p := q) (q := (⟨ends i false, ends i true, w, hw⟩ : GraphPath G)) rfl rfl
    exact heq_of_eq hback
  refine ⟨hw, K, hL.congr hresK horder, horder, ?_, ?_, ?_⟩
  · change Function.update H.route i (some q) i = _
    rw [Function.update_self, hqLit]
  · change Function.update H.route i (some q) j = _
    rw [Function.update_of_ne hij.symm]
    exact L.unresolve_route_self j
  · intro l hli hlj
    change Function.update H.route i (some q) l = _
    rw [Function.update_of_ne hli]
    exact L.unresolve_route_other j l hlj

end HadwigerConstant.Linkage.ThomasWollan.Partial
