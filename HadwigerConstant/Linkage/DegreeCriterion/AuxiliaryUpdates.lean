import HadwigerConstant.Linkage.DegreeCriterion.Configuration
import HadwigerConstant.Combinatorics.StrictFilterCount

/-! # Actual auxiliary-vertex exchanges in KKY Lemma3.2 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion.Configuration
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V} {U : Finset (Fin k)}

noncomputable def swapAux (C : Configuration G ends U) (a b : U × Bool) : Configuration G ends U where
  linkage := C.linkage
  minimum := C.minimum
  unresolved := C.unresolved
  aux := C.aux ∘ Equiv.swap a b
  aux_injective := C.aux_injective.comp (Equiv.swap a b).injective
  aux_outside _ := C.aux_outside _

lemma aux_update_injective (C : Configuration G ends U) (a : U × Bool) (v : V)
    (hv : ∀ b, C.aux b ≠ v) : Function.Injective (Function.update C.aux a v) := by
  intro x y hxy
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · exact hy.symm
    · have hh : v = C.aux y := by simpa only [Function.update_self, Function.update_of_ne hy] using hxy
      exact (hv y hh.symm).elim
  · by_cases hy : y = a
    · subst y
      have hh : C.aux x = v := by simpa only [Function.update_of_ne hx, Function.update_self] using hxy
      exact (hv x hh).elim
    · exact C.aux_injective (by simpa only [Function.update_of_ne hx, Function.update_of_ne hy] using hxy)

noncomputable def replaceAux (C : Configuration G ends U) (a : U × Bool) (v : V)
    (hv : v ∉ C.occupied) : Configuration G ends U where
  linkage := C.linkage
  minimum := C.minimum
  unresolved := C.unresolved
  aux := Function.update C.aux a v
  aux_injective := aux_update_injective C a v (fun b hb => hv
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)))
  aux_outside x := by
    by_cases hx : x = a
    · subst x
      rw [Function.update_self]
      exact fun h => hv (Finset.mem_union_left _ h)
    · rw [Function.update_of_ne hx]
      exact C.aux_outside x

lemma endpointScore_swapAux_lt (C : Configuration G ends U) (a b : U × Bool)
    (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a))
    (hnewA : G.Adj (ends a.1.val a.2) (C.aux b))
    (hnewB : G.Adj (ends b.1.val b.2) (C.aux a)) :
    C.endpointScore < (C.swapAux a b).endpointScore := by
  apply HadwigerConstant.Combinatorics.strict_filter_count
  · intro c hc
    by_cases hca : c = a
    · subst c
      exact (hbad hc).elim
    · by_cases hcb : c = b
      · subst c
        simpa only [swapAux, Function.comp_apply, Equiv.swap_apply_right] using hnewB
      · simpa only [swapAux, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hca hcb] using hc
  · refine ⟨a, hbad, ?_⟩
    simpa only [swapAux, Function.comp_apply, Equiv.swap_apply_left] using hnewA

lemma endpointScore_replaceAux_lt (C : Configuration G ends U) (a : U × Bool) (v : V)
    (hv : v ∉ C.occupied) (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a))
    (hnew : G.Adj (ends a.1.val a.2) v) :
    C.endpointScore < (C.replaceAux a v hv).endpointScore := by
  apply HadwigerConstant.Combinatorics.strict_filter_count
  · intro c hc
    by_cases hca : c = a
    · subst c
      exact (hbad hc).elim
    · simpa only [replaceAux, Function.update_of_ne hca] using hc
  · refine ⟨a, hbad, ?_⟩
    simpa only [replaceAux, Function.update_self] using hnew

lemma EndpointMaximum.no_aux_swap {C : Configuration G ends U} (hC : C.EndpointMaximum)
    (a b : U × Bool) (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a))
    (hnewA : G.Adj (ends a.1.val a.2) (C.aux b))
    (hnewB : G.Adj (ends b.1.val b.2) (C.aux a)) : False :=
  (not_lt_of_ge (hC (C.swapAux a b))) (endpointScore_swapAux_lt C a b hbad hnewA hnewB)

/-- The first observation in source Lemma3.2, with an actual update
proving that every otherwise-unused neighbour would improve the score. -/
lemma EndpointMaximum.neighbor_mem_occupied_of_bad {C : Configuration G ends U} (hC : C.EndpointMaximum)
    (a : U × Bool) (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a))
    (v : V) (hadj : G.Adj (ends a.1.val a.2) v) : v ∈ C.occupied := by
  by_contra hv
  exact (not_lt_of_ge (hC (C.replaceAux a v hv))) (endpointScore_replaceAux_lt C a v hv hbad hadj)

end HadwigerConstant.Linkage.DegreeCriterion.Configuration
