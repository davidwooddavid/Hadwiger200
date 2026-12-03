import HadwigerConstant.Linkage.SwapEffects

/-! # Exact length and support counts from actual two-pair exchange data -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i j : Fin k}

lemma swap_order_identity (hinj : Function.Injective (Function.uncurry ends))
    (hij : i ≠ j) (hi : L.route i = none) (p q : GraphPath G) (hp : L.route j = some p)
    (hKi : K.route i = some q) (hKj : K.route j = none)
    (hother : ∀ l, l ≠ i → l ≠ j → K.route l = L.route l) :
    K.order + p.length = L.order + q.length := by
  let H := L.unresolve j
  have hbranch (l : Fin k) (hli : l ≠ i) : H.branch l = K.branch l := by
    by_cases hlj : l = j
    · subst l
      change (L.unresolve j).branch j = K.branch j
      rw [unresolve_branch_self]
      simp only [branch, hKj, routeSupport]
    · rw [unresolve_branch_other L j l hlj]
      change routeSupport ends l (L.route l) = routeSupport ends l (K.route l)
      rw [hother l hli hlj]
  have havoid : ∀ l, l ≠ i → Disjoint q.walk.support.toFinset (H.branch l) := by
    intro l hli
    rw [hbranch l hli, ← branch_some i q hKi]
    exact K.disjoint (fun he => hli he.symm)
  let J := H.resolve i q (K.start i q hKi) (K.finish i q hKi) (K.length i q hKi) havoid
  have hJK : J = K := by
    apply ext_routes
    intro l
    by_cases hli : l = i
    · subst l
      change Function.update H.route i (some q) i = K.route i
      rw [Function.update_self, hKi]
    · change Function.update H.route i (some q) l = K.route l
      rw [Function.update_of_ne hli]
      by_cases hlj : l = j
      · subst l
        rw [hKj]
        exact L.unresolve_route_self j
      · rw [unresolve_route_other L j l hlj, hother l hli hlj]
  have he := H.resolve_order_identity i q (K.start i q hKi) (K.finish i q hKi) (K.length i q hKi) havoid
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
  change J.order + 2 = H.order + (q.length + 1) at he
  change H.order + (p.length + 1) = L.order + 2 at hd
  rw [hJK] at he
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
