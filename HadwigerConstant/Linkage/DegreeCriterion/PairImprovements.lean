import HadwigerConstant.Linkage.DegreeCriterion.EndpointDegree

/-! # Actual second-extremum improvements in KKY Lemma3.3 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion.Configuration
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V} {U : Finset (Fin k)}

lemma Good.of_aux_update {C D : Configuration G ends U} (hC : C.Good)
    (a : U × Bool) (v : V) (hD : D.aux = Function.update C.aux a v)
    (hnew : G.Adj (ends a.1.val a.2) v) : D.Good := by
  intro b
  by_cases hba : b = a
  · subst b
    simpa only [hD, Function.update_self] using hnew
  · simpa only [hD, Function.update_of_ne hba] using hC b

lemma pairScore_lt_of_aux_update {C D : Configuration G ends U}
    (a : U × Bool) (v : V) (hD : D.aux = Function.update C.aux a v)
    (hbad : ¬ G.Adj (C.aux (a.1, false)) (C.aux (a.1, true)))
    (hnew : G.Adj (D.aux (a.1, false)) (D.aux (a.1, true))) :
    C.pairScore < D.pairScore := by
  apply HadwigerConstant.Combinatorics.strict_filter_count
  · intro i hi
    have hia : i ≠ a.1 := by intro he; exact hbad (he ▸ hi)
    have hf : (i, false) ≠ a := fun he => hia (congrArg Prod.fst he)
    have ht : (i, true) ≠ a := fun he => hia (congrArg Prod.fst he)
    simpa only [hD, Function.update_of_ne hf, Function.update_of_ne ht] using hi
  · exact ⟨a.1, hbad, hnew⟩

lemma PairMaximum.no_good_aux_update {C D : Configuration G ends U} (hC : C.PairMaximum)
    (a : U × Bool) (v : V) (hD : D.aux = Function.update C.aux a v)
    (hnewEnd : G.Adj (ends a.1.val a.2) v)
    (hbad : ¬ G.Adj (C.aux (a.1, false)) (C.aux (a.1, true)))
    (hnewPair : G.Adj (D.aux (a.1, false)) (D.aux (a.1, true))) : False := by
  exact not_lt_of_ge (hC.2 D (hC.1.of_aux_update a v hD hnewEnd))
    (pairScore_lt_of_aux_update a v hD hbad hnewPair)

/-- The source's unused-vertex improvement, with the literal changed
auxiliary assignment and unchanged actual maximum matching. -/
lemma PairMaximum.no_unused_improvement {C : Configuration G ends U} (hC : C.PairMaximum)
    (a : U × Bool) (v : V) (hv : v ∉ C.occupied)
    (hbad : ¬ G.Adj (C.aux (a.1, false)) (C.aux (a.1, true)))
    (hnewEnd : G.Adj (ends a.1.val a.2) v)
    (hnewPair : G.Adj v (C.aux (a.1, !a.2))) : False := by
  let D := C.replaceAux a v hv
  apply hC.no_good_aux_update a v (D := D) rfl hnewEnd hbad
  change G.Adj (Function.update C.aux a v (a.1, false))
    (Function.update C.aux a v (a.1, true))
  rcases a with ⟨i, b⟩
  cases b
  · simpa using hnewPair
  · simpa using hnewPair.symm

/-- Exchange a resolved triple's centre with one assigned vertex. If the
new assignment preserves endpoint edges and adds its missing pair edge,
the second actual extremum is contradicted. -/
lemma PairMaximum.no_center_improvement {C : Configuration G ends U} (hC : C.PairMaximum)
    (a : U × Bool) (j : Fin k) (p : GraphPath G)
    (hp : C.linkage.route j = some p) (hplen : p.length = 2)
    (hl : G.Adj (C.aux a) (ends j false)) (hr : G.Adj (C.aux a) (ends j true))
    (hbad : ¬ G.Adj (C.aux (a.1, false)) (C.aux (a.1, true)))
    (hnewEnd : G.Adj (ends a.1.val a.2) (p.walk.getVert 1))
    (hnewPair : G.Adj (p.walk.getVert 1) (C.aux (a.1, !a.2))) : False := by
  obtain ⟨D, hD⟩ := exists_center_exchange C a j p hp hplen hl hr
  apply hC.no_good_aux_update a (p.walk.getVert 1) hD hnewEnd hbad
  rw [hD]
  rcases a with ⟨i, b⟩
  cases b
  · simpa using hnewPair
  · simpa using hnewPair.symm

end HadwigerConstant.Linkage.DegreeCriterion.Configuration
