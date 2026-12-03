import HadwigerConstant.Linkage.DegreeCriterion.IncidenceValues
import HadwigerConstant.Linkage.PartialDouble

/-! # The actual block incidence bounds in KKY Claims3.4 and3.5 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion.Configuration
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V} {U : Finset (Fin k)}

lemma no_aux_common (C : Configuration G ends U) (i : U) (a : U × Bool) :
    ¬ (G.Adj (C.aux a) (ends i.val false) ∧ G.Adj (C.aux a) (ends i.val true)) :=
  C.minimum.no_common_unresolved (by omega) i.val ((C.unresolved _).mpr i.property)
    (C.aux a) (C.aux_outside a)

/-- Source Claim3.5 follows from the two actual one-position improvements. -/
lemma PairMaximum.unused_weight_le {C : Configuration G ends U} (hC : C.PairMaximum)
    (i : U) (hbad : ¬ G.Adj (C.aux (i, false)) (C.aux (i, true)))
    (v : V) (hv : v ∉ C.occupied) :
    fourWeight G (ends i.val false) (ends i.val true)
      (C.aux (i, false)) (C.aux (i, true)) v ≤ 2 := by
  apply fourWeight_unused_le
  · rintro ⟨hs, hz⟩
    exact hC.no_unused_improvement (i, false) v hv hbad hs hz.symm
  · rintro ⟨ht, hz⟩
    exact hC.no_unused_improvement (i, true) v hv hbad ht hz.symm

/-- The four common-neighbour prohibitions give all four missing edges
between the selected block and another unresolved block. -/
lemma unresolved_weight_sum_le (C : Configuration G ends U) (i j : U) :
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (ends j.val false) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (ends j.val true) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (C.aux (j, false)) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (C.aux (j, true)) ≤ 12 :=
  fourWeight_unresolved_sum_le G _ _ _ _ _ _ _ _
    (C.no_aux_common i (j, false)) (C.no_aux_common i (j, true))
    (C.no_aux_common j (i, false)) (C.no_aux_common j (i, true))

/-- Source Claim3.4 for a resolved triple. The common-centre case uses
an actual two-pair augmentation. The other case uses the actual centre
exchange and the second extremum. -/
lemma PairMaximum.resolved_weight_sum_le {C : Configuration G ends U} (hC : C.PairMaximum)
    (hinj : Function.Injective (Function.uncurry ends))
    (i : U) (hbad : ¬ G.Adj (C.aux (i, false)) (C.aux (i, true)))
    (j : Fin k) (p : GraphPath G) (hp : C.linkage.route j = some p) (hplen : p.length = 2) :
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (ends j false) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (p.walk.getVert 1) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (ends j true) ≤ 10 := by
  have hi : C.linkage.route i.val = none := (C.unresolved _).mpr i.property
  have hij : i.val ≠ j := by intro he; rw [he, hp] at hi; cases hi
  have hends : ends i.val false ≠ ends i.val true := by
    intro he
    have hh := @hinj (i.val, false) (i.val, true) he
    have hb : false = true := congrArg (fun x : Fin k × Bool => x.2) hh
    cases hb
  have hy := ThomasWollan.Partial.position_mem_branch j p hp 1
  have hys := center_not_terminal C.linkage j p hp hplen j false
  have hyt := center_not_terminal C.linkage j p hp hplen j true
  apply fourWeight_resolved_sum_le
  · intro hs ht
    constructor <;> rintro ⟨hl, hr⟩
    · exact C.minimum.no_two_pair_augmentation (by omega) i.val j hij hi p hp hends
        (p.walk.getVert 1) hy hys hyt hs ht (C.aux (i, false)) (C.aux_outside _) hl hr
    · exact C.minimum.no_two_pair_augmentation (by omega) i.val j hij hi p hp hends
        (p.walk.getVert 1) hy hys hyt hs ht (C.aux (i, true)) (C.aux_outside _) hl hr
  · intro _ h
    exact hC.no_center_improvement (i, true) j p hp hplen h.1 h.2.1 hbad h.2.2.2 h.2.2.1.symm
  · intro _ h
    exact hC.no_center_improvement (i, false) j p hp hplen h.1 h.2.1 hbad h.2.2.2 h.2.2.1.symm

/-- The selected unresolved block has exactly its two assigned endpoint
edges. Its internal contribution to the four-degree sum is four. -/
lemma PairMaximum.own_weight_sum {C : Configuration G ends U} (hC : C.PairMaximum)
    (hNonAdj : ∀ j, ¬ G.Adj (ends j false) (ends j true))
    (i : U) (hbad : ¬ G.Adj (C.aux (i, false)) (C.aux (i, true))) :
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (ends i.val false) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (ends i.val true) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (C.aux (i, false)) +
    fourWeight G (ends i.val false) (ends i.val true) (C.aux (i, false)) (C.aux (i, true)) (C.aux (i, true)) = 4 := by
  have hs := hC.1 (i, false)
  have ht := hC.1 (i, true)
  have hsz' : ¬ G.Adj (ends i.val false) (C.aux (i, true)) := by
    intro h
    exact C.no_aux_common i (i, true) ⟨h.symm, ht.symm⟩
  have htz : ¬ G.Adj (ends i.val true) (C.aux (i, false)) := by
    intro h
    exact C.no_aux_common i (i, false) ⟨hs.symm, h.symm⟩
  have hz's : ¬ G.Adj (C.aux (i, true)) (ends i.val false) := fun h => hsz' h.symm
  have hzt : ¬ G.Adj (C.aux (i, false)) (ends i.val true) := fun h => htz h.symm
  have hz'z : ¬ G.Adj (C.aux (i, true)) (C.aux (i, false)) := fun h => hbad h.symm
  have hts : ¬ G.Adj (ends i.val true) (ends i.val false) := fun h => hNonAdj i.val h.symm
  simp [fourWeight, edgeValue, hs, ht, hs.symm, ht.symm, hNonAdj i.val, hts,
    hsz', htz, hz's, hzt, hbad, hz'z]

end HadwigerConstant.Linkage.DegreeCriterion.Configuration
