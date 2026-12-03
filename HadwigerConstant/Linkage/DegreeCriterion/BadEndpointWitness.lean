import HadwigerConstant.Linkage.DegreeCriterion.CenterAuxExchange

/-! # The actual injection in KKY Lemma3.2, including its unused terminal -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion.Configuration
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V} {U : Finset (Fin k)}

def EndpointWitness (C : Configuration G ends U) (a : U × Bool) (w : V) (c : Fin k × Bool) : Prop :=
  ¬ G.Adj (C.aux a) (ends c.1 c.2) ∧ c ≠ (a.1.val, a.2) ∧
    ((∃ hi : c.1 ∈ U, w = C.aux (⟨c.1, hi⟩, c.2)) ∨
      ∃ p : GraphPath G, C.linkage.route c.1 = some p ∧ p.length = 2 ∧ w = p.walk.getVert 1)

/-- Both local exchanges produce an actual nonneighbour terminal.
The bad terminal itself is never selected, which supplies the exact
one-unit saving required at the end of the primary Lemma3.2. -/
theorem EndpointMaximum.exists_endpoint_witness {C : Configuration G ends U} (hC : C.EndpointMaximum)
    (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (a : U × Bool) (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a))
    (w : V) (hwAdj : G.Adj (ends a.1.val a.2) w) (hwRoot : w ∉ Graph.pairEnds ends) :
    ∃ c : Fin k × Bool, C.EndpointWitness a w c := by
  have hwOcc := hC.neighbor_mem_occupied_of_bad a hbad w hwAdj
  rcases Finset.mem_union.mp hwOcc with hwL | hwA
  · obtain ⟨i, p, hp, hplen, hwCenter⟩ := vertex_outside_terminals_is_center hinj hNonAdj C.linkage w hwL hwRoot
    have hmiss := hC.resolved_center_misses_aux a hbad i p hp hplen (hwCenter ▸ hwAdj)
    have hiU : i ∉ U := by
      intro hi
      have hn := (C.unresolved i).mpr hi
      rw [hp] at hn
      cases hn
    have hne (b : Bool) : (i, b) ≠ (a.1.val, a.2) := by
      intro he
      have hie : i = a.1.val := congrArg (fun c : Fin k × Bool => c.1) he
      exact hiU (hie.symm ▸ a.1.property)
    by_cases hz : G.Adj (C.aux a) (ends i false)
    · exact ⟨(i, true), fun ht => hmiss ⟨hz, ht⟩, hne true, Or.inr ⟨p, hp, hplen, hwCenter⟩⟩
    · exact ⟨(i, false), hz, hne false, Or.inr ⟨p, hp, hplen, hwCenter⟩⟩
  · obtain ⟨b, _, hbw⟩ := Finset.mem_image.mp hwA
    have hnew : G.Adj (ends a.1.val a.2) (C.aux b) := hbw.symm ▸ hwAdj
    have hmiss : ¬ G.Adj (C.aux a) (ends b.1.val b.2) := fun hz => hC.no_aux_swap a b hbad hnew hz.symm
    have hne : (b.1.val, b.2) ≠ (a.1.val, a.2) := by
      intro he
      have hindex : b.1.val = a.1.val := congrArg (fun c : Fin k × Bool => c.1) he
      have hbool : b.2 = a.2 := congrArg (fun c : Fin k × Bool => c.2) he
      have hba : b = a := Prod.ext (Subtype.ext hindex) hbool
      exact hbad (hba ▸ hnew)
    exact ⟨(b.1.val, b.2), hmiss, hne, Or.inl ⟨b.1.property, hbw.symm⟩⟩

lemma endpointWitness_unique {C : Configuration G ends U} {a : U × Bool} {w w' : V} {c : Fin k × Bool}
    (hw : C.EndpointWitness a w c) (hw' : C.EndpointWitness a w' c) : w = w' := by
  rcases hw.2.2 with ⟨hi, hw⟩ | ⟨p, hp, hplen, hw⟩
  · rcases hw'.2.2 with ⟨hi', hw'⟩ | ⟨p, hp, hplen, hw'⟩
    · exact hw.trans hw'.symm
    · have hn := (C.unresolved c.1).mpr hi
      rw [hp] at hn
      cases hn
  · rcases hw'.2.2 with ⟨hi', hw'⟩ | ⟨q, hq, hqlen, hw'⟩
    · have hn := (C.unresolved c.1).mpr hi'
      rw [hp] at hn
      cases hn
    · have hpq : p = q := Option.some.inj (hp.symm.trans hq)
      subst q
      exact hw.trans hw'.symm

variable [Fintype V]

/-- The primary map is injective into the missed terminals with the bad
terminal deleted. This stronger literal target is needed for its final
n+2k-4 degree-sum bound. -/
theorem EndpointMaximum.exists_bad_endpoint_injection {C : Configuration G ends U} (hC : C.EndpointMaximum)
    (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (a : U × Bool) (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a)) :
    Nonempty (↥(G.neighborFinset (ends a.1.val a.2) \ Graph.pairEnds ends) ↪
      ↥((Graph.pairEnds ends \ G.neighborFinset (C.aux a)).erase (ends a.1.val a.2))) := by
  let A : Finset V := G.neighborFinset (ends a.1.val a.2) \ Graph.pairEnds ends
  let B : Finset V := (Graph.pairEnds ends \ G.neighborFinset (C.aux a)).erase (ends a.1.val a.2)
  have hex (w : A) : ∃ c : Fin k × Bool, C.EndpointWitness a w.val c :=
    hC.exists_endpoint_witness hinj hNonAdj a hbad w.val
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp w.property).1)
      (Finset.mem_sdiff.mp w.property).2
  choose label hwitness using hex
  have hroot (c : Fin k × Bool) : ends c.1 c.2 ∈ Graph.pairEnds ends := by
    cases hb : c.2
    · exact Graph.left_mem_pairEnds ends c.1
    · exact Graph.right_mem_pairEnds ends c.1
  let f : A → B := fun w =>
    ⟨ends (label w).1 (label w).2, Finset.mem_erase.mpr
      ⟨(fun he => (hwitness w).2.1 (@hinj (label w) (a.1.val, a.2) he)),
        Finset.mem_sdiff.mpr ⟨hroot (label w), fun he => (hwitness w).1 ((G.mem_neighborFinset _ _).mp he)⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hv : ends (label x).1 (label x).2 = ends (label y).1 (label y).2 := congrArg Subtype.val hxy
    have hlabel : label x = label y := @hinj (label x) (label y) hv
    apply Subtype.ext
    exact endpointWitness_unique (hwitness x) (hlabel.symm ▸ hwitness y)
  exact ⟨⟨f, hf⟩⟩

end HadwigerConstant.Linkage.DegreeCriterion.Configuration
