import HadwigerConstant.RootedHosts.OrdinaryHostInputs

/-! # Contracting all protected outputs and retaining every interbranch edge -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ r : ℕ} {roots : Fin k → V} {C : Fin ell → Finset V}
namespace ProtectedOutput
variable (D : ProtectedOutput (G := G) roots C Δ r)

def hostGraph : SimpleGraph (Fin k ⊕ Fin r) where
  Adj i j := i ≠ j ∧ AdjacentSets G (D.model.branch i) (D.model.branch j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def hostModel : MinorModel G D.hostGraph where
  branch := D.model.branch
  connected := D.model.connected
  disjoint := D.model.disjoint
  adjacent := fun _ _ h => h.2

lemma hostModel_rooted (i : Fin k) : roots i ∈ D.hostModel.branch (.inl i) := D.rooted i

lemma root_degree_in_core (i : Fin k) :
    r-Δ ≤ (Finset.univ.filter fun h : Fin r => D.hostGraph.Adj (.inl i) (.inr h)).card := by
  have hSum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
    (p := fun h => AdjacentSets G (D.model.branch (.inl i)) (D.model.branch (.inr h)))
  have hEq : (Finset.univ.filter fun h : Fin r => D.hostGraph.Adj (.inl i) (.inr h)) =
      (Finset.univ.filter fun h : Fin r => AdjacentSets G (D.model.branch (.inl i)) (D.model.branch (.inr h))) := by
    ext h
    simp only [Finset.mem_filter, hostGraph, ne_eq, Sum.inl_ne_inr, not_false_eq_true, true_and]
  rw [hEq]
  have hMiss := D.misses i
  simp only [Finset.card_univ, Fintype.card_fin] at hSum
  omega

end ProtectedOutput

lemma spare_core_contains_original_edges {n : ℕ} {Q : SimpleGraph (Fin n)}
    (M : MinorModel G Q)
    (D : ProtectedOutput (G := G) roots (modelInputs M roots).set Δ r) :
    Q.comap D.source ≤ D.hostGraph.comap Sum.inr := by
  intro h j hhj
  obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent (D.source h) (D.source j) hhj
  refine ⟨?_, x, D.contains h (Set.mem_toFinset.mpr hx), y, D.contains j (Set.mem_toFinset.mpr hy), hxy⟩
  intro he
  have he' : h = j := Sum.inr.inj he
  exact hhj.ne he'

assert_no_sorry ProtectedOutput.hostGraph
assert_no_sorry ProtectedOutput.hostModel
assert_no_sorry ProtectedOutput.root_degree_in_core
assert_no_sorry spare_core_contains_original_edges
#print axioms spare_core_contains_original_edges
end HadwigerConstant.RootedHosts
