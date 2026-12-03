import HadwigerConstant.Linkage.ShortPaths

/-!
# Actual bounded partial linkages in the Thomas--Wollan proof

An unresolved pair contributes its two singleton terminals. A resolved
pair contributes its actual simple prescribed path. Different pairs have
disjoint supports. Maximising resolved pairs and then minimising support
order is exactly the source's component/order minimisation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

noncomputable def routeSupport (ends : Fin k → Bool → V) (i : Fin k)
    (p : Option (GraphPath G)) : Finset V := match p with
  | none => {ends i false, ends i true}
  | some q => q.walk.support.toFinset

/-- A literal partial linkage, including all unresolved singleton terminals. -/
structure Partial (G : SimpleGraph V) (ends : Fin k → Bool → V) (bound : ℕ) where
  route : Fin k → Option (GraphPath G)
  start : ∀ i p, route i = some p → p.start = ends i false
  finish : ∀ i p, route i = some p → p.finish = ends i true
  length : ∀ i p, route i = some p → p.length ≤ bound
  disjoint : Pairwise fun i j => Disjoint (routeSupport ends i (route i)) (routeSupport ends j (route j))

namespace Partial
variable {ends : Fin k → Bool → V} {bound : ℕ}

noncomputable def branch (L : Partial G ends bound) (i : Fin k) : Finset V := routeSupport ends i (L.route i)
noncomputable def vertices (L : Partial G ends bound) : Finset V := Finset.univ.biUnion L.branch
noncomputable def order (L : Partial G ends bound) : ℕ := L.vertices.card
noncomputable def resolved (L : Partial G ends bound) : Finset (Fin k) := Finset.univ.filter (fun i => (L.route i).isSome)
noncomputable def resolvedCount (L : Partial G ends bound) : ℕ := L.resolved.card

def IsMinimum (L : Partial G ends bound) : Prop :=
  (∀ K : Partial G ends bound, K.resolvedCount ≤ L.resolvedCount) ∧
    ∀ K : Partial G ends bound, K.resolvedCount = L.resolvedCount → L.order ≤ K.order

lemma resolvedCount_le (L : Partial G ends bound) : L.resolvedCount ≤ k := by
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma endpoint_mem_branch (L : Partial G ends bound) (i : Fin k) (b : Bool) : ends i b ∈ L.branch i := by
  cases h : L.route i with
  | none => cases b <;> simp [branch, routeSupport, h]
  | some p =>
    have hs := L.start i p h
    have ht := L.finish i p h
    cases b
    · simpa only [branch, h, routeSupport, List.mem_toFinset, ← hs] using p.walk.start_mem_support
    · simpa only [branch, h, routeSupport, List.mem_toFinset, ← ht] using p.walk.end_mem_support

lemma endpoint_mem (L : Partial G ends bound) (i : Fin k) (b : Bool) : ends i b ∈ L.vertices :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, L.endpoint_mem_branch i b⟩

lemma order_eq_sum (L : Partial G ends bound) : L.order = ∑ i, (L.branch i).card := by
  exact Finset.card_biUnion (fun i _ j _ hij => L.disjoint hij)

noncomputable def initial (hinj : Function.Injective (Function.uncurry ends)) : Partial G ends bound where
  route := fun _ => none
  start := by intro i p h; cases h
  finish := by intro i p h; cases h
  length := by intro i p h; cases h
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    simp only [routeSupport, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hij (congrArg Prod.fst (@hinj (i, false) (j, false) (hi.symm.trans hj)))
    · exact hij (congrArg Prod.fst (@hinj (i, false) (j, true) (hi.symm.trans hj)))
    · exact hij (congrArg Prod.fst (@hinj (i, true) (j, false) (hi.symm.trans hj)))
    · exact hij (congrArg Prod.fst (@hinj (i, true) (j, true) (hi.symm.trans hj)))

/-- The exact two-stage bounded partial-linkage minimum actually exists. -/
theorem exists_minimum (hinj : Function.Injective (Function.uncurry ends)) :
    ∃ L : Partial G ends bound, L.IsMinimum := by
  let P : ℕ → Prop := fun n => ∃ L : Partial G ends bound, L.resolvedCount = n
  let L0 : Partial G ends bound := initial hinj
  have hbest := Nat.findGreatest_spec (P := P) L0.resolvedCount_le (show P L0.resolvedCount from ⟨L0, rfl⟩)
  obtain ⟨K, hK⟩ := hbest
  let Q : ℕ → Prop := fun n => ∃ L : Partial G ends bound,
    L.resolvedCount = Nat.findGreatest P k ∧ L.order = n
  have hQ : ∃ n, Q n := ⟨K.order, K, hK, rfl⟩
  obtain ⟨L, hL, horder⟩ := Nat.find_spec hQ
  refine ⟨L, ?_, ?_⟩
  · intro K'
    by_contra h
    have hlt : Nat.findGreatest P k < K'.resolvedCount := by omega
    exact Nat.findGreatest_is_greatest hlt K'.resolvedCount_le ⟨K', rfl⟩
  · intro K' hres
    rw [horder]
    exact Nat.find_min' hQ ⟨K', hres.trans hL, rfl⟩

/-- Resolving every pair gives the actual full linkage in the source contradiction. -/
theorem full_linkage (L : Partial G ends bound) (hfull : ∀ i, ∃ p, L.route i = some p) :
    Nonempty (Graph.Linkage G ends) := by
  choose path hpath using hfull
  refine ⟨⟨path, fun i => L.start i _ (hpath i), fun i => L.finish i _ (hpath i), ?_⟩⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvi hvj
  apply Finset.disjoint_left.mp (L.disjoint hij)
  · rw [hpath i]
    exact List.mem_toFinset.mpr hvi
  · rw [hpath j]
    exact List.mem_toFinset.mpr hvj

lemma exists_unresolved (L : Partial G ends bound) (hbad : ¬ Nonempty (Graph.Linkage G ends)) :
    ∃ i, L.route i = none := by
  by_contra h
  apply hbad (L.full_linkage ?_)
  intro i
  cases heq : L.route i with
  | none => exact (h ⟨i, heq⟩).elim
  | some p => exact ⟨p, rfl⟩

end Partial
end HadwigerConstant.Linkage.ThomasWollan
