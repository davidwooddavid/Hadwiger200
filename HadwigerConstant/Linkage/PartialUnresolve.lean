import HadwigerConstant.Linkage.PartialDegree

/-! # Replacing one resolved pair by its two singleton terminals -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

/-- Unresolving a pair only removes its internal vertices. This is the
literal deletion operation in the two-pair exchanges of TW Claim4.3. -/
noncomputable def unresolve (L : Partial G ends bound) (i : Fin k) : Partial G ends bound where
  route := Function.update L.route i none
  start := by
    intro j p hp
    by_cases hj : j = i
    · subst j; simp only [Function.update_self, reduceCtorEq] at hp
    · exact L.start j p (by simpa only [Function.update_of_ne hj] using hp)
  finish := by
    intro j p hp
    by_cases hj : j = i
    · subst j; simp only [Function.update_self, reduceCtorEq] at hp
    · exact L.finish j p (by simpa only [Function.update_of_ne hj] using hp)
  length := by
    intro j p hp
    by_cases hj : j = i
    · subst j; simp only [Function.update_self, reduceCtorEq] at hp
    · exact L.length j p (by simpa only [Function.update_of_ne hj] using hp)
  disjoint := by
    have hsub (j : Fin k) : routeSupport ends j (Function.update L.route i none j) ⊆ L.branch j := by
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, routeSupport, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨L.endpoint_mem_branch i false, L.endpoint_mem_branch i true⟩
      · simp only [Function.update_of_ne hj, branch, Finset.Subset.refl]
    intro j l hjl
    exact (L.disjoint hjl).mono (hsub j) (hsub l)

lemma unresolve_route_self (L : Partial G ends bound) (i : Fin k) : (L.unresolve i).route i = none := by
  simp [unresolve]

lemma unresolve_route_other (L : Partial G ends bound) (i j : Fin k) (hji : j ≠ i) :
    (L.unresolve i).route j = L.route j := by simp only [unresolve, Function.update_of_ne hji]

lemma unresolve_branch_self (L : Partial G ends bound) (i : Fin k) :
    (L.unresolve i).branch i = {ends i false, ends i true} := by
  simp [branch, unresolve, routeSupport]

lemma unresolve_branch_other (L : Partial G ends bound) (i j : Fin k) (hji : j ≠ i) :
    (L.unresolve i).branch j = L.branch j := by
  simp only [branch, unresolve, Function.update_of_ne hji]

lemma unresolve_resolvedCount (L : Partial G ends bound) (i : Fin k) (p : GraphPath G)
    (hp : L.route i = some p) : (L.unresolve i).resolvedCount + 1 = L.resolvedCount := by
  have heq : (L.unresolve i).resolved = L.resolved.erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [resolved, unresolve]
    · simp [resolved, unresolve, hj]
  have hi : i ∈ L.resolved := by simp [resolved, hp]
  change (L.unresolve i).resolved.card + 1 = L.resolved.card
  rw [heq]
  exact Finset.card_erase_add_one hi

/-- Exact order change. All other pair supports are retained literally. -/
lemma unresolve_order (L : Partial G ends bound) (i : Fin k) :
    (L.unresolve i).order + (L.branch i).card =
      L.order + ({ends i false, ends i true} : Finset V).card := by
  have ho := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => (L.branch j).card) (Finset.mem_univ i)
  have hn := Finset.sum_erase_add (Finset.univ : Finset (Fin k))
    (fun j => ((L.unresolve i).branch j).card) (Finset.mem_univ i)
  have he : (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((L.unresolve i).branch j).card) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (L.branch j).card := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [L.unresolve_branch_other i j (Finset.mem_erase.mp hj).1]
  rw [he, L.unresolve_branch_self i] at hn
  rw [← L.order_eq_sum] at ho
  rw [← (L.unresolve i).order_eq_sum] at hn
  omega

lemma IsMinimum.congr {L K : Partial G ends bound} (hL : L.IsMinimum)
    (hresolved : K.resolvedCount = L.resolvedCount) (horder : K.order = L.order) : K.IsMinimum := by
  constructor
  · intro J; rw [hresolved]; exact hL.1 J
  · intro J hJ
    rw [horder]
    exact hL.2 J (hJ.trans hresolved)

end HadwigerConstant.Linkage.ThomasWollan.Partial
