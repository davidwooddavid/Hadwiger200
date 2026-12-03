import HadwigerConstant.Paths.MinCostPotentials

/-!
# Minimum-cost covering assignments and exchange potentials

This is a finite representation of the path flow used in paper
`path:density`. A covering assignment matches every left node injectively
to an allowed right node. Cyclic reassignment is an actual competing
assignment. Consequently a minimum assignment has no negative exchange
cycle, and the finite shortest-route construction supplies potentials.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost

universe u v
variable {L : Type u} {R : Type v}

/-- A left-covering bipartite matching, retaining the exact allowed-arc relation. -/
structure Assignment (allowed : L → R → Prop) where
  map : L → R
  injective : Function.Injective map
  admissible : ∀ x, allowed x (map x)

namespace Assignment
variable {allowed : L → R → Prop}

@[ext] theorem ext {f g : Assignment allowed} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance [Finite L] [Finite R] : Finite (Assignment allowed) :=
  Finite.of_injective (fun f : Assignment allowed => f.map) (fun _ _ h => ext h)

variable [Fintype L]

def totalCost (cost : L → R → ℝ) (f : Assignment allowed) : ℝ := ∑ x, cost x (f.map x)

def IsMinimum (cost : L → R → ℝ) (f : Assignment allowed) : Prop :=
  ∀ g : Assignment allowed, f.totalCost cost ≤ g.totalCost cost

/-- A feasible finite assignment problem has an actual minimum, by finite minimisation. -/
theorem exists_minimum [Fintype R] (cost : L → R → ℝ) (h : Nonempty (Assignment allowed)) :
    ∃ f : Assignment allowed, f.IsMinimum cost := by
  classical
  letI : Fintype (Assignment allowed) := Fintype.ofFinite _
  letI : Nonempty (Assignment allowed) := h
  obtain ⟨f, _, hf⟩ := Finset.exists_min_image (Finset.univ : Finset (Assignment allowed))
    (fun f => f.totalCost cost) Finset.univ_nonempty
  exact ⟨f, fun g => hf g (Finset.mem_univ g)⟩

/-- Permuting assigned right vertices gives a genuine competing matching when allowed. -/
def reindex (f : Assignment allowed) (e : Equiv.Perm L)
    (hallow : ∀ x, allowed x (f.map (e x))) : Assignment allowed where
  map x := f.map (e x)
  injective := f.injective.comp e.injective
  admissible := hallow

def exchangeArc (f : Assignment allowed) (x y : L) : Prop := allowed x (f.map y)

/-- Exchange costs subtract the cost of the matching arc that is reversed. -/
def exchangeCost (cost : L → R → ℝ) (f : Assignment allowed) (x y : L) : ℝ :=
  cost x (f.map y) - cost y (f.map y)

omit [Fintype L] in
@[simp] theorem exchangeCost_self (cost : L → R → ℝ) (f : Assignment allowed) (x : L) :
    f.exchangeCost cost x x = 0 := by simp [exchangeCost]

/-- The exchange sum is exactly the change in the assignment objective. -/
theorem reindex_cost_change (cost : L → R → ℝ) (f : Assignment allowed) (e : Equiv.Perm L)
    (hallow : ∀ x, allowed x (f.map (e x))) :
    ∑ x, f.exchangeCost cost x (e x) = (f.reindex e hallow).totalCost cost - f.totalCost cost := by
  unfold exchangeCost totalCost reindex
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp e (fun x => cost x (f.map x))

theorem minimum_exchange_sum_nonneg (cost : L → R → ℝ) (f : Assignment allowed)
    (hmin : f.IsMinimum cost) (e : Equiv.Perm L)
    (hallow : ∀ x, allowed x (f.map (e x))) :
    0 ≤ ∑ x, f.exchangeCost cost x (e x) := by
  rw [reindex_cost_change cost f e hallow]
  exact sub_nonneg.mpr (hmin _)

end Assignment

section CyclicLists
variable [DecidableEq L]

/-- A nodup list's permutation sends each listed element to the next cyclic element. -/
theorem formPerm_map_cycle (x : L) (rest : List L) (hn : (x :: rest).Nodup) :
    (x :: rest).map (x :: rest).formPerm = rest ++ [x] := by
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    rw [List.getElem_map]
    by_cases hlast : n < rest.length
    · rw [List.formPerm_apply_lt_getElem _ hn n (by simp; omega)]
      simp [List.getElem_append_left hlast]
    · have hne : n = rest.length := by simp at hn₁; omega
      subst n
      rw [List.formPerm_apply_getElem_length]
      simp

omit [DecidableEq L] in
/-- Closing a route is the sum of the edge costs around the listed cycle. -/
theorem routeCost_close_zip (cost : L → L → ℝ) (x last : L) (rest : List L) :
    routeCost cost (x :: rest ++ [last]) =
      (List.zipWith cost (x :: rest) (rest ++ [last])).sum := by
  induction rest generalizing x with
  | nil => simp [routeCost]
  | cons y rest ih =>
      simpa only [List.cons_append, routeCost, List.zipWith_cons_cons, List.sum_cons] using
        congrArg (fun value => cost x y + value) (ih y)

theorem routeCost_close_formPerm (cost : L → L → ℝ) (x : L) (rest : List L)
    (hn : (x :: rest).Nodup) :
    routeCost cost (x :: rest ++ [x]) =
      ∑ y ∈ (x :: rest).toFinset, cost y ((x :: rest).formPerm y) := by
  rw [routeCost_close_zip, ← formPerm_map_cycle x rest hn,
    List.zipWith_map_right, List.zipWith_self]
  exact (List.sum_toFinset _ hn).symm

/-- The directed-chain hypothesis supplies every cyclic reassignment arc. -/
theorem formPerm_cycle_arc {arc : L → L → Prop} (x : L) (rest : List L)
    (hn : (x :: rest).Nodup) (hc : (x :: rest ++ [x]).IsChain arc)
    {y : L} (hy : y ∈ x :: rest) : arc y ((x :: rest).formPerm y) := by
  obtain ⟨n, hnlen, hnget⟩ := List.mem_iff_getElem.mp hy
  subst y
  have hlen : n < rest.length + 1 := by simpa using hnlen
  have hidx := List.isChain_iff_getElem.mp hc n (by simp; omega)
  change arc (((x :: rest) ++ [x])[n]'(by simp; omega))
    (((x :: rest) ++ [x])[n + 1]'(by simp; omega)) at hidx
  have hfirst : (((x :: rest) ++ [x])[n]'(by simp; omega)) = (x :: rest)[n] :=
    List.getElem_append_left hnlen
  rw [hfirst] at hidx
  by_cases hnext : n + 1 < (x :: rest).length
  · rw [List.formPerm_apply_lt_getElem _ hn n hnext]
    have hsecond : (((x :: rest) ++ [x])[n + 1]'(by simp; omega)) =
        (x :: rest)[n + 1] := List.getElem_append_left hnext
    rwa [hsecond] at hidx
  · have hlast : n = rest.length := by simp at hnlen hnext; omega
    subst n
    rw [List.formPerm_apply_getElem_length]
    simpa using hidx

end CyclicLists

namespace Assignment
variable [Fintype L] {allowed : L → R → Prop}

/-- Optimality itself excludes negative simple exchange cycles. -/
theorem minimum_no_negative_cycles (cost : L → R → ℝ) (f : Assignment allowed)
    (hmin : f.IsMinimum cost) : NoNegativeSimpleCycles f.exchangeArc (f.exchangeCost cost) := by
  classical
  intro x rest hn hc
  let e := (x :: rest).formPerm
  have hallow : ∀ y, allowed y (f.map (e y)) := by
    intro y
    by_cases hy : y ∈ x :: rest
    · exact formPerm_cycle_arc x rest hn hc hy
    · have he := List.formPerm_apply_of_notMem hy
      simpa [e, he] using f.admissible y
  have hsum := minimum_exchange_sum_nonneg cost f hmin e hallow
  have hrestrict : ∑ y ∈ (x :: rest).toFinset, f.exchangeCost cost y (e y) =
      ∑ y, f.exchangeCost cost y (e y) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hyn : y ∉ x :: rest := by simpa using hy
    have he := List.formPerm_apply_of_notMem hyn
    simp [e, he]
  rw [routeCost_close_formPerm _ x rest hn]
  change 0 ≤ ∑ y ∈ (x :: rest).toFinset, f.exchangeCost cost y (e y)
  rw [hrestrict]
  exact hsum

/-- Minimum-cost assignments admit actual finite exchange potentials. -/
theorem minimum_has_exchange_potentials (cost : L → R → ℝ) (f : Assignment allowed)
    (hmin : f.IsMinimum cost) :
    ∃ p : L → ℝ, ∀ x y, allowed x (f.map y) →
      p y ≤ p x + cost x (f.map y) - cost y (f.map y) := by
  refine ⟨potential f.exchangeArc (f.exchangeCost cost), ?_⟩
  intro x y hxy
  have h := potential_arc_le (minimum_no_negative_cycles cost f hmin) hxy
  simpa [exchangeCost, sub_eq_add_neg, add_assoc] using h

/-- All candidate right potentials allowed by one forward assignment arc. -/
noncomputable def rightCandidates (cost : L → R → ℝ) (p : L → ℝ) (y : R) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun x => allowed x y).image fun x => p x + cost x y

noncomputable def rightPotential (cost : L → R → ℝ) (p : L → ℝ) (y : R) : ℝ :=
  if h : (rightCandidates (allowed := allowed) cost p y).Nonempty then
    (rightCandidates (allowed := allowed) cost p y).min' h else 0

/-- Every allowed forward arc obeys the bipartite potential inequality. -/
theorem rightPotential_le (cost : L → R → ℝ) (p : L → ℝ) {x : L} {y : R}
    (hxy : allowed x y) : rightPotential (allowed := allowed) cost p y ≤ p x + cost x y := by
  classical
  have hmem : p x + cost x y ∈ rightCandidates (allowed := allowed) cost p y := by
    exact Finset.mem_image.mpr ⟨x, by simp [hxy], rfl⟩
  have hn : (rightCandidates (allowed := allowed) cost p y).Nonempty := ⟨_, hmem⟩
  rw [rightPotential, dif_pos hn]
  exact Finset.min'_le _ _ hmem

/-- Exchange potentials make every matched arc tight, including its reverse residual arc. -/
theorem rightPotential_matched (cost : L → R → ℝ) (f : Assignment allowed) (p : L → ℝ)
    (hp : ∀ x y, allowed x (f.map y) →
      p y ≤ p x + cost x (f.map y) - cost y (f.map y)) (y : L) :
    rightPotential (allowed := allowed) cost p (f.map y) = p y + cost y (f.map y) := by
  classical
  apply le_antisymm (rightPotential_le cost p (f.admissible y))
  have hmem : p y + cost y (f.map y) ∈ rightCandidates (allowed := allowed) cost p (f.map y) := by
    exact Finset.mem_image.mpr ⟨y, by simp [f.admissible y], rfl⟩
  have hn : (rightCandidates (allowed := allowed) cost p (f.map y)).Nonempty := ⟨_, hmem⟩
  rw [rightPotential, dif_pos hn]
  apply Finset.le_min'
  intro value hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  have hxy : allowed x (f.map y) := (Finset.mem_filter.mp hx).2
  have h := hp x y hxy
  linarith

/-- A proved residual-potential certificate for minimum covering assignments. -/
theorem minimum_has_bipartite_potentials (cost : L → R → ℝ) (f : Assignment allowed)
    (hmin : f.IsMinimum cost) :
    ∃ pL : L → ℝ, ∃ pR : R → ℝ,
      (∀ x y, allowed x y → pR y ≤ pL x + cost x y) ∧
      ∀ x, pR (f.map x) = pL x + cost x (f.map x) := by
  obtain ⟨p, hp⟩ := minimum_has_exchange_potentials cost f hmin
  exact ⟨p, rightPotential (allowed := allowed) cost p,
    fun _ _ h => rightPotential_le cost p h, rightPotential_matched cost f p hp⟩

end Assignment

assert_no_sorry Assignment.minimum_no_negative_cycles
assert_no_sorry Assignment.minimum_has_exchange_potentials
#print axioms Assignment.minimum_has_exchange_potentials
assert_no_sorry Assignment.minimum_has_bipartite_potentials
#print axioms Assignment.minimum_has_bipartite_potentials

end HadwigerConstant.Paths.MinCost
