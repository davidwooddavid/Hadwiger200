import HadwigerConstant.Graph.SamplingSurvivors
import HadwigerConstant.Probability.UniformChoice
import HadwigerConstant.Probability.ProductMaps

/-!
# The actual uniform allocation and its deterministic sensitivities

Paper `sg:concentration` gives every vertex one fresh independent seed and
allocates the vertex uniformly among the specified copies that contain it.
The finite seeds below have exactly this joint conditional law. All sensitivity
statements hold for every seed value. The weighting is held fixed, as it is
after the specified surviving copy has been conditioned on in the manuscript.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped BigOperators Classical symmDiff

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- One independent finite allocation seed per vertex in `sg:concentration`. -/
abbrev Seeds (V : Type u) (q : ℕ) := V → AllocationSeed q

/-- The actual independent joint seed law in paper `sg:concentration`. -/
def seedLaw (V : Type u) [Fintype V] (q : ℕ) : PMF (Seeds V q) :=
  productPMF (fun _ : V => allocationSeedLaw q)

/-- The specified copies that contain a vertex in paper `sg:concentration`. -/
def eligibleCopies {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V) (v : V) :
    Finset (Fin q) := C.filter (fun i => v ∈ W i)

/-- One fixed seed allocates a vertex, with no allocation outside the union,
as in paper `sg:concentration`. -/
def chooseCopy {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V) (v : V)
    (seed : AllocationSeed q) : Option (Fin q) :=
  if h : (eligibleCopies C W v).Nonempty then some (selectEligible _ h seed) else none

/-- The allocations of all vertices, conditional on all copies in `sg:concentration`. -/
def allocationVector {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (seeds : Seeds V q) : V → Option (Fin q) := fun v => chooseCopy C W v (seeds v)

omit [Fintype V] in
/-- Given all copies, each contained vertex is allocated exactly uniformly
among its eligible copies in paper `sg:concentration`. -/
theorem chooseCopy_law_of_nonempty {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (v : V) (h : (eligibleCopies C W v).Nonempty) :
    (allocationSeedLaw q).map (chooseCopy C W v) =
      (PMF.uniformOfFinset (eligibleCopies C W v) h).map some := by
  have hfun : chooseCopy C W v = some ∘ selectEligible (eligibleCopies C W v) h := by
    funext seed
    simp only [chooseCopy, dif_pos h]
    rfl
  rw [hfun, ← PMF.map_comp, selectEligible_law]

omit [Fintype V] in
/-- A vertex outside every specified copy is unassigned with probability one
in paper `sg:concentration`. -/
theorem chooseCopy_law_of_empty {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (v : V) (h : ¬ (eligibleCopies C W v).Nonempty) :
    (allocationSeedLaw q).map (chooseCopy C W v) = PMF.pure none := by
  have hfun : chooseCopy C W v = fun _ => none := by
    funext seed
    simp only [chooseCopy, dif_neg h]
  rw [hfun]
  exact PMF.map_const _ _

/-- Given all copies, the allocations at different vertices have the exact
product of their prescribed conditional laws in paper `sg:concentration`. -/
theorem allocationVector_joint_law {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V) :
    (seedLaw V q).map (allocationVector C W) =
      productPMF (fun v : V => (allocationSeedLaw q).map (chooseCopy C W v)) :=
  productPMF_map_coordinates (fun _ : V => allocationSeedLaw q) (chooseCopy C W)

omit [Fintype V] in
/-- Identical containing-copy sets give identical allocations for every fixed
seed, as required by the coupling in paper `sg:concentration`. -/
theorem chooseCopy_eq_of_membership_iff {q : ℕ} (C : Finset (Fin q))
    (W W' : Fin q → Finset V) (v : V) (h : ∀ i, v ∈ W i ↔ v ∈ W' i)
    (seed : AllocationSeed q) : chooseCopy C W v seed = chooseCopy C W' v seed := by
  have heq : eligibleCopies C W v = eligibleCopies C W' v := by
    ext i
    simp only [eligibleCopies, Finset.mem_filter, h i]
  simp only [chooseCopy, heq]

/-- The contribution of one vertex to the fixed-copy weight in `sg:concentration`. -/
def allocationContribution {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (i : Fin q) (w : V → ℝ) (seeds : Seeds V q) (v : V) : ℝ :=
  if chooseCopy C W v (seeds v) = some i then w v else 0

/-- The actual `[0,1]`-weighted allocation total in paper `sg:concentration`. -/
def allocationWeight {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (i : Fin q) (w : V → ℝ) (seeds : Seeds V q) : ℝ :=
  ∑ v, allocationContribution C W i w seeds v

omit [Fintype V] in
/-- Every individual contribution lies in `[0,1]` in `sg:concentration`. -/
theorem allocationContribution_bounds {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (i : Fin q) (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1)
    (seeds : Seeds V q) (v : V) :
    allocationContribution C W i w seeds v ∈ Set.Icc 0 1 := by
  unfold allocationContribution
  split_ifs
  · exact hw v
  · norm_num

/-- Altering `[0,1]` contributions only on `U` changes their total by at most
`|U|`, as used twice in the allocation proof of `sg:concentration`. -/
theorem abs_sum_sub_le_card_of_agree_off (F G : V → ℝ) (U : Finset V)
    (hF : ∀ v, F v ∈ Set.Icc 0 1) (hG : ∀ v, G v ∈ Set.Icc 0 1)
    (hag : ∀ v, v ∉ U → F v = G v) : |(∑ v, F v) - ∑ v, G v| ≤ U.card := by
  have hupper (v : V) : F v - G v ≤ if v ∈ U then 1 else 0 := by
    by_cases h : v ∈ U
    · rw [if_pos h]
      linarith [(hF v).2, (hG v).1]
    · rw [if_neg h, hag v h]
      simp
  have hlower (v : V) : G v - F v ≤ if v ∈ U then 1 else 0 := by
    by_cases h : v ∈ U
    · rw [if_pos h]
      linarith [(hG v).2, (hF v).1]
    · rw [if_neg h, hag v h]
      simp
  have hcount : (∑ v : V, if v ∈ U then (1 : ℝ) else 0) = U.card := by simp
  have hu := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hupper v)
  have hl := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hlower v)
  rw [Finset.sum_sub_distrib, hcount] at hu hl
  rw [abs_le]
  constructor <;> linarith

/-- Changing containing-copy memberships only on `U` changes the allocation
weight by at most `|U|` for every fixed seed value in `sg:concentration`. -/
theorem allocationWeight_change_le {q : ℕ} (C : Finset (Fin q)) (W W' : Fin q → Finset V)
    (i : Fin q) (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (seeds : Seeds V q)
    (U : Finset V) (hW : ∀ v, v ∉ U → ∀ j, v ∈ W j ↔ v ∈ W' j) :
    |allocationWeight C W i w seeds - allocationWeight C W' i w seeds| ≤ U.card := by
  apply abs_sum_sub_le_card_of_agree_off _ _ U
    (allocationContribution_bounds C W i w hw seeds)
    (allocationContribution_bounds C W' i w hw seeds)
  intro v hv
  simp only [allocationContribution, chooseCopy_eq_of_membership_iff C W W' v (hW v hv)]

/-- Changing one vertex's seed changes the fixed-copy weight by at most one,
for all seed values, as required in paper `sg:concentration`. -/
theorem allocationWeight_seed_change_le {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (i : Fin q) (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1)
    (seeds seeds' : Seeds V q) (v₀ : V) (hag : ∀ v, v ≠ v₀ → seeds v = seeds' v) :
    |allocationWeight C W i w seeds - allocationWeight C W i w seeds'| ≤ 1 := by
  have h := abs_sum_sub_le_card_of_agree_off _ _ ({v₀} : Finset V)
    (allocationContribution_bounds C W i w hw seeds)
    (allocationContribution_bounds C W i w hw seeds') (by
      intro v hv
      have hne : v ≠ v₀ := by simpa only [Finset.mem_singleton] using hv
      simp only [allocationContribution, hag v hne])
  simpa only [allocationWeight, Finset.card_singleton, Nat.cast_one] using h

/-- Changing one original independent-set sample changes the allocation
weight by at most `2σ` for every fixed seed value in `sg:concentration`. -/
theorem allocationWeight_sample_change_le {q N : ℕ} (C : Finset (Fin q))
    (E : Fin N → Finset V) (I J : Fin q × Fin N → Finset V) (s : Fin q × Fin N)
    (hag : ∀ k, k ≠ s → I k = J k) (σ : ℕ) (hI : (I s).card ≤ σ) (hJ : (J s).card ≤ σ)
    (i : Fin q) (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (seeds : Seeds V q) :
    |allocationWeight C (copiedSurvivors E I) i w seeds -
      allocationWeight C (copiedSurvivors E J) i w seeds| ≤ 2 * (σ : ℝ) := by
  have h := allocationWeight_change_le C (copiedSurvivors E I) (copiedSurvivors E J)
    i w hw seeds (I s ∪ J s) (fun v hv j => copiedSurvivors_mem_iff_off_changed E I J s hag v hv j)
  have hcard : ((I s ∪ J s).card : ℝ) ≤ 2 * (σ : ℝ) := by
    have hcardNat := Finset.card_union_le (I s) (J s)
    have hbound : (I s ∪ J s).card ≤ 2 * σ := by omega
    exact_mod_cast hbound
  exact h.trans hcard

end

end HadwigerConstant.SmallGraphs
