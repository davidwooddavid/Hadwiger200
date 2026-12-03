import HadwigerConstant.Probability.FiniteEvents
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finite uniform allocation seeds

Paper `sg:concentration` assigns each vertex uniformly among the copies that
contain it, using one fresh independent seed per vertex. A seed below contains
a uniform finite index for each possible nonempty eligible-copy count. Its
whole finite law is uniform, and its cardinality is `q!`. Thus every fixed
eligible set receives exactly the paper's uniform allocation law. One fixed
seed also defines the allocation for all eligible sets, as needed by the
bounded-change argument when samples are changed.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v

/-- Mathlib's uniform finite law with explicit nonemptiness from its positive
cardinality, used to state allocation laws without hidden instances. -/
def finiteUniform (α : Type u) [Fintype α] (hα : 0 < Fintype.card α) : PMF α :=
  letI : Nonempty α := Fintype.card_pos_iff.mp hα
  PMF.uniformOfFintype α

/-- Exact uniform point mass used in the conditional allocation law of `sg:concentration`. -/
theorem finiteUniform_apply (α : Type u) [Fintype α] (hα : 0 < Fintype.card α) (a : α) :
    finiteUniform α hα a = (Fintype.card α : ENNReal)⁻¹ := by
  simp only [finiteUniform, PMF.uniformOfFintype_apply]

/-- A finite bijection preserves the exact uniform allocation law in `sg:concentration`. -/
theorem finiteUniform_map_equiv {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (e : α ≃ β) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β) :
    (finiteUniform α hα).map e = finiteUniform β hβ := by
  apply PMF.ext
  intro b
  rw [PMF.map_apply]
  have heq (a : α) : b = e a ↔ a = e.symm b := by
    rw [eq_comm, e.apply_eq_iff_eq_symm_apply]
  simp only [heq, finiteUniform_apply]
  simp [Fintype.card_congr e]

/-- Uniform choice on the actual subtype of an eligible set is the same law
as mathlib's uniform PMF on that finite set in `sg:concentration`. -/
theorem finiteUniform_subtype_val {α : Type u} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    (finiteUniform S (by simpa only [Fintype.card_coe] using hS.card_pos)).map Subtype.val =
      PMF.uniformOfFinset S hS := by
  apply PMF.ext
  intro a
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  by_cases ha : a ∈ S
  · let a' : S := ⟨a, ha⟩
    have heq (b : S) : a = b.val ↔ b = a' := by
      constructor
      · intro h
        exact Subtype.ext h.symm
      · intro h
        exact congrArg Subtype.val h.symm
    simp only [heq, finiteUniform_apply]
    simp [ha, Fintype.card_coe]
  · have heq (b : S) : a ≠ b.val := by
      intro h
      exact ha (h ▸ b.property)
    simp [heq, ha]

/-- The possible nonempty eligible-copy counts in paper `sg:concentration`. -/
abbrev AllocationSizes (q : ℕ) := ↥(Finset.Icc 1 q)

/-- One finite seed for a vertex in `sg:concentration`, usable for every possible
eligible set while all other random variables are held fixed. -/
abbrev AllocationSeed (q : ℕ) := ∀ c : AllocationSizes q, Fin c.val

/-- Every coordinate of an allocation seed has positive size in `sg:concentration`. -/
theorem allocationSize_pos {q : ℕ} (c : AllocationSizes q) : 0 < c.val := by
  have h := (Finset.mem_Icc.mp c.property).1
  omega

/-- The uniform coordinate law for a specified possible copy count in `sg:concentration`. -/
def allocationSizeLaw {q : ℕ} (c : AllocationSizes q) : PMF (Fin c.val) :=
  finiteUniform (Fin c.val) (by simpa only [Fintype.card_fin] using allocationSize_pos c)

/-- The actual independent finite seed law for one vertex in `sg:concentration`. -/
def allocationSeedLaw (q : ℕ) : PMF (AllocationSeed q) := productPMF allocationSizeLaw

/-- Each possible count reads an exactly uniform seed coordinate in `sg:concentration`. -/
theorem allocationSeedLaw_eval (q : ℕ) (c : AllocationSizes q) :
    (allocationSeedLaw q).map (Function.eval c) = allocationSizeLaw c :=
  productPMF_map_eval allocationSizeLaw c

/-- The single seed space is nonempty even when no copies are used. -/
theorem allocationSeed_card_pos (q : ℕ) : 0 < Fintype.card (AllocationSeed q) :=
  Fintype.card_pos_iff.mpr ⟨fun c => ⟨0, allocationSize_pos c⟩⟩

/-- The seed is a uniform finite replacement for the paper's `[0,1]` variable,
with exactly `q!` outcomes. -/
theorem allocationSeed_card (q : ℕ) : Fintype.card (AllocationSeed q) = q.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  trans ∏ c ∈ Finset.Icc 1 q, c
  · convert! Finset.prod_coe_sort (Finset.Icc 1 q) (fun c : ℕ => c) using 1
  · simpa only [Finset.Ico_add_one_right_eq_Icc] using Finset.prod_Ico_id_eq_factorial q

/-- The whole finite allocation seed is uniform, as required for the finite
realization of paper `sg:concentration`. -/
theorem allocationSeedLaw_uniform (q : ℕ) :
    allocationSeedLaw q = finiteUniform (AllocationSeed q) (allocationSeed_card_pos q) := by
  apply PMF.ext
  intro seed
  simp only [allocationSeedLaw, productPMF_apply, allocationSizeLaw, finiteUniform_apply,
    Fintype.card_fin]
  have hcard : (Fintype.card (AllocationSeed q) : ENNReal) =
      ∏ c : AllocationSizes q, (c.val : ENNReal) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Nat.cast_prod]
  rw [hcard, ENNReal.prod_inv_distrib (by intro i hi j hj hne; exact Or.inr (by simp))]

/-- The eligible-set cardinality identifies the seed coordinate in `sg:concentration`. -/
def eligibleSize {q : ℕ} (S : Finset (Fin q)) (hS : S.Nonempty) : AllocationSizes q :=
  ⟨S.card, Finset.mem_Icc.mpr ⟨hS.card_pos, by simpa using Finset.card_le_univ (s := S)⟩⟩

/-- Read one fixed finite seed using the increasing order of eligible copies
in paper `sg:concentration`. -/
def selectEligibleSubtype {q : ℕ} (S : Finset (Fin q)) (hS : S.Nonempty)
    (seed : AllocationSeed q) : S :=
  S.orderIsoOfFin rfl (seed (eligibleSize S hS))

/-- The conditional choice among the eligible copies is exactly uniform
in paper `sg:concentration`, as an equality of full PMFs. -/
theorem selectEligibleSubtype_law {q : ℕ} (S : Finset (Fin q)) (hS : S.Nonempty) :
    (allocationSeedLaw q).map (selectEligibleSubtype S hS) =
      finiteUniform S (by simpa only [Fintype.card_coe] using hS.card_pos) := by
  let c := eligibleSize S hS
  let e : Fin c.val ≃ S := (S.orderIsoOfFin rfl).toEquiv
  change (allocationSeedLaw q).map (e ∘ Function.eval c) = _
  rw [← PMF.map_comp, allocationSeedLaw_eval]
  exact finiteUniform_map_equiv e _ _

/-- The actual copy index selected by a vertex's fixed seed in `sg:concentration`. -/
def selectEligible {q : ℕ} (S : Finset (Fin q)) (hS : S.Nonempty) (seed : AllocationSeed q) : Fin q :=
  (selectEligibleSubtype S hS seed).val

/-- Exact conditional uniform allocation in paper `sg:concentration`, with
probability `1/|S|` for every containing copy and zero for every other copy. -/
theorem selectEligible_law {q : ℕ} (S : Finset (Fin q)) (hS : S.Nonempty) :
    (allocationSeedLaw q).map (selectEligible S hS) = PMF.uniformOfFinset S hS := by
  change (allocationSeedLaw q).map (Subtype.val ∘ selectEligibleSubtype S hS) = _
  rw [← PMF.map_comp, selectEligibleSubtype_law, finiteUniform_subtype_val]

end

end HadwigerConstant.Probability
