import HadwigerConstant.Probability.ProductMaps
import HadwigerConstant.Probability.Conditioning

/-!
# A specified copy and all remaining samples

Paper `sg:concentration` conditions on one surviving copy while retaining all
original samples in the other copies and all independent allocation seeds.
This file splits the actual product into precisely those blocks, including
the non-injective surviving-set observation of the specified copy.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v w z

/-- Split the specified copy from the actual product in `sg:concentration`. -/
def splitCoordinateEquiv {ι : Type v} [DecidableEq ι] (α : Type u) (i : ι) :
    (ι → α) ≃ α × ({j : ι // j ≠ i} → α) where
  toFun a := (a i, fun j => a j.val)
  invFun a j := if h : j = i then a.1 else a.2 ⟨j, h⟩
  left_inv a := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv a := by
    rcases a with ⟨a, rest⟩
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

/-- One copy is independent of the full vector of all other original copies
in paper `sg:concentration`. This is equality of full PMFs. -/
theorem productPMF_splitCoordinate {ι : Type v} [Fintype ι] [DecidableEq ι]
    {α : Type u} [Fintype α] (p : ι → PMF α) (i : ι) :
    (productPMF p).map (splitCoordinateEquiv α i) =
      pairPMF (p i) (productPMF (fun j : {j : ι // j ≠ i} => p j.val)) := by
  apply PMF.ext
  rintro ⟨a, rest⟩
  rw [map_equiv_apply, productPMF_apply, pairPMF_apply, productPMF_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun j => p j ((splitCoordinateEquiv α i).symm (a, rest) j)) i]
  have hfirst : (splitCoordinateEquiv α i).symm (a, rest) i = a := by simp [splitCoordinateEquiv]
  rw [hfirst]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp [splitCoordinateEquiv, j.property]

/-- Observing the surviving set of one copy leaves the entire other-copy
sample vector independent with its original law in `sg:concentration`. -/
theorem productPMF_observe_split {ι : Type v} [Fintype ι] [DecidableEq ι]
    {α : Type u} {β : Type w} [Fintype α] [Fintype β]
    (p : ι → PMF α) (i : ι) (f : α → β) :
    (productPMF p).map (fun a => (f (a i), fun j : {j : ι // j ≠ i} => a j.val)) =
      pairPMF ((p i).map f) (productPMF (fun j : {j : ι // j ≠ i} => p j.val)) := by
  change (productPMF p).map ((fun a => (f a.1, a.2)) ∘ splitCoordinateEquiv α i) = _
  rw [← PMF.map_comp, productPMF_splitCoordinate, pairPMF_map_first]

/-- Reassociation of actual independent blocks used for samples and seeds
in paper `sg:concentration`. -/
theorem pairPMF_assoc {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [Fintype β] [Fintype γ] (p : PMF α) (q : PMF β) (r : PMF γ) :
    (pairPMF (pairPMF p q) r).map (Equiv.prodAssoc α β γ) = pairPMF p (pairPMF q r) := by
  apply PMF.ext
  rintro ⟨a, b, c⟩
  rw [map_equiv_apply]
  change (p a * q b) * r c = p a * (q b * r c)
  exact mul_assoc _ _ _

/-- The actual observed coordinate, all other original samples and all
independent seeds in paper `sg:concentration`. -/
def observeCoordinateWithExtra {ι : Type v} [DecidableEq ι]
    {α : Type u} {β : Type w} {γ : Type z} (i : ι) (f : α → β)
    (a : (ι → α) × γ) : β × (({j : ι // j ≠ i} → α) × γ) :=
  (f (a.1 i), (fun j => a.1 j.val, a.2))

/-- The specified surviving set is independent of all remaining original
samples and all allocation seeds in paper `sg:concentration`, as a joint-PMF identity. -/
theorem pairPMF_observeCoordinateWithExtra {ι : Type v} [Fintype ι] [DecidableEq ι]
    {α : Type u} {β : Type w} {γ : Type z} [Fintype α] [Fintype β] [Fintype γ]
    (p : ι → PMF α) (r : PMF γ) (i : ι) (f : α → β) :
    (pairPMF (productPMF p) r).map (observeCoordinateWithExtra i f) =
      pairPMF ((p i).map f)
        (pairPMF (productPMF (fun j : {j : ι // j ≠ i} => p j.val)) r) := by
  change (pairPMF (productPMF p) r).map
    ((Equiv.prodAssoc β ({j : ι // j ≠ i} → α) γ) ∘
      (fun a => ((f (a.1 i), fun j : {j : ι // j ≠ i} => a.1 j.val), a.2))) = _
  rw [← PMF.map_comp]
  have hfirst := pairPMF_map_first (productPMF p) r
    (fun a : ι → α => (f (a i), fun j : {j : ι // j ≠ i} => a j.val))
  rw [hfirst, productPMF_observe_split, pairPMF_assoc]

end

end HadwigerConstant.Probability
