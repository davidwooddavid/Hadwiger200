import HadwigerConstant.Probability.FiniteEvents
import Mathlib.Logic.Equiv.Prod

/-!
# Transforming and grouping the actual sampling products

Paper `sg:concentration` groups original samples into independent copies and
then applies the survival function to each copy. These are equalities of actual
joint PMFs. The transformations retain all coincident preimages and preserve
the conditional laws needed for allocation.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v w

/-- Exact point masses under a finite-value bijection, used to group the
independent sampling blocks in paper `sg:concentration`. -/
theorem map_equiv_apply {α : Type u} {β : Type v} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  rw [PMF.map_apply]
  have heq (a : α) : b = e a ↔ a = e.symm b := by
    rw [eq_comm, e.apply_eq_iff_eq_symm_apply]
  simp only [heq]
  simp

/-- Separate functions of independent coordinates have exactly the product
of their pushed-forward laws in paper `sg:concentration`. -/
theorem productPMF_map_coordinates {ι : Type w} [Fintype ι] [DecidableEq ι]
    {A : ι → Type u} {B : ι → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (p : ∀ i, PMF (A i)) (f : ∀ i, A i → B i) :
    (productPMF p).map (fun a i => f i (a i)) = productPMF (fun i => (p i).map (f i)) := by
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_fintype, productPMF_apply]
  simp_rw [PMF.map_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : b = (fun i => f i (a i))
  · rw [if_pos hab]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun hab i)]
  · rw [if_neg hab]
    symm
    have hbad : ∃ i, b i ≠ f i (a i) := by
      by_contra h
      apply hab
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hbad
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

/-- The actual independent pair law is the usual PMF monadic product,
used to identify positive-probability conditioning in `sg:concentration`. -/
theorem pairPMF_eq_bind {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) : pairPMF p q = p.bind (fun a => q.map (fun b => (a, b))) := by
  apply PMF.ext
  rintro ⟨a, b⟩
  simp only [pairPMF_apply, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq]
  have hinner (a' : α) : (∑' b' : β, if a = a' ∧ b = b' then q b' else 0) =
      if a = a' then q b else 0 := by
    by_cases h : a = a'
    · simp [h]
    · simp [h]
  simp only [hinner, mul_ite, mul_zero]
  simp

/-- Applying the surviving-set function to one independent block leaves the
other block independent with its entire original law in `sg:concentration`. -/
theorem pairPMF_map_first {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [Fintype β] [Fintype γ] (p : PMF α) (q : PMF β) (f : α → γ) :
    (pairPMF p q).map (fun x => (f x.1, x.2)) = pairPMF (p.map f) q := by
  rw [pairPMF_eq_bind, pairPMF_eq_bind, PMF.map_bind, PMF.bind_map]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

/-- Grouping all original samples by copy preserves their actual joint law
in paper `sg:concentration`. -/
theorem productPMF_curry {ι : Type v} {J : Type w} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] {α : Type u} [Fintype α]
    (p : ι → J → PMF α) :
    (productPMF (fun k : ι × J => p k.1 k.2)).map (Equiv.curry ι J α) =
      productPMF (fun i => productPMF (p i)) := by
  apply PMF.ext
  intro a
  rw [map_equiv_apply, productPMF_apply]
  simp only [Equiv.curry, productPMF_apply, Fintype.prod_prod_type]
  rfl

end

end HadwigerConstant.Probability
