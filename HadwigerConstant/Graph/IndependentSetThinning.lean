import HadwigerConstant.Graph.IndependentSetKernel

/-!
# Exact independent-set marginal thinning

This is the first step of paper Lemma `sg:sampling`. A fresh two-outcome kernel
keeps or removes one selected vertex. Every other vertex marginal is unchanged.
Successive kernels therefore make all marginals exact without imposing an
independence condition on the original independent-set distribution.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Erasing a vertex preserves independence in the thinning step of `sg:sampling`. -/
private theorem erase_independent (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (v : V) :
    G.IsIndepSet (I.erase v : Set V) :=
  hI.mono (by intro x hx; exact Finset.mem_of_mem_erase hx)

/-- The one-vertex retention kernel for `sg:sampling`. Non-independent source sets
have zero input mass and receive an empty-set fallback law. -/
def vertexThinningKernel (G : SimpleGraph V) (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (I : Finset V) : IndependentSetDistribution G :=
  if hI : G.IsIndepSet (I : Set V) then
    (IndependentSetDistribution.pure G I hI).mix
      (IndependentSetDistribution.pure G (I.erase v) (erase_independent I hI v))
      t (1 - t) ht0 (sub_nonneg.mpr ht1) (by ring)
  else IndependentSetDistribution.pure G ∅ (by simp [SimpleGraph.IsIndepSet])

/-- The exact selected-vertex probability of the kernel in `sg:sampling`. -/
theorem vertexThinningKernel_marginal_self (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (vertexThinningKernel G v t ht0 ht1 I).marginal v = if v ∈ I then t else 0 := by
  simp [vertexThinningKernel, hI, IndependentSetDistribution.mix_marginal,
    IndependentSetDistribution.pure_marginal, mul_ite]

/-- All other vertex probabilities are unchanged by the kernel in `sg:sampling`. -/
theorem vertexThinningKernel_marginal_other (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (x : V) (hxv : x ≠ v) :
    (vertexThinningKernel G v t ht0 ht1 I).marginal x = if x ∈ I then 1 else 0 := by
  simp only [vertexThinningKernel, dif_pos hI, IndependentSetDistribution.mix_marginal,
    IndependentSetDistribution.pure_marginal]
  by_cases hx : x ∈ I <;> simp [Finset.mem_erase, hxv, hx]

/-- Apply one independent retention/removal kernel in `sg:sampling`. -/
def IndependentSetDistribution.thinVertex (p : IndependentSetDistribution G)
    (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IndependentSetDistribution G :=
  p.bind (vertexThinningKernel G v t ht0 ht1)

/-- The selected marginal is multiplied by the retention probability in `sg:sampling`. -/
theorem IndependentSetDistribution.thinVertex_marginal_self (p : IndependentSetDistribution G)
    (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (p.thinVertex v t ht0 ht1).marginal v = t * p.marginal v := by
  unfold IndependentSetDistribution.thinVertex
  rw [IndependentSetDistribution.marginal_bind]
  change (∑ I, p.weights.weight I * (vertexThinningKernel G v t ht0 ht1 I).marginal v) =
    t * ∑ I, if v ∈ I then p.weights.weight I else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : G.IsIndepSet (I : Set V)
  · rw [vertexThinningKernel_marginal_self v t ht0 ht1 I hI]
    by_cases hv : v ∈ I <;> simp [hv, mul_comm]
  · rw [p.weights.off_independent I hI]
    simp

/-- A one-vertex thinning preserves every other marginal in `sg:sampling`. -/
theorem IndependentSetDistribution.thinVertex_marginal_other (p : IndependentSetDistribution G)
    (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : V) (hxv : x ≠ v) :
    (p.thinVertex v t ht0 ht1).marginal x = p.marginal x := by
  unfold IndependentSetDistribution.thinVertex
  rw [IndependentSetDistribution.marginal_bind]
  change (∑ I, p.weights.weight I * (vertexThinningKernel G v t ht0 ht1 I).marginal x) =
    ∑ I, if x ∈ I then p.weights.weight I else 0
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : G.IsIndepSet (I : Set V)
  · rw [vertexThinningKernel_marginal_other v t ht0 ht1 I hI x hxv]
    by_cases hx : x ∈ I <;> simp [hx]
  · rw [p.weights.off_independent I hI]
    simp

/-- The exact-marginal thinning step of `sg:sampling`, proved by successive fresh
one-vertex kernels. It includes the null graph. -/
theorem exists_distribution_exact_marginals (p : IndependentSetDistribution G) (a : ℝ)
    (ha : 0 < a) (hp : ∀ x, a ≤ p.marginal x) :
    ∃ q : IndependentSetDistribution G, ∀ x, q.marginal x = a := by
  have aux (S : Finset V) : ∃ q : IndependentSetDistribution G,
      (∀ x ∈ S, q.marginal x = a) ∧ ∀ x ∉ S, a ≤ q.marginal x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨p, by simp, fun x _ => hp x⟩
    | @insert v S hvS ih =>
      obtain ⟨q, hqS, hqout⟩ := ih
      have hqv : a ≤ q.marginal v := hqout v hvS
      have hqpos : 0 < q.marginal v := ha.trans_le hqv
      let t : ℝ := a / q.marginal v
      have ht0 : 0 ≤ t := div_nonneg ha.le hqpos.le
      have ht1 : t ≤ 1 := (div_le_one hqpos).mpr hqv
      refine ⟨q.thinVertex v t ht0 ht1, ?_, ?_⟩
      · intro x hx
        obtain rfl | hxS := Finset.mem_insert.mp hx
        · rw [IndependentSetDistribution.thinVertex_marginal_self]
          exact div_mul_cancel₀ a (ne_of_gt hqpos)
        · have hxv : x ≠ v := by intro h; exact hvS (h ▸ hxS)
          rw [IndependentSetDistribution.thinVertex_marginal_other q v t ht0 ht1 x hxv]
          exact hqS x hxS
      · intro x hx
        have hxv : x ≠ v := by intro h; exact hx (h ▸ Finset.mem_insert_self v S)
        have hxS : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
        rw [IndependentSetDistribution.thinVertex_marginal_other q v t ht0 ht1 x hxv]
        exact hqout x hxS
  obtain ⟨q, hq, _⟩ := aux Finset.univ
  exact ⟨q, fun x => hq x (Finset.mem_univ x)⟩

end

end HadwigerConstant.Graph
