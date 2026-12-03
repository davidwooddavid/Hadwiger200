import HadwigerConstant.WoodExtremal.Vendor.Dense

/-!
# The random choice in the proof of Lemma 7

Section 3 of the paper.  The vertices `y₁, …, y_k` are chosen independently and uniformly at
random from `V(G')`; equivalently, `ω : Fin k → V(G')` is uniform among the `n'^k` such maps, and
the probability of an event is the number of maps `ω` in it divided by `n'^k`.  This file proves
the two probability bounds (Markov's inequality for the domination event, and the bound for the
adjacency events) and the union bound, in this counting form.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

section Sample

variable {T : Type u} [Fintype T] [DecidableEq T] (G : SimpleGraph T) [DecidableRel G.Adj]

/-- The number of vertices not in `N[{ω 1, …, ω k}]`, i.e. `|V(G') ∖ N_{G'}[Y]|`. -/
def undom {k : ℕ} (ω : Fin k → T) : ℕ :=
  (univ.filter (fun v => ∀ j, ω j ∉ cNbhd G v)).card

/-- The number of maps `ω : Fin k → T` with all values in `A` is `|A|^k`. -/
lemma card_maps_into (k : ℕ) (A : Finset T) :
    (univ.filter (fun ω : Fin k → T => ∀ j, ω j ∈ A)).card = A.card ^ k := by
  have : univ.filter (fun ω : Fin k → T => ∀ j, ω j ∈ A) = Fintype.piFinset (fun _ => A) := by
    ext ω; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- `∑_ω |V ∖ N[Y_ω]| ≤ n' q^k`: each `w` is undominated by at most `q^k` maps. -/
lemma sum_undom_le (q k : ℕ) (hq : ∀ x, (nonNbrs G x).card ≤ q) :
    ∑ ω : Fin k → T, undom G ω ≤ Fintype.card T * q ^ k := by
  have h1 : ∑ ω : Fin k → T, undom G ω =
      ∑ v : T, (univ.filter (fun ω : Fin k → T => ∀ j, ω j ∈ nonNbrs G v)).card := by
    unfold undom
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro ω _
    congr 1
    apply propext
    apply forall_congr'; intro j
    simp only [nonNbrs, mem_filter, mem_univ, true_and, mem_cNbhd, not_or]
  rw [h1]
  calc ∑ v : T, (univ.filter (fun ω : Fin k → T => ∀ j, ω j ∈ nonNbrs G v)).card
      ≤ ∑ _v : T, q ^ k := by
        apply sum_le_sum; intro v _
        rw [card_maps_into]
        exact Nat.pow_le_pow_left (hq v) k
    _ = Fintype.card T * q ^ k := by rw [sum_const, card_univ, smul_eq_mul]

/-- **Markov's inequality** for the domination event: the number of maps `ω` with
`|V ∖ N[Y_ω]| > (1 + 1/k) q^k n'^{1-k}` is at most `(k/(k+1)) n'^k`, i.e. this event has
probability at most `k/(k+1)` (here `q ≥ 1`, so the threshold is positive). -/
lemma markov_domination (q k : ℕ) (hk : 1 ≤ k) (hq1 : 1 ≤ q)
    (hq : ∀ x, (nonNbrs G x).card ≤ q) (hn : 0 < Fintype.card T) :
    ((univ.filter (fun ω : Fin k → T =>
        (1 + 1 / (k : ℝ)) * q ^ k / (Fintype.card T : ℝ) ^ (k - 1) < undom G ω)).card : ℝ) ≤
      (k / (k + 1 : ℝ)) * (Fintype.card T : ℝ) ^ k := by
  set n : ℝ := (Fintype.card T : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set τ : ℝ := (1 + 1 / (k : ℝ)) * q ^ k / n ^ (k - 1) with hτ
  have hτpos : 0 < τ := by
    have : (0 : ℝ) < q := by exact_mod_cast hq1
    positivity
  set B := univ.filter (fun ω : Fin k → T => τ < undom G ω)
  -- `|B| τ ≤ ∑_{ω ∈ B} undom ω ≤ ∑_ω undom ω ≤ n q^k`
  have h1 : (B.card : ℝ) * τ ≤ ∑ ω ∈ B, (undom G ω : ℝ) := by
    have : (B.card : ℝ) * τ = ∑ _ω ∈ B, τ := by rw [sum_const, nsmul_eq_mul]
    rw [this]
    exact sum_le_sum (fun ω hω => (mem_filter.mp hω).2.le)
  have h2 : ∑ ω ∈ B, (undom G ω : ℝ) ≤ ∑ ω : Fin k → T, (undom G ω : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have h3 : ∑ ω : Fin k → T, (undom G ω : ℝ) ≤ n * (q : ℝ) ^ k := by
    have := sum_undom_le G q k hq
    rw [hndef]; exact_mod_cast this
  have hB : (B.card : ℝ) * τ ≤ n * (q : ℝ) ^ k := by linarith
  -- `n q^k / τ = (k/(k+1)) n^k`
  have heq : n * (q : ℝ) ^ k = (k / (k + 1 : ℝ)) * n ^ k * τ := by
    rw [hτ]
    have hpow : n ^ k = n ^ (k - 1) * n := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp
  rw [heq] at hB
  exact le_of_mul_le_mul_right hB hτpos

/-- **The choice of `Y_i`** (union bound).  Suppose `q ≥ 1`, every vertex has at most `q`
non-neighbours, and sets `B a` (`a ∈ I`) satisfy `|B a| ≤ p_a n'` with
`∑_{a ∈ I} p_a^k < 1/(k+1)`.  Then some `ω` avoids all bad events: the domination event, and
the events `{ω 1, …, ω k} ⊆ B a`. -/
lemma exists_good_sample {ι : Type*} (q k : ℕ) (hk : 1 ≤ k) (hq1 : 1 ≤ q)
    (hq : ∀ x, (nonNbrs G x).card ≤ q) (hn : 0 < Fintype.card T)
    (I : Finset ι) (B : ι → Finset T) (p : ι → ℝ) (hp : ∀ a ∈ I, 0 ≤ p a)
    (hB : ∀ a ∈ I, ((B a).card : ℝ) ≤ p a * Fintype.card T)
    (hsum : ∑ a ∈ I, p a ^ k < 1 / (k + 1 : ℝ)) :
    ∃ ω : Fin k → T, (undom G ω : ℝ) ≤ (1 + 1 / (k : ℝ)) * q ^ k / (Fintype.card T : ℝ) ^ (k - 1) ∧
      ∀ a ∈ I, ∃ j, ω j ∉ B a := by
  set n : ℝ := (Fintype.card T : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast hn
  set Bad1 := univ.filter (fun ω : Fin k → T =>
    (1 + 1 / (k : ℝ)) * q ^ k / n ^ (k - 1) < undom G ω)
  set Bad2 : ι → Finset (Fin k → T) := fun a => univ.filter (fun ω => ∀ j, ω j ∈ B a)
  have h1 : (Bad1.card : ℝ) ≤ (k / (k + 1 : ℝ)) * n ^ k := markov_domination G q k hk hq1 hq hn
  have h2 : ∀ a ∈ I, ((Bad2 a).card : ℝ) ≤ p a ^ k * n ^ k := by
    intro a ha
    have : (Bad2 a).card = (B a).card ^ k := card_maps_into k (B a)
    rw [this]; push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB a ha) k
  -- the union of the bad events is smaller than the whole space
  have hunion : ((Bad1 ∪ I.biUnion Bad2).card : ℝ) < n ^ k := by
    have hc1 : ((Bad1 ∪ I.biUnion Bad2).card : ℝ) ≤ Bad1.card + ∑ a ∈ I, ((Bad2 a).card : ℝ) := by
      have := card_union_le Bad1 (I.biUnion Bad2)
      have h' := card_biUnion_le (s := I) (t := Bad2)
      have : (Bad1 ∪ I.biUnion Bad2).card ≤ Bad1.card + ∑ a ∈ I, (Bad2 a).card := by omega
      exact_mod_cast this
    have hc2 : ∑ a ∈ I, ((Bad2 a).card : ℝ) ≤ (∑ a ∈ I, p a ^ k) * n ^ k := by
      rw [sum_mul]; exact sum_le_sum h2
    have hnk : 0 < n ^ k := by positivity
    have hkk : (k / (k + 1 : ℝ)) + ∑ a ∈ I, p a ^ k < 1 := by
      have : (k / (k + 1 : ℝ)) + 1 / (k + 1) = 1 := by field_simp
      linarith
    nlinarith
  have hall : (univ : Finset (Fin k → T)).card = n ^ k := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hlt : (Bad1 ∪ I.biUnion Bad2).card < (univ : Finset (Fin k → T)).card := by
    have : ((Bad1 ∪ I.biUnion Bad2).card : ℝ) < (univ : Finset (Fin k → T)).card := by
      rw [hall]; exact hunion
    exact_mod_cast this
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ω, ?_, ?_⟩
  · by_contra h
    exact hω (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h⟩))
  · intro a ha
    by_contra h
    push Not at h
    exact hω (mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, h⟩⟩))

end Sample

end KtMinor45
