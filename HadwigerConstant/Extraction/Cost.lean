import HadwigerConstant.Extraction.ConnectedTemplate

/-!
# Cost and promotion of heavy forbidden sets

Paper Lemma `del:template` charges k for a precoloured vertex and the
forbidden-set size otherwise. These finite-sum identities and the actual
greedy promotion of heavy vertices implement its separator bookkeeping.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V]

/-- The vertex cost used to choose the order of the separator sides. -/
def vertexCost (k : ℕ) (A : Finset V) (B : V → Finset Color) (x : V) : ℕ :=
  if x ∈ A then k else (B x).card

/-- The sum of paper7.1's costs on a finite vertex set. -/
def cost (k : ℕ) (A : Finset V) (B : V → Finset Color) (S : Finset V) : ℕ :=
  ∑ x ∈ S, vertexCost k A B x

/-- On an instance containing every precoloured vertex, the pointwise
cost is exactly the budget in the statement of Lemma7.1. -/
theorem cost_eq (k : ℕ) (U A : Finset V) (hAU : A ⊆ U) (B : V → Finset Color) :
    cost k A B U = k * A.card + ∑ x ∈ U \ A, (B x).card := by
  have h := Finset.sum_sdiff (f := vertexCost k A B) hAU
  have hA : (∑ x ∈ A, vertexCost k A B x) = k * A.card := by
    calc
      _ = ∑ _x ∈ A, k := Finset.sum_congr rfl (fun x hx => by simp [vertexCost, hx])
      _ = _ := by simp [Nat.mul_comm]
  have hrest : (∑ x ∈ U \ A, vertexCost k A B x) =
      ∑ x ∈ U \ A, (B x).card := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [vertexCost, (Finset.mem_sdiff.mp hx).2]
  dsimp [cost]
  omega

/-- Costs are monotone in the set whose vertices are charged. -/
theorem cost_mono (k : ℕ) (A : Finset V) (B : V → Finset Color)
    {S T : Finset V} (h : S ⊆ T) : cost k A B S ≤ cost k A B T :=
  Finset.sum_le_sum_of_subset h

/-- Disjoint regions have additive cost. -/
theorem cost_union (k : ℕ) (A : Finset V) (B : V → Finset Color)
    {S T : Finset V} (h : Disjoint S T) :
    cost k A B (S ∪ T) = cost k A B S + cost k A B T :=
  Finset.sum_union h

/-- The minimum m in7.1 gives its uniform list-size threshold. -/
theorem template_list_threshold (k m : ℕ) (hk : 1 ≤ k)
    (hm : 2 * k - 1 - prefixSlack k ≤ m) : 4 * k - 1 ≤ m + templateLoss k := by
  have hc := prefixSlack_lt k hk
  dsimp [templateLoss]
  omega

/-- Replacing every forbidden set of size at least k by a precolour
cannot increase the total cost. -/
theorem cost_promote_le (k : ℕ) (U A : Finset V) (B : V → Finset Color)
    (P : Finset V) (hP : ∀ x ∈ P, k ≤ (B x).card) :
    cost k (A ∪ P) B U ≤ cost k A B U := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hxA : x ∈ A
  · simp [vertexCost, hxA]
  · by_cases hxP : x ∈ P
    · simpa [vertexCost, hxA, hxP] using hP x hxP
    · simp [vertexCost, hxA, hxP]

/-- The heavy-forbidden promotion step in7.1 constructs actual
precolours and preserves all forbidden-colour requirements. -/
theorem promote_heavy [DecidableEq Color] {G : SimpleGraph V} {L : V → Finset Color}
    (U A : Finset V) (hAU : A ⊆ U) (f : V → Color)
    (hpre : IsPartialColoring G L A f) (B : V → Finset Color)
    (k m : ℕ) (hk : 1 ≤ k) (hm : 2 * k - 1 - prefixSlack k ≤ m)
    (hL : ∀ x ∈ U, m + templateLoss k ≤ (L x).card)
    (hB : ∀ x ∈ U \ A, (B x).card ≤ 2 * k - 1)
    (hbudget : cost k A B U ≤ 2 * k ^ 2) :
    ∃ P : Finset V, P ⊆ U \ A ∧
      ∃ g : V → Color, IsPartialColoring G L (A ∪ P) g ∧
        (∀ x ∈ A, g x = f x) ∧ (∀ x ∈ P, g x ∉ B x) ∧
        cost k (A ∪ P) B U ≤ 2 * k ^ 2 ∧
        ∀ x ∈ U \ (A ∪ P), (B x).card < k := by
  classical
  let P := (U \ A).filter (fun x => k ≤ (B x).card)
  have hPS : P ⊆ U \ A := Finset.filter_subset _ _
  have hheavy : ∀ x ∈ P, k ≤ (B x).card := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hAP : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxP
    exact (Finset.mem_sdiff.mp (hPS hxP)).2 hxA
  have hA' : A ∪ P ⊆ U := Finset.union_subset hAU
    (fun _ hx => (Finset.mem_sdiff.mp (hPS hx)).1)
  have hcost : cost k (A ∪ P) B U ≤ 2 * k ^ 2 :=
    (cost_promote_le k U A B P hheavy).trans hbudget
  have hcard : A.card + P.card ≤ 2 * k := by
    have hc := cost_eq k U (A ∪ P) hA' B
    have hc' : k * (A ∪ P).card ≤ 2 * k ^ 2 := by omega
    have hb := (template_budget_bounds k hk (A ∪ P).card 0 (by simpa using hc')).1
    rwa [Finset.card_union_of_disjoint hAP] at hb
  have hthreshold := template_list_threshold k m hk hm
  have hsize : ∀ x ∈ P, (B x).card + A.card + P.card ≤ (L x).card := by
    intro x hx
    have hb := hB x (hPS hx)
    have hl := hL x (Finset.mem_sdiff.mp (hPS hx)).1
    omega
  obtain ⟨g, hg, hgf, hgB⟩ := greedy_extension A P hAP f hpre B hsize
  refine ⟨P, hPS, g, hg, hgf, hgB, hcost, ?_⟩
  intro x hx
  obtain ⟨hxU, hxAP⟩ := Finset.mem_sdiff.mp hx
  have hxA : x ∉ A := fun ha => hxAP (Finset.mem_union_left _ ha)
  have hxP : x ∉ P := fun hp => hxAP (Finset.mem_union_right _ hp)
  have hnot : ¬ k ≤ (B x).card := by
    intro h
    exact hxP (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, h⟩)
  omega

end HadwigerConstant.Extraction
