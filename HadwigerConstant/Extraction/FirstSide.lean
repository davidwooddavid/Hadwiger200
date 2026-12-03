import HadwigerConstant.Extraction.SeparatorCost

/-!
# Forbidden colours on the first separator side

In paper Lemma7.1, separator vertices must avoid colours of their
precoloured neighbours in the second open side. This file constructs
those sets and verifies their exact size and cost budgets.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {U : Finset V}

/-- The far-side precoloured neighbour colours in the proof of7.1. -/
noncomputable def farColors (G : SimpleGraph V) (A R : Finset V)
    (f : V → Color) (x : V) : Finset Color := by
  classical
  exact ((A ∩ R).filter (fun y => G.Adj y x)).image f

/-- The modified forbidden sets on the first separator side of7.1. -/
noncomputable def firstForbidden (G : SimpleGraph V) (A R Z : Finset V)
    (f : V → Color) (B : V → Finset Color) (x : V) : Finset Color :=
  if x ∈ Z then B x ∪ farColors G A R f x else B x

omit [DecidableEq Color] in
/-- The cost on a region includes k times its number of precoloured vertices. -/
theorem precolored_cost_le (k : ℕ) (A R : Finset V) (B : V → Finset Color) :
    k * (A ∩ R).card ≤ cost k A B R := by
  have hi : (∑ x ∈ A ∩ R, vertexCost k A B x) = k * (A ∩ R).card := by
    calc
      _ = ∑ _x ∈ A ∩ R, k := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [vertexCost, (Finset.mem_inter.mp hx).1]
      _ = _ := by simp [Nat.mul_comm]
  rw [← hi]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- A prescribed far-side precolour is included exactly when it is a
neighbour colour at a separator vertex. -/
theorem mem_firstForbidden {A R Z : Finset V} {f : V → Color}
    {B : V → Finset Color} {x y : V} (hx : x ∈ Z)
    (hyA : y ∈ A) (hyR : y ∈ R) (hyx : G.Adj y x) :
    f y ∈ firstForbidden G A R Z f B x := by
  classical
  simp only [firstForbidden, if_pos hx, Finset.mem_union]
  right
  exact Finset.mem_image.mpr ⟨y,
    Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hyA, hyR⟩, hyx⟩, rfl⟩

/-- Every original forbidden colour remains forbidden on the first side. -/
theorem subset_firstForbidden (A R Z : Finset V) (f : V → Color)
    (B : V → Finset Color) (x : V) : B x ⊆ firstForbidden G A R Z f B x := by
  classical
  by_cases hx : x ∈ Z
  · simp [firstForbidden, hx]
  · simp [firstForbidden, hx]

/-- At most one colour is added for each far-side precoloured vertex. -/
theorem card_firstForbidden_le (A R Z : Finset V) (f : V → Color)
    (B : V → Finset Color) (x : V) :
    (firstForbidden G A R Z f B x).card ≤
      (B x).card + if x ∈ Z then (A ∩ R).card else 0 := by
  classical
  by_cases hx : x ∈ Z
  · simp only [firstForbidden, if_pos hx]
    have hi : (farColors G A R f x).card ≤ (A ∩ R).card := by
      exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hi _)
  · simp [firstForbidden, hx]

/-- The first modified instance costs no more than the original budget.
The far-side cost pays for all colours added at separator vertices. -/
theorem first_cost_le (S : VertexSplit G U) (A : Finset V) (f : V → Color)
    (B : V → Finset Color) (k : ℕ) (hcut : S.cut.card < k) :
    cost k (A ∩ (S.left ∪ S.cut))
      (firstForbidden G A S.right S.cut f B) (S.left ∪ S.cut) ≤ cost k A B U := by
  classical
  let F := S.left ∪ S.cut
  have hpoint : ∀ x ∈ F,
      vertexCost k (A ∩ F) (firstForbidden G A S.right S.cut f B) x ≤
        vertexCost k A B x + if x ∈ S.cut then (A ∩ S.right).card else 0 := by
    intro x hx
    by_cases hxA : x ∈ A
    · simp [vertexCost, hxA, hx]
    · simpa [vertexCost, hxA] using card_firstForbidden_le A S.right S.cut f B x
  have hextra : (∑ x ∈ F, if x ∈ S.cut then (A ∩ S.right).card else 0) =
      S.cut.card * (A ∩ S.right).card := by
    rw [Finset.sum_ite_mem]
    have hZ : F ∩ S.cut = S.cut := Finset.inter_eq_right.mpr Finset.subset_union_right
    rw [hZ]
    simp
  have hbound : cost k (A ∩ F) (firstForbidden G A S.right S.cut f B) F ≤
      cost k A B F + S.cut.card * (A ∩ S.right).card := by
    have hs := Finset.sum_le_sum hpoint
    simpa only [Finset.sum_add_distrib, hextra, cost] using hs
  have hpay : S.cut.card * (A ∩ S.right).card ≤ cost k A B S.right := by
    exact (Nat.mul_le_mul_right _ hcut.le).trans (precolored_cost_le k A S.right B)
  have hsplit : cost k A B F + cost k A B S.right = cost k A B U := by
    calc
      _ = cost k A B (F ∪ S.right) := (cost_union k A B S.first_disjoint_right).symm
      _ = _ := congrArg (cost k A B) S.first_union_right
  exact hbound.trans (by omega)

omit [DecidableEq Color] in
/-- The light-side choice bounds the number of its precoloured vertices. -/
theorem far_precolored_card_le (S : VertexSplit G U) (A : Finset V)
    (B : V → Finset Color) (k : ℕ) (hk : 1 ≤ k)
    (hlight : cost k A B S.right ≤ k ^ 2) : (A ∩ S.right).card ≤ k := by
  have hp := precolored_cost_le k A S.right B
  by_contra hn
  have hl : k + 1 ≤ (A ∩ S.right).card := by omega
  have hmul := Nat.mul_le_mul_left k hl
  nlinarith

/-- Every modified forbidden set has size at most2k-1, so the heavy
promotion lemma applies before the induction hypothesis. -/
theorem first_forbidden_bound (S : VertexSplit G U) (A : Finset V)
    (f : V → Color) (B : V → Finset Color) (k : ℕ) (hk : 1 ≤ k)
    (hB : ∀ x ∈ U \ A, (B x).card < k)
    (hlight : cost k A B S.right ≤ k ^ 2) :
    ∀ x ∈ (S.left ∪ S.cut) \ (A ∩ (S.left ∪ S.cut)),
      (firstForbidden G A S.right S.cut f B x).card ≤ 2 * k - 1 := by
  classical
  intro x hx
  obtain ⟨hxF, hxA'⟩ := Finset.mem_sdiff.mp hx
  have hxU := (Finset.union_subset S.left_subset S.cut_subset) hxF
  have hxA : x ∉ A := fun h => hxA' (Finset.mem_inter.mpr ⟨h, hxF⟩)
  have hb := hB x (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)
  have hf := far_precolored_card_le S A B k hk hlight
  have hc := card_firstForbidden_le (G := G) A S.right S.cut f B x
  split_ifs at hc <;> omega

end HadwigerConstant.Extraction
