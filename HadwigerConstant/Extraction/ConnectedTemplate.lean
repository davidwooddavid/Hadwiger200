import HadwigerConstant.Extraction.SortedPrefix
import HadwigerConstant.Extraction.PartialColoring

/-!
# The choosable-host case of the extraction template

This is the constrained-prefix argument in the connected case of paper
Lemma `del:template` (7.1). For the specialization used by Lemma7.2,
the local host is m-choosable. The actual prefix is chosen and coloured,
and the remaining reduced lists are coloured and merged with it.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {L : V → Finset Color}

/-- The exact cost budget of the template bounds the precoloured set
by `2k` and the remaining forbidden-set sum by `k*(2k-|A|)`. -/
theorem template_budget_bounds (k : ℕ) (hk : 1 ≤ k) (a b : ℕ)
    (hbudget : k * a + b ≤ 2 * k ^ 2) :
    a ≤ 2 * k ∧ b ≤ k * (2 * k - a) := by
  have ha : a ≤ 2 * k := by
    by_contra h
    have hgt : 2 * k + 1 ≤ a := by omega
    have hmul := Nat.mul_le_mul_left k hgt
    nlinarith
  refine ⟨ha, ?_⟩
  have hsum : k * a + k * (2 * k - a) = 2 * k ^ 2 := by
    calc
      _ = k * (a + (2 * k - a)) := by ring
      _ = _ := by rw [Nat.add_sub_of_le ha]; ring
  omega

/-- The fully proved prefix/list-colouring case of Lemma7.1, with the
m-choosability hypothesis used in its specialization for extraction7.2.
All precolours and all forbidden colours are respected. -/
theorem extension_of_choosable_host (U A : Finset V) (_hAU : A ⊆ U)
    (f : V → Color) (hpre : IsPartialColoring G L A f) (B : V → Finset Color)
    (k m : ℕ) (hk : 1 ≤ k) (hm : 2 * k - 1 - prefixSlack k ≤ m)
    (hL : ∀ x ∈ U, m + templateLoss k ≤ (L x).card)
    (hB : ∀ x ∈ U \ A, (B x).card < k)
    (hbudget : k * A.card + (∑ x ∈ U \ A, (B x).card) ≤ 2 * k ^ 2)
    (hchoosable : Choosable (G.induce (U : Set V)) m) :
    ∃ g : V → Color, IsPartialColoring G L U g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ U \ A, g x ∉ B x := by
  classical
  obtain ⟨hA, hforbidden⟩ := template_budget_bounds k hk A.card
    (∑ x ∈ U \ A, (B x).card) hbudget
  let ell := 2 * k - A.card
  have hAell : A.card + ell = 2 * k := by dsimp [ell]; omega
  obtain ⟨P, hPS, hPbound, hremaining⟩ := exists_constrained_prefix (U \ A)
    (fun x => (B x).card) k ell hk hB hforbidden
  have hAP : Disjoint A P := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxP
    exact (Finset.mem_sdiff.mp (hPS hxP)).2 hxA
  have hcardAP : (A ∪ P).card = A.card + P.card := Finset.card_union_of_disjoint hAP
  have hprefix : A.card + P.card ≤ templateLoss k := by
    dsimp [templateLoss]
    omega
  have hmge : k ≤ m := by have hc := prefixSlack_lt k hk; omega
  have hprefixSize : ∀ x ∈ P, (B x).card + A.card + P.card ≤ (L x).card := by
    intro x hx
    have hsmall := hB x (hPS hx)
    have hlist := hL x (Finset.mem_sdiff.mp (hPS hx)).1
    omega
  obtain ⟨f', hf', hff, hfB⟩ := greedy_extension A P hAP f hpre B hprefixSize
  have hresidualSize : ∀ x ∈ U \ (A ∪ P),
      m + (B x).card + (A ∪ P).card ≤ (L x).card := by
    intro x hx
    obtain ⟨hxU, hxAP⟩ := Finset.mem_sdiff.mp hx
    have hxA : x ∉ A := fun h => hxAP (Finset.mem_union_left _ h)
    have hxP : x ∉ P := fun h => hxAP (Finset.mem_union_right _ h)
    have hxremain : x ∈ (U \ A) \ P := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, hxP⟩
    have hrest := hremaining x hxremain
    have hlist := hL x hxU
    rw [hcardAP]
    dsimp [templateLoss] at hlist
    omega
  obtain ⟨g, hg, hgf, hgB⟩ :=
    complete_of_choosable U (A ∪ P) f' hf' B m hchoosable hresidualSize
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx
    exact (hgf x (Finset.mem_union_left _ hx)).trans (hff x hx)
  · intro x hx
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    by_cases hxP : x ∈ P
    · rw [hgf x (Finset.mem_union_right _ hxP)]
      exact hfB x hxP
    · apply hgB x
      exact Finset.mem_sdiff.mpr ⟨hxU, by simp [hxA, hxP]⟩

end HadwigerConstant.Extraction
