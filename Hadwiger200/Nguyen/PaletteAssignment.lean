import Mathlib

/-!
# Palette overlap and the drop/swap step in Nguyen's reduction

A block of at least three stable parts has nonempty available palettes whose
cardinalities sum to more than the free palette size. Two parts can share a
colour. Dropping any other part leaves at most blockLength−2 colours. Swapping
that uncoloured part to the last position is then just a permutation.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u

/-- More total palette memberships than available colours force a shared
colour in two distinct parts. -/
theorem exists_common_colour_of_sum_card_gt {I : Type u} [Fintype I] [DecidableEq I]
    (C : Finset ℕ) (L : I → Finset ℕ) (hLC : ∀ i, L i ⊆ C)
    (hsum : C.card < ∑ i : I, (L i).card) :
    ∃ i j : I, i ≠ j ∧ ∃ c, c ∈ L i ∧ c ∈ L j := by
  by_contra hn
  have hdisjoint : Pairwise fun i j => Disjoint (L i) (L j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro c hci hcj
    exact hn ⟨i, j, hij, c, hci, hcj⟩
  have hcard : (Finset.univ.biUnion L).card = ∑ i : I, (L i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisjoint hij)
  have hsubset : Finset.univ.biUnion L ⊆ C := by
    intro c hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
    exact hLC i hi
  have hbound := Finset.card_le_card hsubset
  omega

/-- A repeated colour on two actual indices saves at least one colour
on the exact finite set of indices under consideration. -/
theorem image_card_le_sub_one_of_equal_pair {I : Type u} [DecidableEq I]
    (S : Finset I) (f : I → ℕ) (i j : I) (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (heq : f i = f j) : (S.image f).card ≤ S.card - 1 := by
  have hle : (S.image f).card ≤ S.card := Finset.card_image_le
  have hne : (S.image f).card ≠ S.card := by
    intro h
    have hinj := Finset.card_image_iff.mp h
    exact hij (hinj hi hj heq)
  omega

/-- The common-colour block construction in Nguyen Claim4.7, combining
its three cases into the same choice of an omitted part outside the pair. -/
theorem colour_block_except_one {I : Type u} [Fintype I] [DecidableEq I]
    (C : Finset ℕ) (L : I → Finset ℕ) (hLC : ∀ i, L i ⊆ C)
    (hL : ∀ i, (L i).Nonempty) (hcard : 3 ≤ Fintype.card I)
    (hsum : C.card < ∑ i : I, (L i).card) :
    ∃ omitted : I, ∃ f : I → ℕ, (∀ i, f i ∈ L i) ∧
      ((Finset.univ.erase omitted).image f).card ≤ Fintype.card I - 2 := by
  obtain ⟨i, j, hij, c, hci, hcj⟩ := exists_common_colour_of_sum_card_gt C L hLC hsum
  have hpair : ({i, j} : Finset I).card < (Finset.univ : Finset I).card := by
    simp only [Finset.card_univ]
    have hp : ({i, j} : Finset I).card = 2 := by simp [hij]
    omega
  obtain ⟨omitted, _, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair
  have hoi : omitted ≠ i := by intro h; subst omitted; exact hout (by simp)
  have hoj : omitted ≠ j := by intro h; subst omitted; exact hout (by simp)
  let f : I → ℕ := fun a => if a = i ∨ a = j then c else (hL a).choose
  have hf (a : I) : f a ∈ L a := by
    by_cases hai : a = i
    · subst a
      simpa only [f, true_or, if_true] using hci
    · by_cases haj : a = j
      · subst a
        simpa only [f, or_true, if_true] using hcj
      · simpa only [f, hai, haj, or_self, if_false] using (hL a).choose_spec
  have heq : f i = f j := by simp [f]
  have hi : i ∈ (Finset.univ : Finset I).erase omitted :=
    Finset.mem_erase.mpr ⟨hoi.symm, Finset.mem_univ _⟩
  have hj : j ∈ (Finset.univ : Finset I).erase omitted :=
    Finset.mem_erase.mpr ⟨hoj.symm, Finset.mem_univ _⟩
  have hbound := image_card_le_sub_one_of_equal_pair (Finset.univ.erase omitted) f i j hi hj hij heq
  rw [Finset.card_erase_of_mem (Finset.mem_univ omitted), Finset.card_univ] at hbound
  exact ⟨omitted, f, hf, by simpa only [Nat.sub_sub] using hbound⟩

end

end HadwigerConstant.Nguyen
