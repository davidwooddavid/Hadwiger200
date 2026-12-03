import Mathlib

/-!
# Removing bad members and one endpoint of every bad pair

The first-moment step in final:intermediate-density charges one deletion
for each unsuitable block and each nonadjacent suitable pair. Removing
the first endpoint of every bad pair realizes that charge literally.
-/

namespace HadwigerConstant.Combinatorics
open scoped BigOperators Classical
noncomputable section
universe u
variable {I : Type u} [Fintype I] [LinearOrder I]

def ascendingPairs : Finset (I × I) := Finset.univ.filter (fun ij => ij.1 < ij.2)

lemma twice_ascendingPairs_card : 2*(ascendingPairs (I := I)).card ≤ (Fintype.card I)^2 := by
  let L := ascendingPairs (I := I)
  let R := L.image Prod.swap
  have hR : R.card = L.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro ij hij hji
    have hlt := (Finset.mem_filter.mp hij).2
    obtain ⟨ji,hji,he⟩ := Finset.mem_image.mp hji
    have hgt := (Finset.mem_filter.mp hji).2
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp at he1 he2
    exact (not_lt_of_ge hlt.le) (he1 ▸ he2 ▸ hgt)
  have hc := (L ∪ R).card_le_univ
  rw [Finset.card_union_of_disjoint hdis, hR, Fintype.card_prod] at hc
  nlinarith

def badMembers (Good : I → Prop) : Finset I := Finset.univ.filter (fun i => ¬Good i)

def badPairs (Good : I → Prop) (Rel : I → I → Prop) : Finset (I × I) :=
  ascendingPairs.filter (fun ij => Good ij.1 ∧ Good ij.2 ∧ ¬Rel ij.1 ij.2)

def retainedMembers (Good : I → Prop) (Rel : I → I → Prop) : Finset I :=
  Finset.univ \ (badMembers Good ∪ (badPairs Good Rel).image Prod.fst)

lemma retainedMembers_good (Good : I → Prop) (Rel : I → I → Prop)
    {i : I} (hi : i ∈ retainedMembers Good Rel) : Good i := by
  by_contra hg
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))

lemma retainedMembers_related (Good : I → Prop) (Rel : I → I → Prop)
    (hRel : Std.Symm Rel) :
    Set.Pairwise (retainedMembers Good Rel : Set I) Rel := by
  intro i hi j hj hij
  have hlt : ∀ i ∈ retainedMembers Good Rel, ∀ j ∈ retainedMembers Good Rel,
      i < j → Rel i j := by
    intro i hi j hj hij
    by_contra hbad
    have hpair : (i,j) ∈ badPairs Good Rel := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
        retainedMembers_good Good Rel hi, retainedMembers_good Good Rel hj, hbad⟩
    have hkilled : i ∈ (badPairs Good Rel).image Prod.fst :=
      Finset.mem_image.mpr ⟨(i,j),hpair,rfl⟩
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hkilled)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i hi j hj h
  · exact hRel.symm j i (hlt j hj i hi h)

lemma retainedMembers_cost (Good : I → Prop) (Rel : I → I → Prop) :
    Fintype.card I ≤ (retainedMembers Good Rel).card +
      (badMembers Good).card + (badPairs Good Rel).card := by
  let D := badMembers Good ∪ (badPairs Good Rel).image Prod.fst
  have hsum : (retainedMembers Good Rel).card+D.card = Fintype.card I := by
    change (Finset.univ \ D).card+D.card = Fintype.card I
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Nat.sub_add_cancel D.card_le_univ]
  have hu := Finset.card_union_le (badMembers Good) ((badPairs Good Rel).image Prod.fst)
  have hi := Finset.card_image_le (s := badPairs Good Rel) (f := Prod.fst)
  dsimp [D] at hsum
  omega

end
end HadwigerConstant.Combinatorics
