import HadwigerConstant.Graph.Groups
import HadwigerConstant.Combinatorics.TerminalCounts
import HadwigerConstant.Combinatorics.StarCounts

/-!
# The augmented terminal partition in Lemma10.5

Every original terminal keeps its original group label. One additional
path index belongs to each designated group. The resulting indexed
partition has the exact order, singleton count and junction budget
used in the paper, before any attachment paths are chosen.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph.AttachmentPartition

open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

abbrev Index (T : TerminalGroups V I) (A : Finset I) := (Σ i, ↥(T.terminals i)) ⊕ A

noncomputable def group (T : TerminalGroups V I) (A : Finset I) (i : I) : Finset (Index T A) :=
  (Finset.univ.image fun x : T.terminals i => Sum.inl ⟨i, x⟩) ∪
    if hi : i ∈ A then {Sum.inr ⟨i, hi⟩} else ∅

def owner (T : TerminalGroups V I) (A : Finset I) : Index T A → I
  | .inl x => x.1
  | .inr i => i.val

lemma originalIndex_injective (T : TerminalGroups V I) (A : Finset I) (i : I) :
    Function.Injective (fun x : T.terminals i => (Sum.inl ⟨i, x⟩ : Index T A)) := by
  intro x y h
  simpa only [Sum.inl.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq] using h

lemma mem_group_iff (T : TerminalGroups V I) (A : Finset I) (i : I) (x : Index T A) :
    x ∈ group T A i ↔ owner T A x = i := by
  cases x with
  | inl x =>
    rcases x with ⟨j, x⟩
    by_cases hji : j = i
    · subst j
      simp [group, owner]
    · have hij : i ≠ j := Ne.symm hji
      simp only [group, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inl.injEq, Sigma.mk.inj_iff, hij, false_and, exists_false, false_or, owner]
      split_ifs <;> simp [hji]
  | inr j =>
    by_cases hi : i ∈ A
    · simp only [group, dif_pos hi, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Sum.inl_ne_inr, exists_false, Finset.mem_singleton, Sum.inr.injEq,
        false_or, owner]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · have hji : j.val ≠ i := fun h => hi (h ▸ j.property)
      simp [group, owner, hi, hji]

lemma groups_disjoint (T : TerminalGroups V I) (A : Finset I) :
    Pairwise fun i j => Disjoint (group T A i) (group T A j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  exact hij (((mem_group_iff T A i x).mp hxi).symm.trans ((mem_group_iff T A j x).mp hxj))

lemma groups_nonempty (T : TerminalGroups V I) (A : Finset I) (i : I) :
    (group T A i).Nonempty := by
  obtain ⟨x, hx⟩ := T.nonempty i
  exact ⟨Sum.inl ⟨i, ⟨x, hx⟩⟩, (mem_group_iff T A i _).mpr rfl⟩

lemma group_card (T : TerminalGroups V I) (A : Finset I) (i : I) :
    (group T A i).card = (T.terminals i).card + if i ∈ A then 1 else 0 := by
  have hbase : (Finset.univ.image fun x : T.terminals i => (Sum.inl ⟨i, x⟩ : Index T A)).card =
      (T.terminals i).card := by
    rw [Finset.card_image_of_injective _ (originalIndex_injective T A i)]
    simp
  by_cases hi : i ∈ A
  · have hd : Disjoint
        (Finset.univ.image fun x : T.terminals i => (Sum.inl ⟨i, x⟩ : Index T A))
        {Sum.inr (⟨i, hi⟩ : A)} := by
      apply Finset.disjoint_singleton_right.mpr
      simp
    rw [group, dif_pos hi, Finset.card_union_of_disjoint hd, hbase, Finset.card_singleton, if_pos hi]
  · simp only [group, dif_neg hi, Finset.union_empty, hbase, if_neg hi, Nat.add_zero]

lemma total_card (T : TerminalGroups V I) (A : Finset I) :
    (∑ i, (group T A i).card) = T.terminalCount + A.card := by
  simp_rw [group_card]
  simp only [Finset.sum_add_distrib, TerminalGroups.terminalCount]
  simp

lemma singleton_iff (T : TerminalGroups V I) (A : Finset I) (i : I) :
    (group T A i).card = 1 ↔ (T.terminals i).card = 1 ∧ i ∉ A := by
  rw [group_card]
  have hp := Finset.card_pos.mpr (T.nonempty i)
  constructor
  · intro h
    have hi : i ∉ A := by
      intro hi
      rw [if_pos hi] at h
      omega
    exact ⟨by simpa only [if_neg hi, Nat.add_zero] using h, hi⟩
  · rintro ⟨h, hi⟩
    simp only [if_neg hi, Nat.add_zero, h]

/-- The augmented pair budget is exactly the k defined in10.5. -/
lemma pairBudget_eq (T : TerminalGroups V I) (A : Finset I) :
    JunctionStarCounts.pairBudget (fun i => (group T A i).card) =
      junctionBudget T.terminalCount A.card (Fintype.card I)
        (undesignatedSingletons (fun i => (T.terminals i).card) A).card := by
  have hs : (Finset.univ.filter fun i => (group T A i).card = 1) =
      undesignatedSingletons (fun i => (T.terminals i).card) A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, undesignatedSingletons,
      singleton_iff]
  unfold JunctionStarCounts.pairBudget JunctionStarCounts.terminals JunctionStarCounts.singletons
  rw [total_card, hs]
  rfl

/-- Both numerical bounds in10.5, on the actual original group sizes. -/
theorem junction_bounds (T : TerminalGroups V I) (A : Finset I) :
    T.terminalCount + A.card ≤ 2 * junctionBudget T.terminalCount A.card (Fintype.card I)
      (undesignatedSingletons (fun i => (T.terminals i).card) A).card ∧
    junctionBudget T.terminalCount A.card (Fintype.card I)
      (undesignatedSingletons (fun i => (T.terminals i).card) A).card ≤
        (3 * T.terminalCount + 3) / 4 + A.card :=
  terminal_partition_junction_bounds (fun i => (T.terminals i).card) A
    (fun i => Finset.card_pos.mpr (T.nonempty i)) T.size_le_four

end HadwigerConstant.Graph.AttachmentPartition
