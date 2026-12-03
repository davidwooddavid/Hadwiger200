import HadwigerConstant.Knitting.Definitions

/-!
# Finite indexed families as terminal partitions

Section4 transfers partitions by keeping their group labels. This adapter
builds an actual mathlib partition from nonempty disjoint finite groups,
retaining exact group sizes and the number of non-singleton groups.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [Fintype I]

/-- Admissibility of an indexed finite group family in Section4. -/
def AdmissibleFamily (groups : I → Finset V) (a s : ℕ) : Prop :=
  (∀ i, (groups i).card ≤ s) ∧ (Finset.univ.filter fun i => 2 ≤ (groups i).card).card ≤ a

omit [Fintype I] [DecidableEq V] in
/-- Nonempty disjoint parts have distinct labels as vertex sets. -/
lemma groups_injective (groups : I → Finset V) (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Function.Injective groups := by
  intro i j heq
  by_contra hij
  obtain ⟨x, hx⟩ := hnonempty i
  exact Finset.disjoint_left.mp (hdisjoint hij) hx (heq ▸ hx)

/-- Form the finite partition of the exact terminal union. -/
noncomputable def familyPartition (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Finpartition (Finset.univ.biUnion groups) :=
  Finpartition.ofExistsUnique (Finset.univ.image groups)
    (by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.subset_biUnion_of_mem groups (Finset.mem_univ i))
    (by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      refine ⟨groups i, ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hxi⟩, ?_⟩
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp.1
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisjoint hne) hp.2 hxi
      rw [hji])
    (by
      intro hp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
      exact (hnonempty i).ne_empty hi)

lemma parts_familyPartition (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    (familyPartition groups hnonempty hdisjoint).parts = Finset.univ.image groups := rfl

/-- The group-family construction preserves the admissibility budgets exactly. -/
lemma familyPartition_admissible (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j))
    {a s : ℕ} (h : AdmissibleFamily groups a s) :
    Admissible (familyPartition groups hnonempty hdisjoint) a s := by
  constructor
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact h.1 i
  · have hfilter :
        ((familyPartition groups hnonempty hdisjoint).parts.filter fun p => 2 ≤ p.card) =
          (Finset.univ.filter fun i => 2 ≤ (groups i).card).image groups := by
      ext p
      simp only [parts_familyPartition, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
    rw [hfilter, Finset.card_image_of_injective _ (groups_injective groups hnonempty hdisjoint)]
    exact h.2

/-- A realisation of the canonical partition retains the original group labels. -/
lemma realises_family_of_partition {G : SimpleGraph V} (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j))
    (h : Realises G (familyPartition groups hnonempty hdisjoint)) :
    Nonempty (TerminalRealisation G groups) := by
  obtain ⟨R⟩ := h
  let f : I ↪ (familyPartition groups hnonempty hdisjoint).parts :=
    { toFun := fun i => ⟨groups i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      inj' := by
        intro i j heq
        apply groups_injective groups hnonempty hdisjoint
        exact congrArg (fun p : (familyPartition groups hnonempty hdisjoint).parts => p.val) heq }
  exact ⟨R.reindex f⟩

/-- Universality supplies realisations of finite families in precisely the
size/admissibility domains stated by Section4. -/
theorem Universal.realises_family [Fintype V] {G : SimpleGraph V} {m a s : ℕ}
    (hG : Universal G m a s) (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j))
    (hadmissible : AdmissibleFamily groups a s) (hcount : ∑ i, (groups i).card ≤ m) :
    Nonempty (TerminalRealisation G groups) := by
  have hunion : (Finset.univ.biUnion groups).card = ∑ i, (groups i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisjoint hij)
  exact realises_family_of_partition groups hnonempty hdisjoint
    (hG.2 _ (hunion.trans_le hcount) _
      (familyPartition_admissible groups hnonempty hdisjoint hadmissible))

end HadwigerConstant.Knitting
