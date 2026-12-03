import HadwigerConstant.Knitting.Definitions

/-!
# Extending a terminal partition by singletons

This is the unnumbered claim at the start of Section 4: it suffices to
verify sets of exactly m terminals. Added singleton parts do not change
the non-singleton count, and their realising sets can be discarded.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {S T : Finset V}

/-- The original parts together with one singleton for each added terminal. -/
def singletonExtension (P : Finpartition S) (hST : S ⊆ T) : Finpartition T :=
  Finpartition.ofExistsUnique (P.parts ∪ (T \ S).image (fun x => {x}))
    (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (P.subset hp).trans hST
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1)
    (by
      intro x hxT
      by_cases hxS : x ∈ S
      · obtain ⟨p, hp, hunique⟩ := P.existsUnique_mem hxS
        refine ⟨p, ⟨Finset.mem_union_left _ hp.1, hp.2⟩, ?_⟩
        intro q hq
        rcases Finset.mem_union.mp hq.1 with hqP | hqNew
        · exact hunique q ⟨hqP, hq.2⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hqNew
          have hxy : x = y := Finset.mem_singleton.mp hq.2
          exact ((Finset.mem_sdiff.mp hy).2 (hxy ▸ hxS)).elim
      · refine ⟨{x}, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, Finset.mem_sdiff.mpr ⟨hxT, hxS⟩, rfl⟩), Finset.mem_singleton_self x⟩, ?_⟩
        intro q hq
        rcases Finset.mem_union.mp hq.1 with hqP | hqNew
        · exact (hxS (P.subset hqP hq.2)).elim
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hqNew
          have hxy : x = y := Finset.mem_singleton.mp hq.2
          rw [hxy])
    (by simp [P.empty_notMem_parts])

lemma parts_singletonExtension (P : Finpartition S) (hST : S ⊆ T) :
    (singletonExtension P hST).parts = P.parts ∪ (T \ S).image (fun x => {x}) := rfl

/-- The added singleton parts make no contribution to the count in admissibility. -/
lemma nonSingletons_singletonExtension (P : Finpartition S) (hST : S ⊆ T) :
    ((singletonExtension P hST).parts.filter fun p => 2 ≤ p.card) =
      P.parts.filter fun p => 2 ≤ p.card := by
  ext p
  simp only [parts_singletonExtension, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hp | hp, hsize⟩
    · exact ⟨hp, hsize⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      simp at hsize
  · rintro ⟨hp, hsize⟩
    exact ⟨Or.inl hp, hsize⟩

lemma admissible_singletonExtension (P : Finpartition S) (hST : S ⊆ T)
    {a s : ℕ} (hP : Admissible P a s) (hs : 1 ≤ s) :
    Admissible (singletonExtension P hST) a s := by
  constructor
  · intro p hp
    rw [parts_singletonExtension] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hP.1 p hp
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      simpa using hs
  · rw [nonSingletons_singletonExtension]
    exact hP.2

/-- Discarding added singleton branches retains a realisation of the original partition. -/
lemma realises_of_singletonExtension {G : SimpleGraph V} (P : Finpartition S) (hST : S ⊆ T)
    (h : Realises G (singletonExtension P hST)) : Realises G P := by
  obtain ⟨R⟩ := h
  let f : P.parts ↪ (singletonExtension P hST).parts :=
    { toFun := fun p => ⟨p.val, by rw [parts_singletonExtension]; exact Finset.mem_union_left _ p.property⟩
      inj' := by intro p q hpq; exact Subtype.ext (congrArg (fun x : (singletonExtension P hST).parts => x.val) hpq) }
  exact ⟨R.reindex f⟩

/-- Goodness for a larger terminal set implies goodness for every smaller one. -/
lemma Good.subset {G : SimpleGraph V} {a s : ℕ} (h : Good G T a s)
    (hST : S ⊆ T) (hs : 1 ≤ s) : Good G S a s := by
  intro P hP
  exact realises_of_singletonExtension P hST
    (h (singletonExtension P hST) (admissible_singletonExtension P hST hP hs))

/-- The exact-size test for universality stated at the start of Section 4. -/
theorem universal_of_exact_size [Fintype V] {G : SimpleGraph V} {m a s : ℕ}
    (hm : m ≤ Fintype.card V) (hs : 1 ≤ s)
    (h : ∀ T : Finset V, T.card = m → Good G T a s) : Universal G m a s := by
  refine ⟨hm, ?_⟩
  intro S hS
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    hS (by simpa using hm)
  exact (h T hT).subset hST hs

/-- The unrestricted knitted property supplies all admissible partitions. -/
theorem Knitted.universal [Fintype V] {G : SimpleGraph V} {m a s : ℕ}
    (h : Knitted G m) (hs : 1 ≤ s) : Universal G m a s := by
  apply universal_of_exact_size h.1 hs
  intro T hT P _
  exact h.2 T hT P

end HadwigerConstant.Knitting
